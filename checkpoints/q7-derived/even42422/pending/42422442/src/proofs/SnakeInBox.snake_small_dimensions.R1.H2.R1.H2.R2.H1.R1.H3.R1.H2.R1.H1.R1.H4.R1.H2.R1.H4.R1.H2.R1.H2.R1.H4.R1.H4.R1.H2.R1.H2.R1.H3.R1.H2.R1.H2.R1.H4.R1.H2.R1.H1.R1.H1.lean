import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s25994 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774711505823563816) (lf 57349) (lf 57349)) (node (lf 66524816023607) (lf 123156980039726) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826971) (lf 13154607172) (lf 1826971) (lf 1826971)) (node (lf 140204444672231) (lf 1107994367903711288) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1140957189) (lf 17046683715) (lf 1140957189) (lf 1140957189)) (node (lf 1597507) (lf 131956428636256) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 1107999867945271376) (lf 16443580645) (lf 16443580645)) (lf 9445881521099734106334)) (node (node (lf 1269899) (lf 105562780467216) (lf 1269899) (lf 1269899)) (node (lf 13758980235) (lf 9150503904843137646664) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 1107994367903711240) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522847)) (node (node (lf 127554691580068) (lf 8265060171711282511912) (lf 127554691580068) (lf 127554691580068)) (node (lf 1080987069898653896) (lf 1130531059214909452) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1657386792662171752) (lf 140750642249750) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3490145))) (node (node (node (lf 1335435) (lf 783720904101576748) (lf 1335435) (lf 1335435)) (node (lf 2056381) (lf 9371846805035894243374) (lf 2056381) (lf 2056381)) (node (lf 1843297) (lf 2097307) (lf 1843297) (lf 1843297)) (node (lf 9372063017957162926262) (lf 9002947964452679057476) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 918813498284261508) (lf 1116998268757737507) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 125908377247941) (lf 9371810780636921724982) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 1108019659154571380) (lf 7449927719) (lf 7449927719)) (lf 141304224686305)) (node (node (lf 1351843) (lf 8265060158517142978576) (lf 1351843) (lf 1351843)) (node (lf 130306155323589) (lf 9150593983432754987092) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 90169349013516) (lf 139104127639757) (lf 139104127639757)) (lf 3457327)) (node (node (lf 59926403915789) (lf 9298275998224501112872) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135043605) (lf 107762541953044) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587536) (lf 17181212708) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3408241))) (node (node (node (lf 13221601413) (lf 1008901980485435427) (lf 13221601413) (lf 13221601413)) (node (lf 499757) (lf 131953610063926) (lf 499757) (lf 499757)) (node (lf 827459) (lf 891820488761327684) (lf 827459) (lf 827459)) (node (lf 17249018101) (lf 9003074066341757288518) (lf 17249018101) (lf 17249018101))) (node (node (lf 79174434898054) (lf 1135019269370642508) (lf 79174434898054) (lf 79174434898054)) (node (lf 1035945575395639430) (lf 9150666024534118629430) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642281) (lf 108856348950536) (lf 66528037642281) (lf 66528037642281)) (lf 3326211)) (node (node (lf 1026915284114751620) (lf 8264925063722461151272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1504262754050588742) (lf 85221547401228) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 9298240007368015970476) (lf 107761669537806) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3506497)) (node (node (lf 11142112669538808283150) (lf 139649520484396) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430134471) (lf 127553751547926) (lf 14430134471) (lf 14430134471)) (node (lf 66528306159701) (lf 15570108472) (lf 66528306159701) (lf 66528306159701)) (lf 3391869))) (node (node (node (lf 40134926016521) (lf 14227767363) (lf 40134926016521) (lf 40134926016521)) (node (lf 12953575607) (lf 138551887888456) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 1130517868967493702) (lf 1990851) (lf 1990851)) (lf 141304224719085)) (node (node (lf 114358941237388) (lf 9150341744470226436112) (lf 114358941237388) (lf 114358941237388)) (node (lf 114912455614661) (lf 9298113881832055013440) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474212521) (lf 108856349229064) (lf 128108474212521) (lf 128108474212521)) (lf 3408145)) (node (node (lf 8486322021408760414342) (lf 7896026211044618059816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750395977) (lf 17181138952) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 891820483057057812) (lf 132507192058031) (lf 132507192058031)) (lf 3162451)) (node (node (lf 1499191) (lf 9371909854331165917228) (lf 1499191) (lf 1499191)) (node (lf 1745097) (lf 1130511269750145062) (lf 1745097) (lf 1745097)) (node (lf 1135043461982748884) (lf 135253889826896) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 10939924496)))) (node (node (node (node (lf 548883) (lf 11275624488) (lf 548883) (lf 548883)) (node (lf 1405189058732695606) (lf 139649654702126) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 2056395) (lf 13959913552) (lf 2056395) (lf 2056395)) (node (lf 136905775308983) (lf 140751447654456) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3020005381) (lf 963877534855512118) (lf 3020005381) (lf 3020005381)) (node (lf 680003) (lf 136355548954736) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1130534363923857512) (lf 15906676933) (lf 15906676933)) (lf 9408965512754617893054)) (node (node (lf 19193315342) (lf 117657408552976) (lf 19193315342) (lf 19193315342)) (node (lf 59928820162629) (lf 9298239987019668127816) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478797) (lf 1107999865461932040) (lf 68726792478797) (lf 68726792478797)) (lf 3260709)) (node (node (lf 15570641060) (lf 9371864816135868874792) (lf 15570641060) (lf 15570641060)) (node (lf 1080987069898621072) (lf 1107970729880502284) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507192107241) (lf 140753058463766) (lf 132507192107241) (lf 132507192107241)) (lf 3228003))) (node (node (node (lf 1089541) (lf 878301994438541356) (lf 1089541) (lf 1089541)) (node (lf 2056383) (lf 8855401021365870575662) (lf 2056383) (lf 2056383)) (node (lf 23623114832) (lf 114359611818040) (lf 23623114832) (lf 23623114832)) (node (lf 66528440393785) (lf 1153049061109858372) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 918828891648401540) (lf 1144021520621748288) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8412634141899923931268) (lf 8265060179407863906358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 140753998405750) (lf 16040927463) (lf 16040927463)) (lf 9482770506747171700960)) (node (node (lf 1351717) (lf 9150539902853831098384) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132676) (lf 8855446079352376918102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823949) (lf 134149814779916) (lf 132507057823949) (lf 132507057823949)) (lf 3211577)) (node (node (lf 95119232770189) (lf 8264925065921484406828) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443482325) (lf 138004682096660) (lf 16443482325) (lf 16443482325)) (node (lf 1990771) (lf 1153030367264423972) (lf 1990771) (lf 1990771)) (lf 3178869))) (node (node (node (lf 1006706695) (lf 1144021519413788718) (lf 1006706695) (lf 1006706695)) (node (lf 16980123837) (lf 109964048269376) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 1044942876092203076) (lf 1892581) (lf 1892581)) (node (lf 2056315) (lf 9003056057440805912656) (lf 2056315) (lf 2056315))) (node (node (lf 95667109314694) (lf 1135023667417153620) (lf 95667109314694) (lf 95667109314694)) (node (lf 40136939708425) (lf 7896107289032050409536) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487820840) (lf 1062939679260966920) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3482023)) (node (node (lf 88859811120682653817520134) (lf 105564391079976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1504262753647902734) (lf 16844505096) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7584211047) (lf 130851414065166) (lf 7584211047) (lf 7584211047)) (lf 3195205)) (node (node (lf 1071961176664260774) (lf 8265006130714777223212) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101255893) (lf 138004682096662) (lf 15101255893) (lf 15101255893)) (node (lf 68727329300565) (lf 114362363281476) (lf 68727329300565) (lf 68727329300565)) (lf 3359103))) (node (node (node (lf 9740205152082650513412) (lf 15033172003) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 17114325175) (lf 131955086458956) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 1130537660177088582) (lf 1876069) (lf 1876069)) (lf 9445872513900345131196)) (node (node (lf 115460667555987) (lf 7084324422609508073488) (lf 115460667555987) (lf 115460667555987)) (node (lf 128107132035271) (lf 9150548936441364922432) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835670185) (lf 17180327944) (lf 136904835670185) (lf 136904835670185)) (lf 3277077)) (node (node (lf 22542605918217) (lf 8855301938875533361192) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192777) (lf 85221546573836) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374758) (lf 140750776483860) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3539287)) (node (node (lf 65424767508503) (lf 9371954890327439704108) (lf 65424767508503) (lf 65424767508503)) (node (lf 2040009) (lf 1044926383417786406) (lf 2040009) (lf 2040009)) (node (lf 69827109511255) (lf 17181769832) (lf 69827109511255) (lf 69827109511255)) (lf 864780748316999696)))) (node (node (node (node (lf 1204357) (lf 900812295390167080) (lf 1204357) (lf 1204357)) (node (lf 1007677) (lf 9371765740242601426990) (lf 1007677) (lf 1007677)) (node (lf 15101305037) (lf 15838961772) (lf 15101305037) (lf 15101305037)) (node (lf 140204310323415) (lf 140753998102584) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 95117487743115) (lf 1144021519950659638) (lf 95117487743115) (lf 95117487743115)) (node (lf 1728707) (lf 139654620758136) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 140754334580840) (lf 15369543845) (lf 15369543845)) (lf 141304359002305)) (node (node (lf 1843345) (lf 138548129792016) (lf 1843345) (lf 1843345)) (node (lf 12249124497688531386436) (lf 8265105227498765598796) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 68727060930605) (lf 140753058463752) (lf 68727060930605) (lf 68727060930605)) (lf 3211559)) (node (node (lf 11611234443) (lf 8265105207707556298792) (lf 11611234443) (lf 11611234443)) (node (lf 102158438002440724053245970) (lf 747682759824424974) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192074449) (lf 107763145932836) (lf 132507192074449) (lf 132507192074449)) (lf 3211625))) (node (node (node (lf 4630585349) (lf 918841537910636588) (lf 4630585349) (lf 4630585349)) (node (lf 1400987) (lf 9150593962542034059310) (lf 1400987) (lf 1400987)) (node (lf 15101305041) (lf 130852286480440) (lf 15101305041) (lf 15101305041)) (node (lf 1693419988130267192) (lf 1153056757691367492) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 3154255887) (lf 1080973874818842696) (lf 3154255887) (lf 3154255887)) (node (lf 4899528711) (lf 9298113876334496874550) (lf 4899528711) (lf 4899528711)) (node (lf 16577847527) (lf 76969572139016) (lf 16577847527) (lf 16577847527)) (lf 9482761497348356702400)) (node (node (lf 10773348923200854310916) (lf 9372062961325334003728) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8707854107422429315212) (lf 9150666047623862812768) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 1153029266142167052) (lf 132507057627309) (lf 132507057627309)) (lf 3391803)) (node (node (lf 130303739076749) (lf 109962706092076) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426781003847) (lf 91269867290646) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896691) (lf 17181229094) (lf 16577896691) (lf 16577896691)) (lf 3252619))) (node (node (node (lf 1543626759) (lf 12885426211) (lf 1543626759) (lf 1543626759)) (node (lf 4362592303) (lf 123158187999296) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 1130534361507938372) (lf 1876131) (lf 1876131)) (node (lf 2072827) (lf 1153056758496673872) (lf 2072827) (lf 2072827))) (node (node (lf 44531361898505) (lf 1117024662070427760) (lf 44531361898505) (lf 44531361898505)) (node (lf 57729796874309) (lf 9371846814931498893376) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205353373736) (lf 458760) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3178761)) (node (node (lf 100616656707719) (lf 117659019165736) (lf 100616656707719) (lf 100616656707719)) (node (lf 7583965261) (lf 16844783624) (lf 7583965261) (lf 7583965261)) (node (lf 8523735147) (lf 936826793187803150) (lf 8523735147) (lf 8523735147)) (lf 3293511)) (node (node (lf 8781505959233624260750) (lf 8265042159511796252716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101255881) (lf 747687708499165220) (lf 15101255881) (lf 15101255881)) (node (lf 139104664576213) (lf 127556637229126) (lf 139104664576213) (lf 139104664576213)) (lf 3506559))) (node (node (node (lf 9597722763) (lf 16107044899) (lf 9597722763) (lf 9597722763)) (node (lf 1441187619047702584) (lf 123159530176596) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 140750776918086) (lf 7047258149) (lf 7047258149)) (lf 2089087)) (node (node (lf 3691175955) (lf 9297933711458680799248) (lf 3691175955) (lf 3691175955)) (node (lf 15638012101) (lf 9371954901322555981888) (lf 15638012101) (lf 15638012101)) (node (lf 9150634525732254580904) (lf 1062957271447273480) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3473693)) (node (node (lf 57727112241161) (lf 7896107275837910876200) (lf 57727112241161) (lf 57727112241161)) (node (lf 132505178579145) (lf 16845471756) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788341934) (lf 11140382742) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3473755)) (node (node (lf 135802505322663) (lf 9298276000423524368428) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827037) (lf 1130534359494672422) (lf 1827037) (lf 1827037)) (node (lf 69826975260727) (lf 17181818990) (lf 69826975260727) (lf 69826975260727)) (lf 900799095143686160)))) (node (node (node (node (lf 1204359) (lf 954870334661230632) (lf 1204359) (lf 1204359)) (node (lf 1564861) (lf 9150449847353957941294) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 16375832692) (lf 16980353229) (lf 16980353229)) (node (lf 9372063017957968363734) (lf 9002902928456405270596) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 112709673787525) (lf 954868679756480547) (lf 112709673787525) (lf 112709673787525)) (node (lf 97926681115941660810297348) (lf 7896071254737473241142) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 1130537662861443182) (lf 7986815079) (lf 7986815079)) (lf 141304358904001)) (node (node (lf 303139) (lf 7527172381168909221904) (lf 303139) (lf 303139)) (node (lf 114912724082885) (lf 9150593979034708475980) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016382146554406048989228) (lf 140753998102536) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3457321)) (node (node (lf 8633859947400709554314) (lf 9371954888128416448552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134419) (lf 140747891392526) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347153) (lf 129753378816036) (lf 141303419347153) (lf 141303419347153)) (lf 3178861))) (node (node (node (lf 2483200005) (lf 1144021519279570988) (lf 2483200005) (lf 2483200005)) (node (lf 1548349) (lf 109963377180726) (lf 1548349) (lf 1548349)) (node (lf 1843409) (lf 138005219033144) (lf 1843409) (lf 1843409)) (node (lf 141303956300009) (lf 1153035867104346182) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 385039) (lf 954875284275494988) (lf 385039) (lf 385039)) (node (lf 1035945575462789314) (lf 8855446061760190873654) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781927) (lf 107756703088648) (lf 16577781927) (lf 16577781927)) (lf 3219847)) (node (node (lf 774711505958748292) (lf 8264916056523206393896) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7449747471) (lf 9372063005305799114848) (lf 7449747471) (lf 7449747471)) (node (lf 139104127393965) (lf 9529622542) (lf 139104127393965) (lf 139104127393965)) (lf 3375425)) (node (node (lf 1062952877763674252) (lf 123156845821996) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1540295949585891398) (lf 16844783638) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 16309182643) (lf 1153049059096592422) (lf 16309182643) (lf 16309182643)) (lf 3449251))) (node (node (node (lf 11208351879) (lf 13422362691) (lf 11208351879) (lf 11208351879)) (node (lf 8523341879) (lf 139650862661696) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 140750642962500) (lf 1892515) (lf 1892515)) (node (lf 2072701) (lf 1153055660864077932) (lf 2072701) (lf 2072701))) (node (node (lf 9731956877) (lf 6420223621556246741008) (lf 9731956877) (lf 9731956877)) (node (lf 12101532530700077023300) (lf 8855355995265201438784) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 136904835915977) (lf 15570108424) (lf 136904835915977) (lf 136904835915977)) (lf 3326217)) (node (node (lf 127005875364007) (lf 138549740404776) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416017) (lf 138004279394312) (lf 5436416017) (lf 5436416017)) (node (lf 8523735087) (lf 9076734911060837531662) (lf 8523735087) (lf 8523735087)) (lf 3490125)) (node (node (lf 12282388627) (lf 8265096202707324796972) (lf 12282388627) (lf 12282388627)) (node (lf 15101239497) (lf 140748495216676) (lf 15101239497) (lf 15101239497)) (node (lf 9298276040563618513108) (lf 127557308317776) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 878294295977984016))) (node (node (node (lf 1155085) (lf 16912769148) (lf 1155085) (lf 1155085)) (node (lf 175926223011896) (lf 131955757547606) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852564549) (lf 1130533262801600592) (lf 7852564549) (lf 7852564549)) (lf 14093884496544902529086)) (node (node (lf 5838659591) (lf 7822203192758487072784) (lf 5838659591) (lf 5838659591)) (node (lf 630859) (lf 9298276011418640646208) (lf 630859) (lf 630859)) (node (lf 7315742795) (lf 140750642249736) (lf 7315742795) (lf 7315742795)) (lf 3408159)) (node (node (lf 57728185999369) (lf 9298059825442386935848) (lf 57728185999369) (lf 57728185999369)) (node (lf 132505178579089) (lf 891797947766325260) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946257) (lf 2097174) (lf 62129856946257) (lf 62129856946257)) (lf 3375457)) (node (node (lf 135252212596902) (lf 109962840309806) (lf 135252212596902) (lf 135252212596902)) (node (lf 1810587) (lf 140748629696550) (lf 1810587) (lf 1810587)) (node (lf 113038991888536552793096246) (lf 1044942872669356088) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 1116999919636250640))))) (node (node (node (node (node (lf 548869) (lf 878296496611885096) (lf 548869) (lf 548869)) (node (lf 66524279136297) (lf 131953073193006) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728715) (lf 16845930564) (lf 1728715) (lf 1728715)) (node (lf 140204444672215) (lf 140750776483896) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 3020038157) (lf 17047249022) (lf 3020038157) (lf 3020038157)) (node (lf 565315) (lf 136354475212896) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 140751448268880) (lf 15638241477) (lf 15638241477)) (lf 9445881521099734106302)) (node (node (lf 19059081228) (lf 109960827043856) (lf 19059081228) (lf 19059081228)) (node (lf 1053954476615417994) (lf 9371864833728054919240) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 140750776483848) (lf 1941613) (lf 1941613)) (lf 3178789)) (node (node (lf 127554691580068) (lf 8855355982071061905448) (lf 127554691580068) (lf 127554691580068)) (node (lf 1008921229187940496) (lf 1130533258238197772) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1657386792662171728) (lf 936857579513495574) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3514795))) (node (node (node (lf 1597579) (lf 878297596391964716) (lf 1597579) (lf 1597579)) (node (lf 1564851) (lf 8265060175009817395246) (lf 1564851) (lf 1564851)) (node (lf 23623114832) (lf 2097403) (lf 23623114832) (lf 23623114832)) (node (lf 9372058511608756486326) (lf 9076734940747651481668) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7527046280383705464964) (lf 1116998268757762112) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 117111747289221) (lf 9150485880549023481910) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798663) (lf 1130538762775740532) (lf 7986798663) (lf 7986798663)) (lf 141304224686273)) (node (node (lf 1368227) (lf 8855355968876922372112) (lf 1368227) (lf 1368227)) (node (lf 114912724033677) (lf 9298167936022699835476) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 91268860657676) (lf 139104127639725) (lf 139104127639725)) (lf 3506479)) (node (node (lf 11068532857727317475340) (lf 9372080988917983051816) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1531287650685304900) (lf 138001863180308) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1153054011731837136) (lf 8707745998485074772004) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3457393))) (node (node (node (lf 13221798021) (lf 1080971124630487086) (lf 13221798021) (lf 13221798021)) (node (lf 8389107757) (lf 136351656640566) (lf 8389107757) (lf 8389107757)) (node (lf 843843) (lf 1130512371275055172) (lf 843843) (lf 843843)) (node (lf 16712114409) (lf 9076870049835984470086) (lf 16712114409) (lf 16712114409))) (node (node (lf 783705509597364358) (lf 1144026466477916236) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1646665) (lf 9372026953419035902006) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 114354578178056) (lf 62129453998121) (lf 62129453998121)) (lf 3350935)) (node (node (lf 1368103) (lf 9150368779262130241576) (lf 1368103) (lf 1368103)) (node (lf 1504246260973486094) (lf 1269883) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 9298226494919463764140) (lf 108861181181966) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3522881)) (node (node (lf 11142328850567594852366) (lf 7896026213243641315372) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14967038151) (lf 138004279394326) (lf 14967038151) (lf 14967038151)) (node (lf 68727329415253) (lf 15838576696) (lf 68727329415253) (lf 68727329415253)) (lf 3416479))) (node (node (node (lf 9740061023700435124228) (lf 14228676692) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12953575599) (lf 139651399532616) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 1044943975603830854) (lf 1990819) (lf 1990819)) (lf 141304224719069)) (node (node (lf 1543675923) (lf 9297915697060171284496) (lf 1543675923) (lf 1543675923)) (node (lf 13490512069) (lf 9371900858127027437632) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803273) (lf 114354578456584) (lf 136905372803273) (lf 136905372803273)) (lf 3457297)) (node (node (lf 8486322024707295297670) (lf 8264961092519480180776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192781) (lf 17180876808) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735727) (lf 936856480001851412) (lf 140203907735727) (lf 140203907735727)) (lf 3391829)) (node (node (lf 31339772796967) (lf 8855446056262632734764) (lf 31339772796967) (lf 31339772796967)) (node (lf 2040021) (lf 891803996086911014) (lf 2040021) (lf 2040021)) (node (lf 2023543) (lf 17181573200) (lf 2023543) (lf 2023543)) (lf 9664225296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11274838056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1405189058262908968) (lf 7896026214343152943150) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1663131) (lf 16846028880) (lf 1663131) (lf 1663131)) (node (lf 140204310421719) (lf 140753058463800) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5167489029) (lf 1080963973643681827) (lf 5167489029) (lf 5167489029)) (node (lf 1614019) (lf 138554572243056) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 1130537662458789992) (lf 15906676901) (lf 15906676901)) (lf 141304359002361)) (node (node (lf 19193643030) (lf 123154966773776) (lf 19193643030) (lf 19193643030)) (node (lf 44535388872717) (lf 9372026963314640552008) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930661) (lf 140751447654408) (lf 68727060930661) (lf 68727060930661)) (lf 3309861)) (node (node (lf 1400875) (lf 8265096200508301541416) (lf 1400875) (lf 1400875)) (node (lf 8855446076609772716176) (lf 140747891376140) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419363565) (lf 140753863868438) (lf 141303419363565) (lf 141303419363565)) (lf 3309923))) (node (node (node (lf 872488965) (lf 864785697394393132) (lf 872488965) (lf 872488965)) (node (lf 1466539) (lf 9150548926545760272430) (lf 1466539) (lf 1466539)) (node (lf 23623114832) (lf 127553751547960) (lf 23623114832) (lf 23623114832)) (node (lf 66528440295481) (lf 9003074065242245660740) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1171471) (lf 918844288233209928) (lf 1171471) (lf 1171471)) (node (lf 8412670170696942895236) (lf 9371864823832450269238) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 140753998143606) (lf 16577798375) (lf 16577798375)) (lf 9482770506747171569856)) (node (node (lf 10773348923201055662114) (lf 9371900831738748370960) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8117504253868195217548) (lf 9371954913417183887446) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823917) (lf 17181016076) (lf 132507057823917) (lf 132507057823917)) (lf 3277113)) (node (node (lf 130303739125925) (lf 9297942734051098345516) (lf 130303739125925) (lf 130303739125925)) (node (lf 16443416773) (lf 17181138964) (lf 16443416773) (lf 16443416773)) (node (lf 7986913395) (lf 11140530214) (lf 7986913395) (lf 7986913395)) (lf 3195253))) (node (node (node (lf 1543577607) (lf 12214255651) (lf 1543577607) (lf 1543577607)) (node (lf 16980091053) (lf 112163071557696) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 1130531062973005892) (lf 1925349) (lf 1925349)) (node (lf 1024123) (lf 9076843033735778336848) (lf 1024123) (lf 1024123))) (node (node (lf 1187857) (lf 1117015860944044067) (lf 1187857) (lf 1187857)) (node (lf 57729796874311) (lf 8855337980866691924032) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807456308923179341512744) (lf 140748494503944) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3514795)) (node (node (lf 100617059377319) (lf 109962437656616) (lf 100617059377319) (lf 100617059377319)) (node (lf 1712209) (lf 137999849668616) (lf 1712209) (lf 1712209)) (node (lf 8523751535) (lf 134149948997646) (lf 8523751535) (lf 8523751535)) (lf 3293509)) (node (node (lf 1071952929991475342) (lf 8855301941074556616748) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430150857) (lf 138005084798998) (lf 14430150857) (lf 14430150857)) (node (lf 13724936103172250681444) (lf 127556503011396) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3383707))) (node (node (node (lf 9740205152083120300038) (lf 15033720928) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 17114325167) (lf 136353133035596) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 1107994370387132486) (lf 7315726437) (lf 7315726437)) (lf 9445872513900345000124)) (node (node (lf 5704425491) (lf 7379472327789397770256) (lf 5704425491) (lf 5704425491)) (node (lf 15638012103) (lf 9371909865326282195008) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063176) (lf 891820483057057800) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3277079)) (node (node (lf 57727112241189) (lf 9298023796645367906344) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750363153) (lf 738675560435449868) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372026984762366017710) (lf 140751447654420) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3359067)) (node (node (lf 65424633258007) (lf 9150666019036560490540) (lf 65424633258007) (lf 65424633258007)) (node (lf 1117015867253227720) (lf 1130531060959739942) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 69827109511223) (lf 130857722298476) (lf 69827109511223) (lf 69827109511223)) (lf 864770297789153296)))) (node (node (node (node (lf 1335429) (lf 918826688060915747) (lf 1335429) (lf 1335429)) (node (lf 516139) (lf 7896071250339426730030) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 16846258284) (lf 16980386013) (lf 16980386013)) (node (lf 140204310323383) (lf 7674737355146901635140) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 112709673787531) (lf 900825483422752832) (lf 112709673787531) (lf 112709673787531)) (node (lf 1613893) (lf 139654889193596) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 1130537662727225452) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 141304358969585)) (node (node (lf 1843393) (lf 139647641436176) (lf 1843393) (lf 1843393)) (node (lf 12248998395249496195084) (lf 8855401037858544992332) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129722466349) (lf 1099008059235991560) (lf 62129722466349) (lf 62129722466349)) (lf 3260711)) (node (node (lf 15772000427) (lf 8855446054063609479208) (lf 15772000427) (lf 15772000427)) (node (lf 16309199059) (lf 10403037198) (lf 16309199059) (lf 16309199059)) (node (lf 141303419363537) (lf 108862657576996) (lf 141303419363537) (lf 141303419363537)) (lf 3228009))) (node (node (node (lf 1409392645) (lf 1080971124496269356) (lf 1409392645) (lf 1409392645)) (node (lf 2056363) (lf 9298167915131978907694) (lf 2056363) (lf 2056363)) (node (lf 17248821469) (lf 138004682096696) (lf 17248821469) (lf 17248821469)) (node (lf 141303956300021) (lf 8560226107782356140102) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 3154239499) (lf 1117002671837872200) (lf 3154239499) (lf 3154239499)) (node (lf 6912925767) (lf 8855401025763917086774) (lf 6912925767) (lf 6912925767)) (node (lf 16040911047) (lf 1044912086343319560) (lf 16040911047) (lf 16040911047)) (lf 3162371)) (node (node (lf 95119098552453) (lf 9372080975723843518480) (lf 95119098552453) (lf 95119098552453)) (node (lf 8707854109071898083468) (lf 9298240000213807661152) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 9076734909961325903884) (lf 139104127590605) (lf 139104127590605)) (lf 3506491)) (node (node (lf 846771849111306380) (lf 112161729380396) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 47834326425623) (lf 137999849668630) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662515) (lf 140748628885542) (lf 16443662515) (lf 16443662515)) (lf 3309943))) (node (node (node (lf 2617434119) (lf 12886237248) (lf 2617434119) (lf 2617434119)) (node (lf 532543) (lf 131954281152576) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 1130537660042870852) (lf 1925351) (lf 1925351)) (node (lf 2089211) (lf 1153052362060709992) (lf 2089211) (lf 2089211))) (node (node (lf 44531361882121) (lf 1135039060579942512) (lf 44531361882121) (lf 44531361882121)) (node (lf 44535120437257) (lf 7822338327135587500096) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803303) (lf 13153894408) (lf 136905372803303) (lf 136905372803303)) (lf 3211529)) (node (node (lf 127005875314855) (lf 123156577386536) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436448785) (lf 138001863180296) (lf 5436448785) (lf 5436448785)) (node (lf 7449960495) (lf 140747018272782) (lf 7449960495) (lf 7449960495)) (lf 3457353)) (node (node (lf 1466419) (lf 8855337969871575646252) (lf 1466419) (lf 1466419)) (node (lf 1843415) (lf 11007123492) (lf 1843415) (lf 1843415)) (node (lf 139104933028069) (lf 129755660517446) (lf 139104933028069) (lf 139104933028069)) (lf 3539327))) (node (node (node (lf 13624254603) (lf 16107462768) (lf 13624254603) (lf 13624254603)) (node (lf 1441187619047702584) (lf 131955623329876) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852630117) (lf 140754334302278) (lf 7852630117) (lf 7852630117)) (lf 1720444884832141422)) (node (node (lf 5838659603) (lf 9371720687753653223440) (lf 5838659603) (lf 5838659603)) (node (lf 15638077641) (lf 9150666030031676768320) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579047833768) (lf 1071964470836232200) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490077)) (node (node (lf 31338833158153) (lf 8265042157312772997160) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724066449) (lf 85221546852364) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144045712696983726) (lf 936839987327189014) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3490139)) (node (node (lf 104465887019174) (lf 9372080991117006307372) (lf 104465887019174) (lf 104465887019174)) (node (lf 1810643) (lf 1130537658029604902) (lf 1810643) (lf 1810643)) (node (lf 69826975162455) (lf 17181868148) (lf 69826975162455) (lf 69826975162455)) (lf 900827137522073616)))) (node (node (node (node (lf 1335431) (lf 1080971124227833896) (lf 1335431) (lf 1335431)) (node (lf 1548467) (lf 9371810776238875213870) (lf 1548467) (lf 1548467)) (node (lf 1135030266232471756) (lf 16846323828) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 9372063017957968363702) (lf 9076689904751377694788) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 112711552868493) (lf 963877535526600768) (lf 112711552868493) (lf 112711552868493)) (node (lf 97926681115943859833552900) (lf 8855301946572114755638) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 1108016360619688046) (lf 7047274567) (lf 7047274567)) (lf 141304358772929)) (node (node (lf 319523) (lf 8855337954478412857360) (lf 319523) (lf 319523)) (node (lf 114912724082829) (lf 9298167931624653324364) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091627) (lf 78074720927756) (lf 139104396091627) (lf 139104396091627)) (lf 3457325)) (node (node (lf 1417261) (lf 9150666016837537234984) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 1269780) (lf 1744981) (lf 1744981)) (node (lf 141303419314385) (lf 130852890460196) (lf 141303419314385) (lf 141303419314385)) (lf 3195245))) (node (node (node (lf 4630683653) (lf 878301994572759086) (lf 4630683653) (lf 4630683653)) (node (lf 4362575917) (lf 112162400469046) (lf 4362575917) (lf 4362575917)) (node (lf 2105569) (lf 17181139000) (lf 2105569) (lf 2105569)) (node (lf 17249018103) (lf 9003056051943247773766) (lf 17249018103) (lf 17249018103))) (node (node (lf 96216999387275) (lf 1008918479804039244) (lf 96216999387275) (lf 96216999387275)) (node (lf 963880284776317062) (lf 9150593966940080570422) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15503777959) (lf 108856348934152) (lf 15503777959) (lf 15503777959)) (lf 3260675)) (node (node (lf 1026915284316102818) (lf 9371720700947792756776) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5033746447) (lf 9372081019704308629600) (lf 5033746447) (lf 5033746447)) (node (lf 9298240007368016167116) (lf 9529638926) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408193)) (node (node (lf 1062952877763625100) (lf 131952938975276) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1540278906820018198) (lf 138001863180310) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 9224480056519836713138) (lf 13153894456) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3187075))) (node (node (node (lf 13355835527) (lf 13423370312) (lf 13355835527) (lf 13355835527)) (node (lf 516143) (lf 123158724870216) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 140750642700356) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675347516) (lf 1153056760912593012) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 114908697059469) (lf 7527028265980833103888) (lf 114908697059469) (lf 114908697059469)) (node (lf 12101424440460528091144) (lf 9150503900445091135552) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 136904835915945) (lf 16375513096) (lf 136904835915945) (lf 136904835915945)) (lf 3178765)) (node (node (lf 6715398561535624495238) (lf 139649252048936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7584096337) (lf 138004682096648) (lf 7584096337) (lf 7584096337)) (node (lf 140203907735787) (lf 1153035863346249742) (lf 140203907735787) (lf 140203907735787)) (lf 3359055)) (node (node (lf 16308953267) (lf 8265105209906579554348) (lf 16308953267) (lf 16308953267)) (node (lf 16711950549) (lf 11141341222) (lf 16711950549) (lf 16711950549)) (node (lf 1135043461982863588) (lf 129756331606096) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 878296495001272336))) (node (node (node (lf 1140957195) (lf 16913031292) (lf 1140957195) (lf 1140957195)) (node (lf 17248559295) (lf 136353804124246) (lf 17248559295) (lf 17248559295)) (node (lf 7852564517) (lf 1071971070926241872) (lf 7852564517) (lf 7852564517)) (lf 141304358953199)) (node (node (lf 5838921751) (lf 8855220860888101011472) (lf 5838921751) (lf 5838921751)) (node (lf 876619) (lf 9372062987713613070400) (lf 876619) (lf 876619)) (node (lf 16040960235) (lf 936857579513495560) (lf 16040960235) (lf 16040960235)) (lf 3440927)) (node (node (lf 10920940896786378440740) (lf 9371846801737359360040) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 132506252353737) (lf 936833944040112140) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 891820483057057814) (lf 62129856913489) (lf 62129856913489)) (lf 3408225)) (node (node (lf 135252682399910) (lf 112161863598126) (lf 135252682399910) (lf 135252682399910)) (node (lf 1827027) (lf 140754334040102) (lf 1827027) (lf 1827027)) (node (lf 113039213249465437307715638) (lf 140750642249784) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (lf 1134986279256612880))))) (node (node (node (node (node (lf 90119) (lf 783718705078321192) (lf 90119) (lf 90119)) (node (lf 66524816023593) (lf 136351119769646) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056403) (lf 13288824902) (lf 2056403) (lf 2056403)) (node (lf 140204444672183) (lf 1044949469739221048) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5167521805) (lf 878307492667850806) (lf 5167521805) (lf 5167521805)) (node (lf 581699) (lf 138553498501216) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 140754334384208) (lf 15638241445) (lf 15638241445)) (lf 9445881521099733975230)) (node (node (lf 19059408916) (lf 112159850332176) (lf 19059408916) (lf 19059408916)) (node (lf 1679437) (lf 8855446071655795523656) (lf 1679437) (lf 1679437)) (node (lf 68727060930667) (lf 1044949469739221000) (lf 68727060930667) (lf 68727060930667)) (lf 3195173)) (node (node (lf 127554691580068) (lf 9150503887250951602216) (lf 127554691580068) (lf 127554691580068)) (node (lf 1080978823225868432) (lf 1098963530625744908) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1657386792662138960) (lf 1044949469739221014) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3539297))) (node (node (node (lf 1597587) (lf 11543085091) (lf 1597587) (lf 1597587)) (node (lf 1564843) (lf 8265096203806836424750) (lf 1564843) (lf 1564843)) (node (lf 23623114832) (lf 138001863180344) (lf 23623114832) (lf 23623114832)) (node (lf 2039929) (lf 1153035866970128452) (lf 2039929) (lf 2039929))) (node (node (lf 918828891648401546) (lf 1135012667535679552) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8412670172896167502018) (lf 9298059833138968330294) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798631) (lf 140753864188020) (lf 7986798631) (lf 7986798631)) (lf 141304224555201)) (node (node (lf 1400995) (lf 9371864802941729341456) (lf 1400995) (lf 1400995)) (node (lf 130306155323533) (lf 9371954912317672259668) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 9395699724) (lf 130307900154029) (lf 130307900154029)) (lf 3277107)) (node (node (lf 11068532865973856059404) (lf 95669054717996) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1531270608053633044) (lf 138004279394324) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1153054011731804368) (lf 8560181053094384680996) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3482023))) (node (node (node (lf 107763146522757) (lf 1116999921649516590) (lf 107763146522757) (lf 107763146522757)) (node (lf 1024061) (lf 138550679928886) (lf 1024061) (lf 1024061)) (node (lf 942147) (lf 936856485035114564) (lf 942147) (lf 942147)) (node (lf 17249018089) (lf 1153055658313941062) (lf 17249018089) (lf 17249018089))) (node (node (lf 95667176464522) (lf 1144026468625399884) (lf 95667176464522) (lf 95667176464522)) (node (lf 44535120453701) (lf 9298276005921082507318) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 127550328324104) (lf 66527500509225) (lf 66527500509225)) (lf 3416479)) (node (node (lf 30239724216359) (lf 9371729708147047514152) (lf 30239724216359) (lf 30239724216359)) (node (lf 1504262754050588686) (lf 135250333098102) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 9298240007367613317292) (lf 114358739402766) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3547567)) (node (node (lf 131403384938639) (lf 8264961094718503436332) (lf 131403384938639) (lf 131403384938639)) (node (lf 16577650887) (lf 138004547862550) (lf 16577650887) (lf 16577650887)) (node (lf 68727597867109) (lf 2097208) (lf 68727597867109) (lf 68727597867109)) (lf 3506557))) (node (node (node (lf 9740205138888510980100) (lf 14362001475) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 17114341567) (lf 117661435084876) (lf 17114341567) (lf 17114341567)) (node (lf 1597603) (lf 1130531063107223622) (lf 1597603) (lf 1597603)) (lf 141304224653533)) (node (node (lf 3422724115) (lf 6420241635954756255760) (lf 3422724115) (lf 3422724115)) (node (lf 128106595147973) (lf 8265105220901695832128) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803241) (lf 127550328602632) (lf 136905372803241) (lf 136905372803241)) (lf 3178773)) (node (node (lf 1384489) (lf 9371765736944066543656) (lf 1384489) (lf 1384489)) (node (lf 53331750395921) (lf 17181925384) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773485231) (lf 140750642249748) (lf 140203773485231) (lf 140203773485231)) (lf 3359063)) (node (node (lf 31339772698647) (lf 9150593961442522431532) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843401) (lf 1130512369261789222) (lf 1843401) (lf 1843401)) (node (lf 69827109511283) (lf 129757942218856) (lf 69827109511283) (lf 69827109511283)) (lf 13087408144)))) (node (node (node (node (lf 1106053) (lf 13087604776) (lf 1106053) (lf 1106053)) (node (lf 516157) (lf 8264961095818015064110) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 15570526312) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310421687) (lf 1099008059235991608) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5167751181) (lf 1116999922186387510) (lf 5167751181) (lf 5167751181)) (node (lf 1630403) (lf 139654083887216) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 1108013062084804712) (lf 16443547845) (lf 16443547845)) (lf 141304359002353)) (node (node (lf 19193643022) (lf 131951059927056) (lf 19193643022) (lf 19193643022)) (node (lf 59928820162573) (lf 9372062992111659581512) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722662957) (lf 1099005860212703240) (lf 62129722662957) (lf 62129722662957)) (lf 3326245)) (node (node (lf 3154485291) (lf 8855392010868080934952) (lf 3154485291) (lf 3154485291)) (node (lf 5839167571) (lf 140754333827084) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107217) (lf 91270471270436) (lf 132507192107217) (lf 132507192107217)) (lf 3342691))) (node (node (node (lf 1409359877) (lf 878307491996762156) (lf 1409359877) (lf 1409359877)) (node (lf 1466523) (lf 9371909855430677545006) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 138004279394360) (lf 1843423) (lf 1843423)) (node (lf 66528306077753) (lf 1153051260133146692) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3154255887) (lf 963880284506996808) (lf 3154255887) (lf 3154255887)) (node (lf 1630279) (lf 8265096208204882935862) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 140754334695542) (lf 15638257863) (lf 15638257863)) (lf 9482770506746634698944)) (node (node (lf 88255274378863047984037892) (lf 9298239956233342550032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707800064226900869260) (lf 9150666042126304673878) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091597) (lf 936825693676175372) (lf 139104396091597) (lf 139104396091597)) (lf 3326265)) (node (node (lf 103915460010125) (lf 100067101294636) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098999269653364932) (lf 17181925396) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852679251) (lf 114360350015526) (lf 7852679251) (lf 7852679251)) (lf 3309941))) (node (node (node (lf 2617319431) (lf 12215148598) (lf 2617319431) (lf 2617319431)) (node (lf 1564735) (lf 116561118134336) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1130533261996294212) (lf 1990885) (lf 1990885)) (node (lf 1040507) (lf 1153049061915164752) (lf 1040507) (lf 1040507))) (node (node (lf 9346855575561) (lf 1117015865977405536) (lf 9346855575561) (lf 9346855575561)) (node (lf 44535120453641) (lf 9150485886046581620800) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751456828358694338600) (lf 11140382728) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3547567)) (node (node (lf 96218610196615) (lf 112161460944936) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436448841) (lf 1269768) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574767) (lf 135249460641806) (lf 69826572574767) (lf 69826572574767)) (lf 3342661)) (node (node (lf 1071961176664260750) (lf 7527172396562072010796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16711868629) (lf 135250333057046) (lf 16711868629) (lf 16711868629)) (node (lf 13724918087124272316500) (lf 17181474884) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3408255))) (node (node (node (lf 9740205152083120300036) (lf 15033172035) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1581121) (lf 138552156323916) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 1130538759688732742) (lf 7852597349) (lf 7852597349)) (lf 9445872513899808129212)) (node (node (lf 5704425477) (lf 8264916043329066860560) (lf 5704425477) (lf 5704425477)) (node (lf 14027399365) (lf 9150593972437638709312) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052579048063144) (lf 936856480001851400) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375389)) (node (node (lf 31338833174537) (lf 7527172394363048755240) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843385361) (lf 747682759690207244) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080995317913796782) (lf 140753863868436) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3391835)) (node (node (lf 65424633159703) (lf 9298239971626505338924) (lf 65424633159703) (lf 65424633159703)) (node (lf 680011) (lf 1130533259983028262) (lf 680011) (lf 680011)) (node (lf 66528440279095) (lf 135255768875116) (lf 66528440279095) (lf 66528440279095)) (lf 878307490117713936)))) (node (node (node (node (lf 1597573) (lf 918826693899681832) (lf 1597573) (lf 1597573)) (node (lf 1007679) (lf 8265006131814288850990) (lf 1007679) (lf 1007679)) (node (lf 14832804045) (lf 15973179502) (lf 14832804045) (lf 14832804045)) (node (lf 140204310192311) (lf 8560181070686570725444) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 112711552835723) (lf 900827140743299136) (lf 112711552835723) (lf 112711552835723)) (node (lf 46734412161093) (lf 7379562420672666271798) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 140754334613612) (lf 1892455) (lf 1892455)) (lf 141304358969537)) (node (node (lf 15101075601) (lf 9150404794865009737744) (lf 15101075601) (lf 15101075601)) (node (lf 12249124497688531386380) (lf 9371909871923351961676) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 68726792429645) (lf 1108019656671526920) (lf 68726792429645) (lf 68726792429645)) (lf 3309863)) (node (node (lf 11745452171) (lf 9150593959243499175976) (lf 11745452171) (lf 11745452171)) (node (lf 14295916691) (lf 16845488142) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347177) (lf 114360215797796) (lf 141303419347177) (lf 141303419347177)) (lf 3309929))) (node (node (node (lf 2483134469) (lf 1116999921515298860) (lf 2483134469) (lf 2483134469)) (node (lf 2056347) (lf 9371954891426951331886) (lf 2056347) (lf 2056347)) (node (lf 1843421) (lf 138005084799032) (lf 1843421) (lf 1843421)) (node (lf 136905775554793) (lf 9002947965552190685254) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 122891) (lf 1135017070347386952) (lf 122891) (lf 122891)) (node (lf 5839052807) (lf 9298122883533751631926) (lf 5839052807) (lf 5839052807)) (node (lf 16040911015) (lf 9529573384) (lf 16040911015) (lf 16040911015)) (lf 3187075)) (node (node (lf 125905692598437) (lf 94569274638376) (lf 125905692598437) (lf 125905692598437)) (node (lf 7449747527) (lf 9372026976508780085344) (lf 7449747527) (lf 7449747527)) (node (lf 139104127590573) (lf 1153035863212032012) (lf 139104127590573) (lf 139104127590573)) (lf 3522875)) (node (node (lf 1062952877763674276) (lf 116559775957036) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65426781003799) (lf 1269782) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880275) (lf 7674728331454972461094) (lf 16577880275) (lf 16577880275)) (lf 3342711))) (node (node (node (lf 4764917767) (lf 12885450816) (lf 4764917767) (lf 4764917767)) (node (lf 8523358271) (lf 136352327729216) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 1107993270875504708) (lf 1990887) (lf 1990887)) (node (lf 2056435) (lf 1153055660595642472) (lf 2056435) (lf 2056435))) (node (node (lf 1224988445433233416) (lf 1135043458626453624) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 57729259970569) (lf 7896125303430559924288) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 13288128520) (lf 132506789404873) (lf 132506789404873)) (lf 3260681)) (node (node (lf 127004935774343) (lf 131952670539816) (lf 127004935774343) (lf 127004935774343)) (node (lf 6510223433) (lf 138001997414408) (lf 6510223433) (lf 6510223433)) (node (lf 8523735143) (lf 8781532962685419290638) (lf 8523735143) (lf 8523735143)) (lf 3391821)) (node (node (lf 7717969971) (lf 7896125292435443646508) (lf 7717969971) (lf 7717969971)) (node (lf 1761481) (lf 16845668388) (lf 1761481) (lf 1761481)) (node (lf 139104933028053) (lf 134153707094086) (lf 139104933028053) (lf 139104933028053)) (lf 1597475))) (node (node (node (lf 13624270987) (lf 16107724912) (lf 13624270987) (lf 13624270987)) (node (lf 175926223028284) (lf 139652204838996) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693637) (lf 1044949473161969744) (lf 7315693637) (lf 7315693637)) (lf 1720444884832141374)) (node (node (lf 47832446984211) (lf 95667175669776) (lf 47832446984211) (lf 47832446984211)) (node (lf 1044949476249747652) (lf 9298239982621621616704) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9150666052578913616040) (lf 1098986069003108360) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3522845)) (node (node (lf 57728185999397) (lf 8855337967672552390696) (lf 57728185999397) (lf 57728185999397)) (node (lf 132506252353741) (lf 882790748511567884) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 13288128534) (lf 1974385) (lf 1974385)) (lf 3539291)) (node (node (lf 1107989974220161190) (lf 100067235512366) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810635) (lf 1107976778201088038) (lf 1810635) (lf 1810635)) (node (lf 69826975031351) (lf 891820483057057848) (lf 69826975031351) (lf 69826975031351)) (lf 918841536031588368)))) (node (node (node (node (lf 1597575) (lf 1135014319756378152) (lf 1597575) (lf 1597575)) (node (lf 1548459) (lf 7527172397661583638574) (lf 1548459) (lf 1548459)) (node (lf 17114603743) (lf 16510050422) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957968232630) (lf 1153030369411907652) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 112711552835717) (lf 1080969471201927232) (lf 112711552835717) (lf 112711552835717)) (node (lf 117111747322053) (lf 9150449851752004452406) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 1130538762373087342) (lf 7047274535) (lf 7047274535)) (lf 141304224751857)) (node (node (lf 352291) (lf 9298059812248247402512) (lf 352291) (lf 352291)) (node (lf 130305886871693) (lf 9371954907919625748556) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873101) (lf 639588116658765836) (lf 132507057873101) (lf 132507057873101)) (lf 3506477)) (node (node (lf 59926403964965) (lf 9298239969427482083368) (lf 59926403964965) (lf 59926403964965)) (node (lf 46734814781461) (lf 2056212) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445818464107210014928) (lf 134151425392676) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3244397))) (node (node (node (lf 4630814725) (lf 878307492130979886) (lf 4630814725) (lf 4630814725)) (node (lf 532541) (lf 117659958689846) (lf 532541) (lf 532541)) (node (lf 17248821457) (lf 17180876856) (lf 17248821457) (lf 17248821457)) (node (lf 16712130793) (lf 9076843028238220197958) (lf 16712130793) (lf 16712130793))) (node (node (lf 96216999387271) (lf 1080976073842098252) (lf 96216999387271) (lf 96216999387271)) (node (lf 1035937878814244998) (lf 9298167919530025418806) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 114354578161672) (lf 1908841) (lf 1908841)) (lf 3293443)) (node (node (lf 8412490009117514285188) (lf 95668786282536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7449698319) (lf 9298276037806919712880) (lf 7449698319) (lf 7449698319)) (node (lf 9298240007368016167084) (lf 90169483231246) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3440961)) (node (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 1540295949585891350) (lf 108862053597206) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2007157) (lf 13288128568) (lf 2007157) (lf 2007157)) (lf 3219847))) (node (node (node (lf 13356032135) (lf 13691805772) (lf 13356032135) (lf 13356032135)) (node (lf 8523341871) (lf 131954818023496) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 140754334285892) (lf 1925315) (lf 1925315)) (lf 1711436586065756220)) (node (node (lf 14026940559) (lf 7822176171160722800656) (lf 14026940559) (lf 14026940559)) (node (lf 12101532526851584983048) (lf 9298077853035035983936) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 132506789388457) (lf 2097160) (lf 132506789388457) (lf 132506789388457)) (lf 3244301)) (node (node (lf 8486322024707362447522) (lf 7379517376979811090472) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6510223377) (lf 138005084798984) (lf 6510223377) (lf 6510223377)) (node (lf 132507192090799) (lf 1153049057485979662) (lf 132507192090799) (lf 132507192090799)) (lf 3408207)) (node (node (lf 16308920467) (lf 8855401020266358947884) (lf 16308920467) (lf 16308920467)) (node (lf 1843413) (lf 16845684774) (lf 1843413) (lf 1843413)) (node (lf 1135043461982863572) (lf 130855843250256) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 783715955024183312))) (node (node (node (lf 3020005387) (lf 17046683683) (lf 3020005387) (lf 3020005387)) (node (lf 17248559293) (lf 138552827412566) (lf 17248559293) (lf 17248559293)) (node (lf 6778560549) (lf 1098992668690514000) (lf 6778560549) (lf 6778560549)) (lf 141304358887647)) (node (node (lf 10256777044238822162438) (lf 9371729694952907980816) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 614411) (lf 9372081002112122585152) (lf 614411) (lf 614411)) (node (lf 15906726059) (lf 1044943972181000200) (lf 15906726059) (lf 15906726059)) (lf 3473695)) (node (node (lf 128104447402149) (lf 7822338313941447966760) (lf 128104447402149) (lf 128104447402149)) (node (lf 132505178546321) (lf 1130517865075179532) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129722695761) (lf 936856480001851414) (lf 62129722695761) (lf 62129722695761)) (lf 3440993)) (node (node (lf 1107989974220161190) (lf 116559910174766) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827019) (lf 1269816) (lf 1827019) (lf 1827019)) (node (lf 140204444672243) (lf 936857579513495608) (lf 140204444672243) (lf 140204444672243)) (lf 1135014318145765392))))) (node (node (node (node (node (lf 548871) (lf 11274616867) (lf 548871) (lf 548871)) (node (lf 1405158271937331240) (lf 138550143057966) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1728667) (lf 16845946950) (lf 1728667) (lf 1728667)) (node (lf 136905775440055) (lf 1107999865461932088) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 42334217707533) (lf 900827140072210486) (lf 42334217707533) (lf 42334217707533)) (node (lf 614467) (lf 139653010145376) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 1130533264412213352) (lf 16443613413) (lf 16443613413)) (lf 9445881521099197104318)) (node (node (lf 19059408908) (lf 116557896908816) (lf 19059408908) (lf 19059408908)) (node (lf 59928551710733) (lf 9150593976835685220424) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722712109) (lf 1098992666072973320) (lf 62129722712109) (lf 62129722712109)) (lf 3227941)) (node (node (lf 15570641062) (lf 9298077839840896450600) (lf 15570641062) (lf 15570641062)) (node (lf 1080987069898653840) (lf 1130537656284774412) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1657386792527921232) (lf 140751447654422) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3162467))) (node (node (node (lf 7158066364012550996100) (lf 11544059948) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564827) (lf 8265105211006091182126) (lf 1564827) (lf 1564827)) (node (lf 2883681) (lf 138001997414456) (lf 2883681) (lf 2883681)) (node (lf 66528440393833) (lf 9076843027138708570180) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 918828891447050372) (lf 1135014321366990912) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7822338331541218279556) (lf 9371846809433940754486) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 140754334679156) (lf 6912794663) (lf 6912794663)) (lf 141303956250817)) (node (node (lf 1466531) (lf 8855391997673941401616) (lf 1466531) (lf 1466531)) (node (lf 130305886822541) (lf 9372081013107238862932) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091621) (lf 114358605185036) (lf 139104396091621) (lf 139104396091621)) (lf 3178809)) (node (node (lf 11068532865973856010252) (lf 7895990184446622285868) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16443416787) (lf 138004547862548) (lf 16443416787) (lf 16443416787)) (node (lf 1153054011597586640) (lf 8707755005684329529380) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3391859))) (node (node (node (lf 1105927) (lf 1135014320159031342) (lf 1105927) (lf 1105927)) (node (lf 12953559213) (lf 139650191573046) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 1130517868833275972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153058410315284712) (lf 1153056757825585222) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 95667176464518) (lf 1008922877850550356) (lf 95667176464518) (lf 95667176464518)) (node (lf 57729259987013) (lf 7527172407557188288576) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820872) (lf 11006148616) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3449251)) (node (node (lf 88859811084653856798556166) (lf 100066832859176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1504262754050555918) (lf 16844488712) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 1957999) (lf 127552879132686) (lf 1957999) (lf 1957999)) (lf 3178821)) (node (node (lf 855780147877691534) (lf 7896071249239915102252) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1108007568553951430) (lf 130852286480406) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727597867093) (lf 108864805060676) (lf 68727597867093) (lf 68727597867093)) (lf 3539325))) (node (node (node (lf 79791760605864921497911300) (lf 14362894422) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819292335) (lf 123158993305676) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 1130533262130511942) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 9445872513900345131228)) (node (node (lf 5570207763) (lf 94567664025616) (lf 5570207763) (lf 5570207763)) (node (lf 14027399367) (lf 8855401031261475225664) (lf 14027399367) (lf 14027399367)) (node (lf 132506789159081) (lf 135247849521160) (lf 132506789159081) (lf 132506789159081)) (lf 3195157)) (node (node (lf 31338833174565) (lf 7527136365566029725736) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843418129) (lf 698136016963354636) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773452463) (lf 936857579513495572) (lf 140203773452463) (lf 140203773452463)) (lf 3424599)) (node (node (lf 65424767508519) (lf 9298167914032467279916) (lf 65424767508519) (lf 65424767508519)) (node (lf 2040033) (lf 1130517866820010022) (lf 2040033) (lf 2040033)) (node (lf 66528440377399) (lf 130857453863016) (lf 66528440377399) (lf 66528440377399)) (lf 878301992559493136)))) (node (node (node (node (lf 1138821) (lf 819747494782369827) (lf 1138821) (lf 1138821)) (node (lf 499755) (lf 9150404811357684154414) (lf 499755) (lf 499755)) (node (lf 15101305045) (lf 16846225512) (lf 15101305045) (lf 15101305045)) (node (lf 135805995245751) (lf 140753863868472) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 81000834017446539126980612) (lf 1135007169977434147) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1663171) (lf 138555109113976) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 1130538761970434152) (lf 16443547813) (lf 16443547813)) (lf 141304359002337)) (node (node (lf 1581201) (lf 136349106503696) (lf 1581201) (lf 1581201)) (node (lf 59928551661581) (lf 9372081006510169096264) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 1108013059601661960) (lf 68727060930637) (lf 68727060930637)) (lf 3162407)) (node (node (lf 11745468587) (lf 9298113868637915480104) (lf 11745468587) (lf 11745468587)) (node (lf 7718215763) (lf 738675560569667598) (lf 7718215763) (lf 7718215763)) (node (lf 141303419363561) (lf 11006312484) (lf 141303419363561) (lf 141303419363561)) (lf 3178857))) (node (node (node (lf 2483101701) (lf 918828892922937388) (lf 2483101701) (lf 2483101701)) (node (lf 2056371) (lf 8855446057362144362542) (lf 2056371) (lf 2056371)) (node (lf 15101321425) (lf 138004547862584) (lf 15101321425) (lf 15101321425)) (node (lf 1693419988264484920) (lf 1153055658179723332) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 139279) (lf 1080973869248479267) (lf 139279) (lf 139279)) (node (lf 5839069255) (lf 8855392018564662329398) (lf 5839069255) (lf 5839069255)) (node (lf 15638257831) (lf 9395339272) (lf 15638257831) (lf 15638257831)) (lf 9482770504547611443392)) (node (node (lf 10773348921001831055364) (lf 9372026932528314974224) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8707854109071898132620) (lf 9372026971011221946454) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 140746884055052) (lf 139104396091565) (lf 139104396091565)) (lf 3359035)) (node (node (lf 130304812884133) (lf 105564659515436) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761367) (lf 90170355646486) (lf 1761367) (lf 1761367)) (node (lf 111830139851395719213236274) (lf 127554489745446) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3211639))) (node (node (node (lf 4764803079) (lf 13087719478) (lf 4764803079) (lf 4764803079)) (node (lf 4362592311) (lf 117660629778496) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 1071964473856475204) (lf 1876163) (lf 1876163)) (node (lf 1007731) (lf 1153052360450097232) (lf 1007731) (lf 1007731))) (node (node (lf 44531361898509) (lf 1117024657037197347) (lf 44531361898509) (lf 44531361898509)) (node (lf 57729259986953) (lf 9298059838636526469184) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487591464) (lf 140748628738056) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3383707)) (node (node (lf 127005338443943) (lf 116559507521576) (lf 127005338443943) (lf 127005338443943)) (node (lf 6510223437) (lf 2056200) (lf 6510223437) (lf 6510223437)) (node (lf 7584210991) (lf 17181032462) (lf 7584210991) (lf 7584210991)) (lf 3162439)) (node (node (lf 1071961176664227982) (lf 7896107278036934131756) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761493) (lf 138005219033110) (lf 1761493) (lf 1761493)) (node (lf 139104933028083) (lf 114362497499206) (lf 139104933028083) (lf 139104933028083)) (lf 3473791))) (node (node (node (lf 1006739467) (lf 15033983072) (lf 1006739467) (lf 1006739467)) (node (lf 1441187619047702584) (lf 139651667968076) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 140750777180230) (lf 7047258181) (lf 7047258181)) (lf 9335178535360133824700)) (node (node (lf 1243039678052057092) (lf 8855211853688846254096) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 128107132035269) (lf 9298167925027583557696) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855486620552901755048) (lf 1044942872669356040) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391773)) (node (node (lf 57728185999399) (lf 7822320299542938452008) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192721) (lf 10403020812) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788374702) (lf 11006148630) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3440987)) (node (node (lf 135801968418983) (lf 9372026947921477763116) (lf 135801968418983) (lf 135801968418983)) (node (lf 190223699558474) (lf 1071947981182058534) (lf 190223699558474) (lf 190223699558474)) (node (lf 66528440148023) (lf 17181802604) (lf 66528440148023) (lf 66528440148023)) (lf 900799095143424016)))) (node (node (node (node (lf 1138823) (lf 918841537642201128) (lf 1138823) (lf 1138823)) (node (lf 11585104751533025017898) (lf 8855301942174068244526) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16980353237) (lf 16846274670) (lf 16980353237) (lf 16980353237)) (node (lf 135805189939383) (lf 8707755023276515573828) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 95117487743109) (lf 918841539252813888) (lf 95117487743109) (lf 95117487743109)) (node (lf 97926681079912863791333380) (lf 7822284278442500816950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 1099009161364930670) (lf 7449944167) (lf 7449944167)) (lf 141304358904033)) (node (node (lf 15033958544) (lf 9371765723749927010320) (lf 15033958544) (lf 15033958544)) (node (lf 12249124497688531337228) (lf 8855446073854818779212) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 68726792233005) (lf 140753863868424) (lf 68726792233005) (lf 68726792233005)) (lf 3326247)) (node (node (lf 15772016811) (lf 9298167911833444024360) (lf 15772016811) (lf 15772016811)) (node (lf 16309215443) (lf 1130531059349127182) (lf 16309215443) (lf 16309215443)) (node (lf 132507057856721) (lf 127554355527716) (lf 132507057856721) (lf 132507057856721)) (lf 3342697))) (node (node (node (lf 4630618117) (lf 1135014320024813612) (lf 4630618117) (lf 4630618117)) (node (lf 9224227824150015983770) (lf 105565330604086) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17248821457) (lf 135250333057080) (lf 17248821457) (lf 17248821457)) (node (lf 16712130805) (lf 9076734941847163109446) (lf 16712130805) (lf 16712130805))) (node (node (lf 122887) (lf 1144024269602144328) (lf 122887) (lf 122887)) (node (lf 98531217821732469624815622) (lf 9371909859828724056118) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 78069083783176) (lf 16577781959) (lf 16577781959)) (lf 3195139)) (node (node (lf 125905692565637) (lf 7379472340983537303592) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436399631) (lf 9298276029010826690656) (lf 5436399631) (lf 5436399631)) (node (lf 130307497500845) (lf 1153051256375050252) (lf 130307497500845) (lf 130307497500845)) (lf 3350935)) (node (node (lf 1062944631225090188) (lf 117659287601196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426780905495) (lf 2056214) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 1153035864956862502) (lf 16577880243) (lf 16577880243)) (lf 3424633))) (node (node (node (lf 4765048839) (lf 13087801408) (lf 4765048839) (lf 4765048839)) (node (lf 516151) (lf 138551351017536) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 1130538759554515012) (lf 1892547) (lf 1892547)) (node (lf 2056427) (lf 1153056760107286632) (lf 2056427) (lf 2056427))) (node (node (lf 1225023080250851340) (lf 1144052856904466556) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 57729796874249) (lf 8265060184905422045248) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 13959299080) (lf 132506789404841) (lf 132506789404841)) (lf 3293449)) (node (node (lf 100617059360903) (lf 136350717116456) (lf 100617059360903) (lf 100617059360903)) (node (lf 7583965257) (lf 138002668584968) (lf 7583965257) (lf 7583965257)) (node (lf 7449927727) (lf 8781587005880947834894) (lf 7449927727) (lf 7449927727)) (lf 3457357)) (node (node (lf 11289920813158002606098) (lf 8265060173910305767468) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2040023) (lf 1130533259848810532) (lf 2040023) (lf 2040023)) (node (lf 139104664461525) (lf 17181491270) (lf 139104664461525) (lf 139104664461525)) (lf 756694357259911184))) (node (node (node (lf 7453250302387237781643) (lf 16644333688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 175926223028280) (lf 123159664394326) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315693605) (lf 1130531063778312272) (lf 7315693605) (lf 7315693605)) (lf 1720444884832075838)) (node (node (lf 3691175943) (lf 7379481334988652527632) (lf 3691175943) (lf 3691175943)) (node (lf 1663051) (lf 9372026958916594040896) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 1107993268392067080) (lf 7449976939) (lf 7449976939)) (lf 3359007)) (node (node (lf 57727112224777) (lf 9150485872852442087464) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085556881) (lf 1130511268005314572) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946281) (lf 15570108438) (lf 62129856946281) (lf 62129856946281)) (lf 3318163)) (node (node (lf 135252682399922) (lf 105564793733166) (lf 135252682399922) (lf 135252682399922)) (node (lf 2056413) (lf 1130538757541249062) (lf 2056413) (lf 2056413)) (node (lf 113039213253971786519593014) (lf 936856480001851448) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (lf 1080971122617221136)))) (node (node (node (node (lf 1204363) (lf 1144021519011135528) (lf 1204363) (lf 1204363)) (node (lf 1548443) (lf 8855337970971087274030) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 16846340214) (lf 17114587351) (lf 17114587351)) (node (lf 9150697582724241866934) (lf 8560226106682844512324) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 774698310208405636) (lf 1080971125838446656) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 125907840344261) (lf 9298023804341949300790) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927751) (lf 140753461534830) (lf 7449927751) (lf 7449927751)) (lf 141304224751809)) (node (node (lf 417827) (lf 9371846788543219826704) (lf 417827) (lf 417827)) (node (lf 121510062301381) (lf 9150666036628746534988) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057873069) (lf 1152999579327774732) (lf 132507057873069) (lf 132507057873069)) (lf 3359023)) (node (node (lf 59926403964941) (lf 9372026945722454507560) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135158293) (lf 16844783636) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153054011731837160) (lf 135250937036836) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 918829992434565166) (lf 11074117765) (lf 11074117765)) (node (lf 8389140541) (lf 123157516910646) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 17181925432) (lf 843877) (lf 843877)) (node (lf 141303956283625) (lf 1153049061244076102) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 783705509597364358) (lf 1117004870861127756) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8486466154191170060422) (lf 9371954895824997842998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 107756703105032) (lf 66528037642313) (lf 66528037642313)) (lf 3318163)) (node (node (lf 1026913085091496068) (lf 7379481348182792060968) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7449665551) (lf 9372063014101892137072) (lf 7449665551) (lf 7449665551)) (node (lf 8855504637150434525356) (lf 9529917454) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3473729)) (node (node (lf 61026049777679) (lf 138550008840236) (lf 61026049777679) (lf 61026049777679)) (node (lf 1540295949585793046) (lf 114359611818006) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 68727597867123) (lf 13959299128) (lf 68727597867123) (lf 68727597867123)) (lf 3375485))) (node (node (node (lf 108862792384647) (lf 14228414548) (lf 108862792384647) (lf 108862792384647)) (node (lf 1040447) (lf 136352864600136) (lf 1040447) (lf 1040447)) (node (lf 1925283) (lf 936857584546742342) (lf 1925283) (lf 1925283)) (lf 1711436586065690684)) (node (node (lf 14026940557) (lf 8855193839290336739344) (lf 14026940557) (lf 14026940557)) (node (lf 12101532530700077023240) (lf 8265096213702441074752) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136904835899561) (lf 107756703383560) (lf 136904835899561) (lf 136904835899561)) (lf 3375377)) (node (node (lf 8486285992611741450374) (lf 7527091329569755938856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7583965201) (lf 138005219033096) (lf 7583965201) (lf 7583965201)) (node (lf 140203907735783) (lf 11006148628) (lf 140203907735783) (lf 140203907735783)) (lf 3457359)) (node (node (lf 1089971177395601554) (lf 9150548925446248644652) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711852233) (lf 137999849816102) (lf 16711852233) (lf 16711852233)) (node (lf 1117027414004498644) (lf 134154378182736) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 878297594512916496))) (node (node (node (lf 5167489035) (lf 17046986878) (lf 5167489035) (lf 5167489035)) (node (lf 140750441922748) (lf 139652339056726) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906709733) (lf 1130537660848177232) (lf 15906709733) (lf 15906709733)) (lf 140204310388959)) (node (node (lf 1269907) (lf 100065222246416) (lf 1269907) (lf 1269907)) (node (lf 15772262603) (lf 8855355999663247949896) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 1098987168514752520) (lf 16040943819) (lf 16040943819)) (lf 3490079)) (node (node (lf 11342758052) (lf 7896125290236420390952) (lf 11342758052) (lf 11342758052)) (node (lf 132506252353681) (lf 1044920335097200652) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510992464) (lf 1044942872669356054) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3473761)) (node (node (lf 35737953558569) (lf 117659421818926) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056415) (lf 2056248) (lf 2056415) (lf 2056415)) (node (lf 136905775538359) (lf 1044943972181000248) (lf 136905775538359) (lf 136905775538359)) (lf 1144021517400522768))))))
set_option maxRecDepth 524288 in
private def p25994 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e0622b8459004d1d4614281ed1eea3e2c7c087509f3f013c0344f9d851a11fc02082e51f370c9c1544f9589063e5277bc28d09560bac77b470f8e1e1eec36880009f3315a43dac5fd08cd07c62d9823683df07bc0f882368f6716247c8474b8e6e1ed22fdc4a3050a3dd41db87510bf61ddc3d941618246058235fc6bf0e953e5e25682e5090613c279fc111133101b62528f3e80d713ec29f400180d600040364f9585ca13aa7c9c28300620a627c8c4fb0ad93e3e2d886610bb13e3637786f89f17046c25381489f131dec2124f85823607940a48f850e1d3e1e142811b094e052415b81e1075e187a7c2c7bb0da201aa7b5c1e50c5a1c9c7b54f83801a007424683ab05553e063bb8714852f00c414b4f7f88d613327bec45b0ae53dee29e845b0bb13b3e02e8ece9ef316c424684669ceb0a2c73a4f7783da3daa7bac4a3076e0ada7b9cf59009e1b5e3ca822380d207ee3bb86d683f307e411181fa9ee3120432184f09e3b046478e4f6b82363daa7b7c56d0ae61a4c3424f6d823605b40a38f3700d13dae24e805302910ae614682b89ed3046c07181e502921c4e07e87131ecf1e7c37542bd80b60af27b2ce7102153b0e02e8ec29ec70f1415c4f6185de120c2754f5f9ebe295c12189ae9ebf08fc11d89be9ebb0fdc1f882690d093d6e3028d708bc3048401f81388bbb094c78845458bc211342ee45418a8a112c2a0471b8f4a1c6a7acc49b09993d5e0c681c29eab12440a04f5380e2027a7a8c5b10bb53d3e13381f28f2f118c01346218e6e1e5a096c119006a0684096461d8c3a11543104ddd9bb637742bb8dd89e9b098c76647358fa6085c3a287349e9712c433d861a9e9306d40dd819101413d1e03880a09e8b04040504393872616ea3d5c7bd0f553d0e03880c09bc337846ec4f41824a06440134f3f83ce052279ec01b08cd3cee10f823103653ce609184b508cd3cde2b886d09e5b0b347964f3580ce1c1638287bd0da53cce2b8878e9e5b3cb479980668e9f1d3c799c7bb0da13bce00c8ef29e630b5c1658b549e5f063c0e347a18c961e826f0cddf0c4e37822dac4670caa16d42064f2d850a046c387874f029217bc15b47c1895213b2362c7c10d8a1ede3bd84268d8f1b1c3db4f2b85060a5a794c7bb0e9d3c9e1fc840b06553c960f3895c9e470464096465b8c96196a790c28308de0b4414b4f1f8ada063c11b4f1d88e200e4097472784161c3c3dd872681530be418940a5814a003c0544f119e22109a14ec415053a0caa78dc653083e18543424e85842a08347424f1984b602e40864eeb84a23baa78bc5d70ba2119a78ac2430a2e197a789c4291e2309d4787c7810f061d02786c2650d0d3c2e1de8eb70df519b620c866c9e131944335866d0b62121c2334f078da61ae600586b90d6d3c1627f83029e07194c2fe868507f616ea780c4290cee3bfe3e487789dfb09ac3444efb89060a926bac48502fa13ba6b9c47102590b06025804f058235d26b8c2690d050b06069804b009a011c1468d711ae612ec16083d51dbd3be62598ef89ae3013477d804b1ae13bee02384bb1df30b9c76f4ef7878a0afa77ac421022d3bce00f80c09de3076c11b4eef882a0cba776c6cf02113bae11f82749dd3092c0a046898ca61a22395c79f0e551eb614581210086009a373c7bd0dcd1afe35f87ac9dcf3b843c84ee58922010c1544ee38eee1d2a770c7bd0e091c362568ede8d871b0c3864077820201da15dc28d05753b7e14682bc9daf12ec0e44ecf851a3b5a3afc133004d1b26364875f06851bde76786f69dbb151c0e64edb86863b6675e86fc8d9f1b3c37b47cf8f9e1d7a0b1c65302c612d425c86889daf12ec15e4ed58246058a769c5c70d8a1f0432e4ed18196045a767c7cb0ef13b360c781cc9d970a341604ec99d7210a2763c1230976058a3d8c24704fd1b763d886dc8eb71f2c3ad46e98f3e1ba23cec7b10f393b16328866c8e931ef43a44ec389760582760c7790ecb1f2c3b24ebf8dde1dea75ec6c90ebd1b3e3678ebb8ef210a275cce7f0ef53ade36387669d6b1d2c3bb870a9d6710641984eb1848e3a52341c6530d053abe3a487bd0f213ab608080c09d5713ec29e4ea9831e0722753c4ab09d513d60c78537026a06d2279c4f3089213d2752c45508b615a2751c449089615a2750c6cb0f893a7e03c85031d291e8e36487a29d3b09047424e9b8f921efa74cc64d0a9619ca74bc125024e08da74ac18f037139be326854b1cdd3a4e10e81c89d23194412585390cdd3a3e26085848cbb192c32e46e38d921b8c06b4e8d8e761bbe3e186ee9d173a041384e89851e0a442064e87848639a2742c5110cbd3a0e0578e7c9d0339fc39d4e75891a0aaa2b8c7bb0e1d15be2b784530ae1031e0578e74818b031400b80c68f0f1ce4138474384e21b3636687428d6b1ad43c384468f9f1e943e747218f4a1c8238fc7cb0e3d1e862c1865f0f4239fe3e187c09ceb193473a4e7d84a639ee13a810d1cf31ce473bc7cb0ded39d62a5825f0cee39ce0868e718fa21bfe3c186fe8f931f2c3e44e6f84aa19dc736c2751cd71f243e587388de708f413a80830e82041c365c6cb0de539a6041810701ae399e37787c30dc109e61ad842884ef09e410682769ccb08f40824e6384a6042a730c2ff0651397e1ad834f163d397628082310819) (q (ReplayFast.packedGroup 6 0xc42837c2f90621419e2099066a0db12d40ae4d4b818a352a835c7c90ced0e560ec839501d141a60b48daea0cf1a8482c50658a9619da831c5e90ce941860d9905f891604fa82ec4c10b0d416e17c8344a0b314bc76250578eb2108a82ac53120a7026c0dc50519db20d12827c25f1ce619d2826c4b10c31412e25b82b8a093140c0dc50478ab219da596c5eb0bea2cb23e7c6770f9e0d12822c22b0369410e2e3865ca083171c7de503f84c607321d3c3a708190efe15783bea07b17d433a503b84b217ac33a5039862a1d5c37847378e6e1f1281bc45b0a7540d62f181f6a067052c0e34e2b8902120c71547059fda1c140004fdf80b23f7a818c471005e1b4c817cee1025d40ae0e2902aa05b1c2c0fd9017a02e01a2815c0d9018540a606580c4a04f016c7d750258b2213ba765c3d51d953f061d08fc0a047013408d80310d720bf41a28ebd0ec1397602c8e5c9ffb032c7fe50218e7209d280ac4912029407e006813ea03b05f409f45b38b66077a80dc041054d3c160398f048c43126c167802f08e2188280cc45b0896177a7d6c02b00923eb280bc2c10001405602182aa8c431884033501387860f04206501185c21e0a805c46f2015403e24182ef0f05403601580628f0701043c1500b85323cac1c6831520131d5c3b0463f890218fc275500783f6018a802c47d1e550ba625682e89ff3128401580cd1ff1400e23d812ea0030bbc2774fff85fe14027fec43907113fee250804d01a23fe60df8ff780ce3cdc0a342e985d20af27fac4bb02bd1d3e3a780649fe71acc7f8c6db011d3fbe7958eaf09953fb601d812e80a7014c0f28fb09fd7123c09f4ee7807a0b1c0978ee71eb13fa62248ede9fcf026c1964fe5890a04f27dcc4a91f713f8e248813e9fc3124409e4333893a05c40a3432d865a0fd41994e698cf639a27d3c46f1f4e3cb27efc1c5096a3b5272ec1c51cb93e167c28f2c9fbb1e443a483531e413f6e2e784669fb31de42134fd784c209fa7eac4270e4a1dea7e9c57b1b353f460ed83929f9f065c2334fcd895211fc2c484ec9f9711fc2764fc986123c827b5c481095618d427646338b6218cc7b54fc788220ca27e2c46d0c5a1332796c0371e593f0e13f821b03e53f0623c82989f771cac0054fb98b1e13aa268c4ab0c6a3b0a267c22b03e510fe268843f099d3e3e18080769f0f190c1d64f859d5e3dd27bccf7508de00ec3c8874905313dd623784ca9ee712cc15f4f6d88763682796c30b1e413c5626f8e9d8c7a190c2dd84669cd33a947b54e5d896a057a6b9c6e900151f2e25d82be8f8712b415f47bb80ae3e1a252c4a51e591e9e0268f6c8f4b0b3c7b9479f82da3e123c6c2411cd11e2e24e8fb88e4f013439345fb80aa17ea0b1c12302c51e2632b8e5c8f070a2c7dd45f983ce17e23c0c28b1ef11d4602b87508eef0a147ba4775823235ca3b9c64b1e2902a61a780a8825704640954131823204c2097c119025d0a6e141829a856f0a1415b41478236051a33cc64d0cf119d632686748ce7193433947718c963a7232fc64b0cbd19de32686768e8b18cc7c747018e8a1c0237ac7450de91cc63c187308eb31e0c3c047378f061d62360c7370d811cb639b872c8db31cdc36c46bd8eee1af23abc7a50ead1d4e3d287528e331e9438c45af8f8616ba392c7c30e491aee3e186ba8eab1f0c3aa47338f961cca0ebc79f03ad0e463dd83908d671eec35945af8f4e16ba223c78d088d1db63c584468ed71e2422343ef8eea0fba3b0c77107dd1cce3b583ee8e631dcc1f747258eda0fba1c8c7610721085e39982168d771cc410b41d78e4a075a005c6bb00151ace359800a8d7b1af400546c18d82002a7bdc661090e3dea7dfc4b305713e2e02b8f8a857b0a3415e4f5582423d521c9c655072504b623b812c9e0b0a3c782466d8ca219b278ec1751e393c363298f0c9dd304847744efb85163bea6bac4af1ae903a607f80e88b7719542dd4199824a0662340c6530d011a1632986848d0f194c343415f8246057a0aec12302b90c0e1478302828304840a0413f824204fa09dc121027504f6090813c82b7048c0ad42a785160a9a280c6570a0119ae328866a8cd3194433446678ca2199a15fc28d057d077e09381de8273048409c466f8ca219ba7dec2450cb90aa614582a8854b0a2c1524f1b84d23c6a763c05d1d8d3b961458ee49d2310647484fbb86460aa2799c22b044a07d20ddc6af0baa1ab20a4c49d02363ccc0a441b7836e08740dd4faf89663b7a7cdc4891f353dae2588fae8ecf05bc7b543bd87de1d9c1de4fb982de18ac0368f339e6613327b1c4b71ec53ede1d1877b0ec71f0c3b14fb5806201a27d9ce8d04dd0a6614182989f63046c0a44faf8cf618627d6c0cd00cd3e3e2438f8e8f7300b4034476f9d9e07e23b3c7670f721dba14bc28308de0a5a7d5c07308193ea627d867b0ad13e9e7578f589ed313ec330853a8c431b6431084ca8f7b014c7b445f982da013425286290bf11e6e3de879a9f4b11e41d085cc8e4f05b40f3872700d91c4e02780e303da0edc3898f8a8e5f1f2c39782168dd71bac3cf86d49f2b12b47ca4ec38b6218623a5c47f09f6162429f471782463b0a2fcc06d0b5617e43a5871685570a2c1554fa3889615b27cdc28b00823e6a036c11b00d91ade3de86b700f6002a7d0c0e301f9) (ReplayFast.packedGroup 6 0x102c1fc828b051a300419582d106160bd445542e5800a102c07f83f902020b94386802705160a34602883f18120cac46185891d39230e5b7828b18020c2c61088bd08760d6c45d483f820203fc172870d004e1b740028597051a30141458c0108ba11fc118821f044e0fe411682f31ec243bc322863d0cd630745fe853d036635d48758bdb03ea079c443470d85ca1b74002847f0462087c1fc812108be06cc386859705e63d8429e8707a1de1c1a386c21f046204840d9845f0246001423f8b6f0816100411383f918121c34600832b061614fc2ca8589182a0724343883f0ab2230a386c12117a600d40918bdb05e22e6c41380830e1a20240b38bfc8e1b048c5ed81650e1a2d3236ec0ff02023e02172cb4d0dba05940098015000a43cc60482e505d6301423b84a91d3b0cd460a447788fe08b42038335182a13ec74e8fcc85cb2d3423b8c01000a1b748798c0905a62dbc18580d31e4e059423f891901c20b941188227020212a425781c9019143ce0b2847f0b2e0bcc277902d97fa12bc0b68bdaa0031d3436c90169f63198461046dd88ee30045b78231044e1b7425484af095a30545ed81c9180a2d3402b810105923fe48004ef785d60bcc3c4cc05066a302236ec4771802001423f8b6f0dba162427d878905e630247938045061614fc099894c8dbb2e6c014800508fe2dbc60a8ef7169a43947b08c0901a60cd460282eb09e21b740be8bda9ec311fc2cb8f1585e613aa77bc04508ef001423f804317a62d3409682f108ee019487284ea8f13004c00a847f045a101c389c58909f613ac78a84ee8e1b013436e8c05094e0b3419b90e717251c1e322866a8dbb01343e18ef7176a0ebc60e80e321e207b437580fc88ef2e6c5a684af095a12ac5ed871318090b9627780658b2a3082002c2e500ca30040218bd3169a0014096c17317f9001610f823103720b946088b6f00ca30040218bd303422d34014812d0e0e1c2c36e81fb0f12303423b8c09061a034c16b808f000a019a23bcc0d17a604b438581fb169a0bb423b893b180a0b3c386493b857a40b223bcc0d17a604b477087910e0615c40d08477169a100411384951ec20b3c6028ef9097612dc60a8bdb030630743448577009a3ec449d85eb09913d865e9870d16991e260218bd318222dbc096870b03f62e6c5a68029002600547b090f30f12301425784ab17b61c4e60e871317693d865b78c1117a6068410f82310372102c1fc832f18120c344d9478989062f4c608812d0e1607ec3818477023243cc60287890b223d84872c64518411e261428c11081610041fc84070f12305423384f7093e4392879c2e9205b2ed45c980cd21e11c36816812c80cb2dbc60882e508ea0c3c8798b4d0052019416182d505921c3460640659e561d3436c808300ca43d60258bb4a1e70fe4205829306622dbc608830f043e08c40dc89b28e1b1c3460250f18096018a877c4810c8613aa803d0070e1543b616182d7204e318a872c5a90d69437606081cc9f43032c060482f80963e823d6c3c503ed0b963d682e5043e08c40dc840b01fe089c1fc810118222dbc60a8bd3105e0684198828b004e048c0e48bdb21ba06fc800c0c917250b9610f82310372102c07f83f9020230445b787ad17a60684417832f06620a2c013812308b22f6c800816505ca04b46028703094e015c2b88147037a032486fc0b9172540060918bdb08b21144400816b181a1644800482f97a6068407f8101105e0c341878c0918020a2c013812308a22f6c15482ef169a060c0b488008f5b2dbc608821f046206e420580ff07f2040409087ad21ca009c1988c0102ca0a341878475006e3014418808321d63cac3a68b4d0db2437a875c2c91699439607f810121c943a627382f4a1cf04040648ead037a032c7fb4f379e6e019a872c13d0242113c01350e384a609ca417c0ff020220bc4188026a1c34384186830916e943865bd830f18890b9676f82e50305437e0278066a1bb03fc08088231042009a86dc08d020d43660a581868a5314742948466a1af0d3c0469039020d43560928123038d434e3268724a1a30a2c1478328a19f149c28d8466a19b40ec77f8426a197115422485dea19314b419850c782963d3c0c3822b0b1e072275fcebf084d43161ae90c39c3e430675f8428a17f02bc1ae90bd8d9e043285dc10d034f1bdc21341a3834e083c0d14e1f8482020c0834d059c3e34141648e3280d716340354ce1858a0b4c67050b985a60b4468850b79c4a33e416b8e28a16b052c0e541cf8c06107c34241cb839e08940e550b39d921dca81cc2f9207142c62968328a15f0e3439950ad829607e2855c6972153158c85050a78c2a07da51cca5f040228e2852c14b21473ccc0e450a184d61a1a84fce6b0ce9427625c815c81d30e64074509b84923b1284cc05902b5425e2a6909584be19da849c4c11bd1424620f8f0c9dbb02ac76e508da11a070a09dc48b0275423e3028684a11b1bfc391508b843a086410d814b039219ec0fa50898a2e196a843c6930ac63d6a842c4e503110c5617c8314a107055c7a750818d7a1db283fc52b0a3e119a833c2550ce9025e12590668123025c048507d831e09ac0e6507b84be419283cc4af09d502460488026a0ef0ff419747318e621f1283ace8b0cb93a06740865ea0e70be432f90718e6e))) (q (q (ReplayFast.packedGroup 6 0x7ec3ca857309961a1423685b11949000628f8c0500d6147c0028047001a014c0328c0d059e017c000802b00ce1b4c36881fb0e923ca43ca8b93000a3044245800d066e0cfc19d8bbf178e13ec25a858d0ada053409f433b808e006c3bb833b0e1a050c461849b00ca30446228c7b190213ec3c08c7d1f8a30a2386c14311860034608883f189e31542c68fa918b10cee0a188c30936304400e806508de3dd479582990aea0c141cd833b118601946088fc50e190cee2ba874e8003126c1678c1116822d9c00086d30da21d2479482b706760cdc5bd883f193e402c5ba400180022dca407c02b16dd017e02f80048c4311bc795406b8a3e001411882272002301403581c702ae0534606828500a6001402380651936019c3688f2909360adc3108b8f16d62ebc03780f301f6203c359462180a60014023806500ce1b44794849b056e0a14369811917262dbc5da806f01e61ae2035c00500d6060c0aa80530a3e303449d8065182213ec2b685750b1a18847b48d9498930b3c610cc21059a31d2035c51f00d624ea610c2cf059220fc624493b980a2e4c19f8c1480d7147c6108c9b1e760014023805300ca304427d858d127640046068c0100ce11bc36987491e5615b4182844900d53086029806501c23e1228fc51f000a0174610822700b608c40e3800d00ca304435b8f991e5a2f6a7ccc2e100893cb660a8c9b000a011c02981470e2a07ec03384a1981a0b5460041478942051c793c1bf17253086113800500b608c402e81c7008e0194608851f0d6e04b460a8c0117b62e4c6068b6f05aa3fe2096c2e102591ade27d84b30b1a15b228fc227000a016c118805d038e006c0328c1117b62e4c6068b6f176a302424e802b05ae3fec7d68c150da61b440fd84fb09661d242b887951e5a3ddc6008c1d0f02306423684cb0aea15ac33d8c20845b3b2432f412d86423b92032cc1100ca2d347938c0c80cb059423f812d02423e94002801d00ca12ac11684fb0b123e647e6422d982a05940968fa5169a0014116805d180a016419f8b9280cb2d348168064845b2f6c0b68bfc80cb04b40b28fa5000a00347f2847f003a08b403284ec845b048423f822d080e190c2dd84670a3e0fa435b4fa5807e4402096cb4d025a2f4a35fc6bf1f49440e1f483889e3b3c7463a5101891606c409e50ff864a3d1278ecf1d18c543f610f83f90a8214fc243866aa1f703fc080845d08be009a87cc4b10ad930ee0de8571028d12362468c3aa1ef08c410f81010142029401f81b4a1e703fc080812300ba009a79ac47d007a3cd4791400182f20002876c3e507a60ae2875c2cd21d9437e25b82bea06311ac0b884ca81930164064502f848a197a80bc37d0189400660682cf18093fd602e8ff49f6308f47d0c2530f0f3c6473b87869f0b437c46c4bef97de2dfa389c47f00360074116840709521c4a6b9c0dd01891c466b980ee8d6f11fc2774053800a2dbc0298b93019a2d32029c04700b601645a68c0517b62ed4253811b050a00ac5cd8bfd01c605b402986b70e213e0622e844f06fa0dcc29f4c4185960b446204f69866e2e3a78ec2c518911c1e38384ea9daf173c2dd4e9d865614fa61dc2ed187532a67878278994311fc10f83f909de13cc22986430c8a19ac29d4c9f805600c45ba4707843e0fe43834c9b805e00ac5b54c978462089c08080c91dae0af2031c6d300c524ee244893a98770eac1524bef96d62de4310c04f0c4124ee190806a9187230c25a84b117e9230e64d84b917dd205602782b68e9f30c461b8fa918751c363868c9719423ea4652470d890e1c3464d8f6919511c3624385b10e8a327c5fc82e589f63ce2097cc0118120116244870c800b0b9460680051e4e2d3201ac74f0eed00161728c0d006a11c4022802916de0014118821f07f220541618b4d05aa0b5c1678c0118123014021832103662f4c15283ab025e1c2c0fd893b08a6150c29f85990cd520561728c0d006a00a45b78005169a405c40a8bfc88e311bc2388c0100862f4a40ac1fb0f2a1b4c770874900522054600846f05323cb41cd8c091d3a1334461862b18393a7624b849b182a3be460248c39f8a30643a28c20902b010c5e98f1d1735011601a80050912122c022403581fe040440a8027089e040407f8815004e0a34602803505ca3034002883f18020b1c5a6804f08de2dbc01b88c307360a643a686d91e4e04047d680671f422e4a461c03505ca3034002883f1802040407f8815004e2d343cb8b6f1186306474e8f2782f22ff274ec28d180a0b1c5a68037173640047e04815800a00d441f8c0105ca30345b78231043e04840d9881505aa2d3240acc0d02422f4c0918bdb02d6060c4088801010602343eb83731029230e606883f180211bc5b78037051a3014461862517fa2d340bc87a491873ec42ec479781fe04042308796907f1224176870d86420aa201ac2e5181a2dbc07f810118121c34013812102462f4c5ed803508e212740b5883f1186132c817879091870b5c5a6483f800a0b94606810101fe1c34013845108be087c11881210366048c5ed849d17a605ac41f8c090dba230c16182cb097e0aac60282bf079a21da461cc09181a04845e9812317b605ac5b78035169a034c026903100cd20fe6048b6f08160fe4600832b05a23e142ba853e8e1b30241728c0d16de) (ReplayFast.packedGroup 6 0x16c40368c1c808b00041798c11000201ac0228c010062165c02f8c05025e013c0328231044e051c1828325000a014c03386d30e921c4c8028c1517a60cfc6ba8b93039235ca0a3cc110002165c21c8380808b0bbc022412f85860b24166812e80bf017c161822300b60a3403590f317b60134000806518221c4c60a81470e2a07ec1938053201a2dba193c2c3051a43cc0808f9d18020b4c6048597064a328405381b102fd017e111805b1726089c146806b21e608c40e38bdb009a000425680651822017c5b78ff9064d017e1118227051a01ac879823100b6071c5ed804d000212b4608806500be01a43688571028e0c9e3d98c1484470a3403590f317b6013400084ad00ca304407f8101000a009c87d805f1f3a04846008bd308fa088c03486d30e923b848028f23060a0cea111c47f05860b4c6048597064a1c1c29d406b8002304400680050082300403582c905a6301460484ad21ca3d82035c00d000a2e6c01f8bd300823004014806521ea00ae01582230e15012623e8704805711f47f640019822000401582c31f361282015c02b1819011e090803f004d00ae0008c11020200ac0248047005200c4017802d06662e84053806b03623652023c001005601240238c1118023024035c4892021011e024800100ca3044080806b001a011c604832521fe029c065819b03620c9a035c06b009200ac1d98065182208c41138bdb1812013424e86b721ce071a1d9c06b009200ac146800100ca08c411381c917b6302460a804d076600fc0c182e7192e3c9c49f43b398220c9403280ff020243fc01380a7019604840cd83279e6a2f4a035c02b00020174024806b1df23022035c05d051a43cc01f8231044e01ac0e681891fe901ae0358c0880930004024800d008204a401f806517a630042388705173504a606580d11e862e4a024c3b300560a340008065182243cc28f8327009204a43618066825303fc0808047009a009c0908bd0809300041d9851f064e00ac14690f300ca04a40c1870f00ce01242c6432798220404065809f094a3ad4193458d8b1a019a387cc110d871b4c3a483268b1b03fc0808047009a009c5c880d90fad147e015828d21e60ecc00080650202029c7a2819b0196147c3ba870b03f6019c026804901b22e4228fcc110202029c0d88bd28767000402f8c1080570004608802b09f601946088101180a013c24d83b300be019c36981fb0e923b843ca84a5064e029c020847118022e6c2658f5905323f042ba8625073630647bd90fc864f0c14192832718123c8460044a580ca30440cd81b10eea2f4a02fc10100bd0ece0278c110202032c1d98029006202841938c008767032c0328c1102020ecc05090ff013e0c141938c09033606c46008f2117a61d3436187748767032c24d8b4300f20194020803f08e230045e983b3014a066c3ba87030e163ca477182b71e560be41a9900a87670104600849b00ca30441928c091fba0d7c7ba433b8336029a199c325064e3112015c02b0002305407a893a80bf00a402f40f580b21e24035c0db1d5900ae0008231044e07246028c15067e00ac5c9405f806200bc6008bd3064e06c4053402b8f12036c0624001800a000402c8bdb0056147c8008c0d101e12740028047001a014c0328c1100ce1b440fd85710f2a0ccc02f87890a9e20fc7ba8c0080bf0014023849d00a62f1c3cf8c308057147c800800100be304427d800500b2147c023805300ca12940358b7917c62ef401580670da215c41998f77037a43e4635406b80ca014c00280470a3e000402c8c1109f6017c19d84a5001a126c07a8b6900d62db207ac0ab00ca00ac03386d30da215c479480f517620ccc0de8d7281eb126c15b82850696304427d854700ca1ddc1d9858d06663e2c0de80f521f22d14811883f18a916362a38c1111862fd47d48bf8894b318c5bf8be9178200ac253875100ce32343688c3b21f10cee02f8c1109f6001400080590a3e0194252858d0676318c5f48bc10ea243e4646433b8a3e0004252805300ca1c3c032851f0002017c252858d182213ec002805921f20cec5f18bbd1eee31aa19dc00500020164023805300ca0cec015870d80ce1b447948bb50eee30722c6c00500b2011c0de870d18c62f8c2c683328e1b001402380530e1a2dfc5f4802b094e3fda386c005008e1d3c2c6c0530e1d12968758c75059e317a02fcc1109f6001400080590a3e011c00680530b1a162c252870d18de017c0de8c4900ca0014023851f000201642ba8c6f126e2dfc5b6833b09360ccc2d88571170a1e3c23684ca926f00140008059008e014c032802b00ce1b442b88c0d0e9f0ccc5ed470d8aea001400080590a3e006c00e805300ca304429484670912122c29582f52002060c5f78937011a25b2252cc110b1a15d403284b1094a318c5bc8be3177a317c635802b05ae3cdc7bb44a580ca304419d802b094a30845f48bc10ea23232252c2cf00ce1b440fd8f290f2a10fc3868bb1177e12945e6470d892a1ddc5fa879f186d0cee5bf8b6916da2e24167875080bf30442c580050002016428f804700a631bc02f802b16fe2da45b682cf093601ae3cf8b7280bf014c00280470a3e000402c8c110b1631bc006805f18422fa45e084a70f3e30aa02fc4551822162c2ba84fb000a011c02980650802089c167849b00ce)) (q (ReplayFast.packedGroup 6 0x2e2c59b500189ca169a080cb8f0df21bf435d872102012fe60a2820317f1196e37a865a81ab020c06a4ffb996a34fc0b98d3c9ff3099434c827e9fef121c240859c9feb157c341451d8ab614727f6c25718d532de0698cb698f71bb412e8c7a9e6b12a479a458d8bde0e342c6416b82d6365c8348cd882d705ac0b881771b191e4e3ce87929fcb2e3c37f87d1208d3f860668cd09fbb33746d881691b4105ae663816b19993f3e22b845d0ad13f0682785eb157115ae25a856a9f5b1a4413f4fa99cee1c6a7d3c4af09d93e76351852f0b3d040e04281029f3309141924f8d8a8e42527c2c24502092fbe5c786f90dde09143d98bef00f20cea7b2c25f1eca425255cc0c7157133ee1638cfa9dcf097c7734c3184b241923e3c2451861196e3e3865a80bf017c0d94daf9b5e05e46664f7b996a346c0698d449ec332d47b08d3e9ed32d3c5ff8179181d3d8e65a8caf019e335a23ec17508f93d860bc8d469eab135c2334f3d97fe2f740b68b4e9e7702bc8148d3e9e6b12ac3444b9984b602b45c7904f0df218a473f8fbc971717ac8274b6197322d840668b8a9a5f30fc648817916c932866508d2e8f8313b43e084ab0d05399e79a8a0c81ab1ecc73380d49e6f097c3da80fb1ec93cd655c8abf1def096c77b4f2da12a1f4437f8b789dcf063c0e38ea90156151c773810c9e4f36c484c8d4e9e3b41b484e86829e1717ac057904e9a93153c6a44f0184da3b4277bc54d171e3b9e73890949dc709d439c87c9208d0c36186865e9dc308fc32e4edd8c2a1a22749c3251c3e275a73dc5e30ce9147628e8ffe9c5712c43114d738bc6151c33c4ca1819a33a264fc60503ed326e29881b6992f0d7c646436786ce2c42646cb79015e1b8a640c0fb0b1931f65df873898f739dc5c74c7597c60c92635cf8d16f1318e1af80d698bf14b43364c558a6206d2627c23d0649312611f8e82988b40d433a43f387e6100c1984c4189ca167a61dc18f04d6158c1118b9309723aa2610c255184130de84a8edd021930c632f8ea10f6530ae1f890769853195c0c9823698431efc3e387438dba1d0a60ec23f179930661ac878c982b1a4c7ad4c0d821a0d64371c6e30df930262cd8186980b0d64157834298030e0c2d14bfd84de39e40854bf99a7e42646d54493815a096c249810c8e3702b412d810c8de31c6c3784bf59cee2de25f7c32515512fa611581c897c73a3413a4bdb89ce43625e8c0af1cf52f3673b9020978f02bc3c64bc189f606d25dfce771e312ebe115821d04622eba249c4930df11afe35f8796977b14444eb4b4d8cbe2d343e34bb59e32096c8464bb18486145c32f87c50d96436a5b9c61316e52e4e0e48b9303992ebe74b8fcf046d2e860628b9b815e353a5c9c05902c12e4602284670046030a5c7c0ad02192e2622684490c3d2e1637787b296ff0e1c6f14b79815e04325bac56708cd2dce3068466862b0d4c18a4b6f83263ffa5b6c0790f652dae129810c96d315947ff4b678ac6167a5a6c6cd04e92d1607d810a9687143c32f44938dde387a14fc29f09252d063b886079d42387a2ffc4670bfe05640fa45ff8bfe181c233493b831e06d22aec55d0ac2119a49bc64d1e01129613184a4828f19040a3449d893a40c2461c24121ad11f623e8ee6907f0b2c7d3406b80d63c72407c269214d1f2e01690f08c9f1064864439185120e422d7c64f0b5d075e08f81d68f77090486d47b584b240f23d9c245020d1e7e23f8e2a8f2f00ec7e04789848642223bbc48520391dd61468f628e9f01543bb474b80863f8238ac05d0f951c4e0218f548e2341ec77f8278829f09ac2b3814f1d511c3e1b184288e1b3b947cd81b28ceb097c33a470782963d3a382c40307591b7e11d826e8dbb39dc3e4810b03d219d2361c14f0ac23aa235bc6991e191636785810a8a3f01bc0198710894b3a4c13f44a1884e11e677f867488ef099c819447185f20fba205c23f20850ece1128219067714c40dc433381ae1b7c73b810c864f14e43364325810a041a111c26b0ac61a0a10bc6010f69078e127818d04de085c080c1e30381011e07f8101008d05261e2861c828f1984097c4370d5104a60f2814881eb1754335406d864214ea000c001169901ae6208c5f058e311202fc5310141011600e8f3c80033044000847f008a3054254806b0b1213ac27d8401044e15a431e86450d090116022805f0f1101ae0228c09182201ac02f8c05025e000403282f1180200c403684ab028e1b72036c06d00020bc46008031008a3044035805f180a04bc11180f5064a006c00e8c1108fe019410f83f909f616247d484671e1216c429d853d18320c140cd81b108f22f4c7958eb51e4503d600082230c7a01b41788c01006201146048c1100d6017c602812f009e01943cb812900ce1b442b88f290f762f6c07a8337172503d602f832701ea3052193c101205504a60948c088447011402f8223064b1e2460a422380ca017c6028c1100d604bc0228c090002088c27d8589066e15b40e28b928447088c60e4147983a051c0688b9300b2088e5ed87511769051e027870c80db00041788c01006201146048c1100d6017c602812f009e11fc032840b0462087c1fc800500a62dbc195801d0036019c77b830b0da61b4460a87490ae213ec254874b1e56119c23b81b308f205f460c8bfd17b6) (ReplayFast.packedGroup 6 0x1e40408d4d031608ac38f86ed0f7e1c6c08290410df203bc07286ba9a9b014c12385b904ca194c11b81b903b614dc29285db1a993ea67d49088a283062c8084d4d81962dcc06291410c5235328a0c0cb1a9702bc6a54ea1848a3a8289fc09d036516e6132869504fd05160a28a86873316e41cc81de828b05144a9513d849614e46a88e90a27714bc89ccd510cd141a6131824720d144de84f8a3e828b0514768513594a2446451f512f83b607d2890c14b04ce3aa2844c7b315093f8611e8e6e83bb19540ee82369f8304cc0bf4ab9803e00440504145a25e2fd40a2824721e63a4c55c86a31f813c2e73b87c903452ae612382630d5241a47f0414584c6091c8928e93224242247858ab9028944ce0a98186a26308f413a512f950e28047f2c25b1fc944b60c5904898eb08f463a512b89ca169c894c3e90705449e09981888f271e4c28c40f5882e03d259ac2f906a60d12517ca2f166a28d2892c69f04fd448e099809d036d28be2ac854b145d4486353827ea23f07640fb511d84921a4487947378e6e1ce288dc52d0ccd2fd65fa8ed0a2330804541424f849e095455f51178cf642b2863c267218d193e145828f21f2193a884c4192211445610e9098a2270dc427385a6a22313940c351058a0616f43374bf597ea441434886a3221f2a040638a86a20b44145fa824921e544361248ff8a2171a4408b51098a663f6e2e986669dbb09a476e466d883219b433585210a663f6a851c4ad08cd2cd62a78b34a107086c0fb45d58baa199a802c5b12196186a5facbf515093f8635390049d27099c0a58e930dfe1f4433a90950bc6151c8514e938e3a02ac631d08308ed30de13486050d2a1a125facbf513712fa685687070cf62fa25facf0117ea318c7f08c371d262942880c1c9210708ac3834e939c3e1bb473b86991d263c645004fe19c3e1bb473b8fe120162bc27f0ce1f0dda09848829107150d3a4e130827f04361c1a635c1d90e0d1b7e12886de98c7032c08b806580ca254a5cccea3027d27460ec823680cb01945424139831e3a540da8101807e0356242813e80cb04e461b80d504fa04e45cc810104c2274454080cb18c60914329818f00ca197c74b82370f8a076c36587b300f23a540d9848b027e003c00a800d16ea4372631cbef0dc2140c74a807918c527465cc80d504fa04041309069150d05168348b3481ab2a1409c810104c209fc1238dc5015e03540b989b9028a144454040d581aa26e209cca8502022e6409c824521061a64884910b00c231ac7f08e1f0f663a4c4e880d306e236fa7f0c6ed1cee4402635c0ab01a23f846df85e10b3631aa885c101173204e466851098d3209f45f786f919a2440405580d11e9a164c6df51018e3a2a1a841c101173204e46e24c6b9b8205dc6c7413984c2032c6358ff90ac6086c10e8247210607347a180c10156003c09c89b9010603540b98d2098d70984635827d150e41a488091079cee1f24622822b034544063768e1f137141a60c78bef0f9a1be40d14c6b84c209fc12389b9150e387c12f8c6a9fc7151c7ad4b999732441261bc9b916822a025ccc101173230da793c48109da11542ed4e8f818e28d261bc261048e09fc5008a8122021a545418f1906be153c37e87a31d1d2e6679d8ba10d321a9c5cc4ba181962e825ccca8514022a1c5cc8a828203032c08b8101048e26e45face1f0dda39dc8328a3e8203254c0808ed097df09143778e7f17dd04065428101147d068e12f8c36820304045fa81a29d433e647508b42968b095c5a24e67a0d23c2a5fac2571cce2a045a089b917ea3c2e12286ed0f7e2fba733c6990d4e2a1c7858a8297df1ecc74f865e8347032c08b81011e7628fc1018a0115061a5435391008203254c065811721e604020a2c083034504060658101022d010e0218fe282032a1451f814504fe093413281011b8905160a28a0d04fe0894126826517de399a0a2ca01028a28040568f26a20b280424989b8820328044dc8a87048202b40c68100a2032a1c77b8a808cb7091432d87b29aa306e40da803f1fd534b66968ce3019a35427f0cd251fc234fa5bac56516e943fe25a8568a13f093c2f5909f04ed43f60418d2aa1f73d0c02d82f49f83031c59880af1f8143e60118015013d3e367c686ec8dbb096436e86eca1eb097c08550f384c609fa39bce770e3b097c08641a383461c743658e1e8e0b10543828330862f0c5c39b8772999f05bc66750eb8a2e2c5a873c24f04dd43962a380ab0395436e22d84530c3d435e25c861ea193107c34450a79b86363c0d08d249ce7425412f8e72a13307340e480591e85423e0bb8cd09863030486a4ab99cee2ae48328abe95731f246188ab89e5b097c796508d815e0d7c3719064a113031c5994f8d8f923e3432682571cee1f24086904701561cbc0c581cca0ef1efc834ce7720cb095c5bc504784b219d40f5810aa07b41ac3765005815e401455e4f7b839a071c25a81609ec73d8c7bd80cd01a2349a735ce6b206708ec13a471f8e3e07040a181f2988b1f24622503184d2423a816c7550ec60c4c1f683a2a057063480846f1883214b433741a58de20692814c14303e9408e2738186a0430974823501d882a0ca2080c64d020140462a78bb4a01b2efc3764c63815e318a805c25f16f13ea67d486ec9e0f3c1c03450059676)))) (q (q (ReplayFast.packedGroup 6 0x2ece23782d51f252ea6235846d192631fc0968c689693195c11982290ca612cc81381c70ae528e651c8a48956f195c32a828d2145284624886550ca20eac2ec86411959283e5fb8c3e912319443298625025d22363ca81fb0f7922265f38be117ca04b45f6404d809a1e2a311c4b70c451ef616a8fb48253013414686570caa194c09091cd08ce11a424787bd1112188c5e78ca30c5a04a2444c6550ca622223dec6550ca61ef4444c623191d1ef632a865305aa315c311c3c50c4518f616782d51885135e2358577099107b6117822903e605941ff8405030e18f40f6849509b6135c25484ad078e1ef45fb8cac8f7b08a411781f317fe301c11982290392194c3de8bb317e207a41db8889156e153455947bd8f7a2eda444ca0f141617a450847bd83ce194c1db8ab715661ef42a58ba8910f31cc3a8cc5d05922d920f6c121045e08a40f98187090a18f432b865507fe10148e68467051a0f1c0f686430c8a13a44438891111a31cc3a882c91776309462983b70bf11d465a88b4903ce0edc44441ed830e0ffc202828d078e08bc11481f30ea2221c44881ed111b2d7c63682c918ad07b6329888d03ce07b45dc489196962f941648be08ea30a34117822903e6059416184e70ea22fdc5fd83ff080a0a341e38653195a079c446c891111217a44464bf78ca2194c21d86a88ea32f7c5dc8c270ea230e2443c3ff080a0a341e3822f045207cc3298887115a22dc2fa8c3917ee07945e7463d8caa194c255863d0c35474e61f862b195947462598c16a39f18ec64851cd8cae1954090828b0922119a8e5cc6518960b245ac51c988de11b462951c78d4e43ca8e2c3630a1e08b28e1c46f058e3d628dac4a9096a060a31ac6351ea1083e12a91b48387094413a820f038547062a68936a37f0dbc05690bca37b0de429885a2a377094c789502b817240aa8afc24717dd439e133915e88f702bc1ae915c826308048734039807211ec09846d7806205e424d86d71ee946e620a83309dff10a477f8674a36f46dc48d8361124546de1b5836515fd3ad61b4836f12310a6e01e90031d6a0a6a75cc4231d723ef239bc73704ed46d611f842709421dec3c28e7f0d9a3b8431482729d0308fc2888e812065160e2c191b38f461dfa2eac52d0ba946c6296868d0ccd46be12486a318bd03d634f80f4a35b09ac34151ab895a0ae22eac69d0ba93ffe2908ffea35314cc2eb866ea34f097c831518f8172414239ac64d031a1cd484b50118172404280fc25d094105768c782d5059e371a0adc15d02b6112480f41478b32051a2e9c24b0ba52da60cb8b68a34b00e4801423184620004281821f0371078e39181e29f6708f47d941dd81fe0772835d06b084d468e121865ca3430904083519f843207da7d9cfb3020d36b666b81691b59460e2419182a33b372466b82c91b9d466e17183eaa33302b48ad519784be12828cac017001a027a37bc6f70851464e25d8466a323097c49b518f9b960b246e8518d99b2334c1638cd4a317112415f51898482041282bd0570fa111e623c8428a0d741ac3bc518784aa3c4a8bfc12122fd461612a8936a30701041555181847a041a8bfc125036945f680a832ca2f7140c000517984be42ea8bbccd702da36b28bac483055545ce2f585f515d145c620c8328a2d304848b440998132009a8b7c45108be150a084c1a702110ea61298274817f003c00680be874f0ea41d3516d8ec60e8a8b5ca9d168a2ba28b4c12302fd43868708c10a2cf1224152516584d21834897516381f6458237bc6f7021545860d3810aa2bf2dcc3444daf892e132a6d5d15f1b5e36aa8afd15f19b205bc668515f82e205b46e04e8b881608fc745515d84a642f28adc25b2175456612990ba8c3f118422b861e83471f2473b818f04ce068a746c7bb1d1a40ca8abc461089e177a2eac4170ba945565a28a7682771d2c09d85e106591c7e12286ef1cfe1ecc32f80790e3d454e74d865ea2a3055c0fc514f840a37128a0d141150900ae164803100553cce0a28b909aa7052c7998476994332846a951499b5645246c7514d801e003406047c1890a1f028a5c1df046d174e29a85d30cd145260b48cd080cb0194768510f8106094c64b4065a21e0994032824904fd01960658065022d451e2db81de81cb105c762406581ca01928a2c2631e152e3e12e8b8ea287099c88351418b8e29c289fc1d3188936c61248261224903d612480f4837f06fc6d840e582ca0392875c23f0cbd16d625b85b4a053095c12f8abe9efb122c0c44bbd88aa3df20e0c6f90dfa1aec39081d320520702599cbbd1636279c2898b32977b43ac2878bbca1d743ac4f15117847a3a0a193c24b064d03960728ed0a11304cc89f50778496173c3354c318042006c6184fed849608da7d4c3891bc53d5609a81b69a9b13747aa4bf5836613ec181c48b0a750516010801b017d01d603a830281cb05145fa80e50d2209943d840e597ea051407289531a9a091c5428e67147d3cee7f683249a9b09943d89117224103960a2826517ea0394394c6910f6103960a28bf501ca2a141238a01147e02b47f6908900f23fe45409141147e091412381b90a0641dc32f471f8a0606da072c14504ca2fd41238fd70d3207842dc826d150a21bc4358a0115062a043258245015a096c7508a671e76081c39486e71f52) (q (ReplayFast.packedGroup 6 0x126c2be8f74877b07b46498fa5170d0cee4c3881712fa119c2e384d913090ade328896f12f2171c4bb864519090a5e2ca8c8482df30d40f688170cae1954114822f0242121423384af095607d45f98ca303ce257a0a3c16f028e0a5c03682b706762d9461f846d09363f143c8878f0f2a1d2479483bc86770adc19d8d2e877b31740fd864907790ade0a3816f08da0a5c19d806d0c9210dc25c86250c76315c15b8b5f23861e443c787950e923ca40fd83bc897311b432886530d5215d47b4849b09961e540fd878f1e521e443a4864918060ef45a742b7987205e45af416f852e0cec64791cf052e0cec6478c4b0caa08a4329822f02de112430c861b075e2f0c0f98b5900aa01b40188f6900d21b4479482b7093e283c644416f852e0cec6478147185a312c2de81ed0cae19541fb840502420eb45d2813f074200544a7846716b212e40b68bea828f18f4329816f08de11ac0a3416f852e01b432484c70f221e3c3ca87491e5207ec0b78c3518a61b5c5ae83bd893600c47c9888d102a3cac1c682f9077905be14b806d02de1d3c5d18b53009e1ee23a7c48f00da1954328874f0bb20e6c14c8bb300762d1a3a7c6410c6e32b2263c49b00da195432884c7091e05bc26584cd0aea189409785d9073631745d6803b05321d3436c8b65009e1ef20b7c48f09360a5c03686550ca205bc61c8c25173e18dc01d85d907360a643a38f290e9e2f3c5dc83af00aa0ada3a7cbdf02e22d420b7c17902de2d2c24786550ca22d7c31b85d9079e2f3a263c06d186a131c36bc17916b9131e26584cd0aea18940978ca6852f18f4601829706763da42ba84a300da3dd43c78f290e9e2ee40368b4f0aea013c36b429780da195c32984c718461ea414b8c510f26472487f878a852f1ea43d68c23098e0cec1a5806d03da1d4421b86530ca23da44ba91c312f625e44b987910e9224dc10691c5052d1ea63d684c7067601b40f68c89185a178c114822f16b21ea45f581f502da3c923d6cc2307d204ba3c5cbe10f1630923d4c6570ca643fa3c5c0570f15131e611863d0676131c224812f0f2618948e487a90f5a01b40f68f6907d225d23d6c57718251ea619d806d0cae194429d83051ed23d643c88749052f2d3c14b8c028c7b0cec60744c78cae195409084c70c7a119a3c9c641025d1d462f186bf9122474a31ec1ed0676194c7b4881b0a96207a263c33b0916131c6098577181d131e19d848f0d7e122c23484a300da18f46438c4d1926131c3c887490f2e2e9a31ec33b091e18f435fc625025e32443138ca6825f1944329812e8c7b123c23485e3067601b435f84f709460a14263878f1e521d3c31e86b50b562f2a31ec8cf07d222ba19dc2f30c7a07b4242879300da08cc1148653067635d40e48f3d12f625d42a6893e8c7b07b42428793182d0cee2cd8c2280db0b0c31e833b1dca01b43d487270ea11ea63d482cd0592311a3d4cb57058a2d4a036c2c306763b94036863d16aa310c1698c610f3731cc393c4370e4d1e4e2549024867718f403682c3067640543a58439110e1c9e32886530e4d1d2e0f6840907ee0cac7d283288e4f19142cd86a8867718f416181ed0e4e13cc08081ed08120fdc19d874b0656165c19847278c7a07b41fb840500863e1a19dc23304420cea31ec63d00da07b402191ca8c7b01b40f680430b9b18f45aa82c716a513267988b57059e3182036cb4f0e4e1eb416182d712c21324036817902e217347678be08b9b04842488b9717bd132626484d783da010a264c6250caa194c2648bbb18ad13263158c24825b2d2402e8ef880db0a3415681ed0cae102411a83ff07ee0484601874b09224734772901503362e5c2da849509660c141cd879300da32741d58c990b5617343d485711eee2f22036d1cd092a124409684c909ae15d4036412d9dca0c140f6874b03361e443c7879b0ae204b427b85770a3104b660583ff051a04841fb8657081208d424885b5025a37b47bb8bc48f2722245f884f70aee1e4c26b49618f5a0ab4161865308d625846238147a39231340a38c5c92c340541d58ba88f5b1c9c16a8b4e8e4f1e943938b588f4b04842428ab68e4f0b0c311cc2d03da195411486510ca608bc5e1843f17d607cc0b681e512ca188c64787270c4a18a42f48c8b12c2123c1e785d88c4719543298622887f1c5c3d6871483db07b421f82c31d9e2fea21fc7a5180e2f945a781ed02fa059409084bb172e122c2478c0f184e10fa446c04b0f7910fe5ff8c1b176e18b4025888d087d309e60986570ca615d42bb8569182d2f9660187a503da04845f246bf9916312c6478ba50b561afa5fdc7a5180d2fb60188fc897cb12445f24be78916304a5f2cc07172f195c32a828d232528462b4859316c91e965a781ed02fa1e946074a0f8cae194c25a85730ad207145cb833718ee164c64847a583da059432b865509360b3c3d2828b0922473479c84b917fe283c7e28be50c5628446514be59efe10fc2ba8be500db195c3288c1300da302a5f2c57b182d283e0f687a5239a12e4167878f1e52307c3a78bb68f4b283c6018c1b08de00c402781650caa194424787bd0f4a1b4c31287490bb20e6c5d94a0f98060594167804f111a283a5e7c6550ca62f3a507c46d09363d647ba8fc50c4a15d45074bcf897218623cbc2c70f2d2eee25b83c50c31) (ReplayFast.packedGroup 6 0xbe421487790ef61ccc37787551cfe3e141888fbd0a120e7c2d6803880af0a64185842b0616125c03f808d011609143bc877b1cfe3ef481790430b7e0c1c2848875007339fc8178fbd08e61bbc7c28299052e216c32583c9051a0a2c709845d08ae113c14084610e66039c01c8d9502ba36d408d8057094e420201cc0e7023200e438186b3056a0e421e4c28d051643a214bc299052e0c2c42d86590792125425c807907960df41b986b110ba023424b8833048e3a542148843177e1de225cc2990616127686087b287970f2c3f24497848a47121e5c0790616125404280830795125614c84658a0610be764902e87970f2414c82970616216c32c846508ba115c227846105160f2c217841506e21ac424a88d1106a09e43bd915f172221142b680b10a9e355224ac42b048a1dec73f904310c510c62e38eb8885f0a6414b830b0796216c32c83e108350f2e147828b066222fc764824505160a447de90430b7a0eb445c43c985163732185c29910de0a5e14582970876389214cc85b06160f9412283cb07d20f241a58299119a3b4c21743c987920f2c21783e107ca231a217c3cb0cb2113c230839b0bb210bc1f288cc885f1dec14585c71c5e10ec21743cb87960f243db43cb8f6e0d2c14586ef1cfe1ecc81780790a060cb421f824520860fa445f430b90b60c2c1a5843107960a64213877b1cfe40bc14586ef0f6601e4235c503065a10fe1f088b887970d2c1ec83cb11710a6646388bb082a0a62218c85b06761dec1f2842f884e21ba1efc25504e50f2e2088298879309143778e7f061a1eca1dec34f06b622f2185c30b06121f1a19dc6ef1cfe3e141d08fbc8607194c20e8e88852f10dc218829685330a3c14590d10656140c03c87c6852f0a2c62c8c5d085e3a2211ac597036d07b627d84fd039905be22484530a7d05760918467002a04fa01ac04b0069051e0ae918c825b05d46de41299bb205d46df406d883a0e2202ec05d132a2cc42618b0680bb01744c984bf12e5017626084c51609013660b8335180d00de26b804d006e017425d8ecb1d9d00de6018037025201b45a7804d0f4a303c2be8bed0e921e4414c4129982604a401b81ed1f4a05bc6014129980601343d28c0f169e00c4026803706961d2c036846f1e421d343a486d90f2204b40a38297025215d46d74147825a08d45a7412d809a1e945a78121181e304c0b8848b172e2f72094c28d0cae1954090848b23a2119a01bc147006e04a45ac87a516a904a601b8c0b028e04a463281470f3504a601b8c0b0f4a0b9c31140378606302c01b814716aa195c3298b5b0966284201bc037009b051c60340378606302c01b846b05ce04b417384bd00da07b4114822f186605e4026843f03e62f245f8895d03d204a2026c4bb096e2fc40268c9c8607302c01b846b097a01b42bb849718062d3c7b484cb0f2a07ec4468bb6853312745ee4037828e301c3d28c0f051a195c32a8653024200dc25984670ad2122c2c98c94806f048401b82b717ce2e5a01bc037180508d64468bc4806f00dc237828d00da195c204823507fe0fdc0908c171826125c24584cd1eea16d42ba86be806f01b40f687910e92304c7d28b71006e188418282970b32308a0a3c3bd0cae194c14c8147095215a42c78c22828f0a640a3833703da303c5ca8e5d056f2f740b88b4e85330cd460b42978cae1944181416f86162dc20a3cc03028e1d2c142806d03da195c32a86510ca604845ce803b02de11d414b848505320c244b68987102e204c4c48f2b08ce1d1c24a84d9095212ac26a8985130615e42828c9d0bca1ad214cc297090a05bc23a8b9d0076051c3a5806d03da048415b833b07360a643a686d91f3e2d5a19dc6550ca2190c2ec42b78cae19541fb8651080a0eb463f82b707420cec4c788190a1e119c26a898c852f05bc5ce803b028e1d2c03681ed07ee19442028297091e0eb41e4849b079631fc1d0898f12fa143c7bc43cb9f923abc25c43c998ee322c18483a112f90a5e0b78475173a00ec0a3874b050a01b40f686570caa19443298121052e0f2463b8309130e205c40989891e56260c28284670e8e15e424a857119121ad479c84b117d6323c2f88f8a87930a5c0b781470e9607b41de83090afa260a1dec14718150a5e0b784750a062e7401d814700da19543288575052e126c2658f790f220e6c1d087490b4e3f2463f86410bb10a5e0b781470e960ab403681ed18ee0c2417a896c82df2e740a3874b00da195c32a865102de31e4245853b0aea0a5c63b849b1ef20e6c1d08c7f0bb21904642416f973a051c3a5806d03da0f241e583df02de0ef41d0896f1032304c0f686570caa19440908fa509162e0423384d50a7505be0f6830b12fa0e840b78c8a87bf051c3a583c907962e740f683df061625f41d08c1a87bf2e740a383c9079612f4156806d03da0ef41d082f512dd0f2e32a8651091e176431286410c86324441f8c9503da3e945c643c9973a051c3a5806d03da0fdc20283ad091e131c1e484d1079625b41ef8984879707b403683c909a20d3c1e5897707b625ca1e5c3df07b226521e4c3cb079225b41a7897289a301b40f6865309a2186c31e897107b20d3c4c8463d8ca617a44bd83d9069e266230dc9890bd225fa268cc1f0ca6134460744c78736195c328849b1ef215d429d8c128973))) (q (q (ReplayFast.packedGroup 6 0x4fc0a581de81bf1174227853b01be13bc1e440df831e091c06f81b88be33f3c02b886f05be115c22784eb051a0a2c2f88147101917c602b83450be20e0201cc039116920fe03c8eb2868b015c7e7845d08ae15b41a28023002a028441f8116908b104c181483f831e09ac22e844f048e06e43dc853a90771a441934345868a0ac443d481f80ae21ba1a2cfcf064e1a3c88543159f9e117422b805710de0d143fb82b111a6092c2b684250ef61d5418a83270d2211ec44f4315831e1fdc00a8023014222f4042904906290d167e7805710de151c22e84570ada207c13582b1084a234c3bc877b0be21d6c37788bd05f20d1405580e100f2041c11e87b9113d207e0c7826b0ca6113c012801508c2206c15880dd01be234c1258237036604fc23b81de9037007424b4815883a194c00e80051029160e2c1842a903300dc0da4815886a3a2230dc25f20d50e9e85c90b685230a3c1458291074e186a409c5cd2395203604788b48fdb43043dd47e58562235a3eac037046608840da47b984923eb23d6c51311851ea622e844f051e0a2c87c832b065a1e9620c853c88cb11943fb4637847e2d0a2d6c23f1e2113461ad84d089df08f48dd42278d16194c7448227043e1a1431b866a85bf0fa416f835b00560d5445842df87ae219c21287791cee00ac22e8457168a0b7c2b684ef1eb616b2277c68b1e32130e158884685bf10943bc8e77168a213c212877f0ea618141f4802b08ae113c146801510b621d415790ad09de203409f84c31b4a37fc0b982de8f370ac43fe4363a36e0d8c75a4793851a0a2c3c98d05058e0b3c6764793851a0a2c70982c11c651d5e3ab877e8f23063c31ec26b0c7900ae015823d0bba00aa3c7cf0f04e51e2e3fe87519c3e20da3a7cebf0f75039612586d70a5e03948ab46bf8d7e0c9c327474b840209da37bc34f08511b6e15888d48b5b3c6441d402b8056043c42b44a59cee2d12073c89b055e2252015c5ad01ce3bd400e8023018202bc01543ad84ca18f402ac21d1ff100ae22780151ff2091c09e828d051635046a18d3d1a7234ec65a8ffb00aa00aa073c5ad01ce007401183ad01821b3c78c9065107a22142b190b4875b3fe4124844f0842005412381410db60eb4011801d094a030c87c81890b223d8a1d6c6991e360994227828b05221adc3418f5b07e23d440c484e7075a0faa252c6990ac6052c25246db9ff200542278247028242147fc8247002a113c0a08457003a1b6c2b18ed502fd1b6e34c82650d6e1a0c20f861e8b5b1fb4158910d0ff9039e36d80e70dee46bc15885ac8e0709a430290831fad039e36d86bf021e039c45346f786ba1fb2073c35501cd1b6e36d834f06ba043c3fa46db869e225a36bc24b0a5e19a2368c24b20b11afe1bc84c58832131235dc18d01722ed2324c44f08c2176c2ef8643882e1a8c297909a8c7b158c0e646238a5e24ea310cc7d04e9186e20b83ac8be30a3c145853901363aca2e4c2b11182117422780150516008c0538543106e02343dd8d311a6e1bbc1848f8889c7138c2d345b58a2e38b22d6c35d0ff915c612e906a86770cec744821f0cd60a2c62c829117560eb41d084d886770a2c62e8291175a0eb419d44d98562232226bc28f05223294653840c89ab2cd43ad86ec89a30d743fb44cd86ca10a2263c575070d1316147828b216112ee45588b108ba113c1478291116a14ec2878c11192a103225cc25f010a325a253c35f06a21fd224ec8c50ee620e224bc0df0009125615888b488d73a6c2054465815a210a21fc0ad10910f2e1e588bd0a2e20ca1e5c50f0a2220c21e4c2b1114d0e761318f2e870b0e141c4841106050e4620f840c86770e84431430f8fee1ff428887da8617095c37b42fd916e0cdc19a8e7285b7104486842b181ce023c08dc11b051a0a3c1488057087610b421a82c518de31cc206411b851610ec216843518ba3164744408f81ce0a3408d808f05a60b1466a408f81ce023c15842c185aa33ea158c28d0516467208dc28b011e046c6e4428185ae33aa08dc28d0516371c073828b059a33e407382cb059a0a2c67780e7059a0b0c227828b0c8a3ee419a8cf2811f21bc1a5808f050210ac3bd86ef0f6601e473f902f0a060a2c7de85bd02350a0614080e705860e0a140c08f0696043c21487790ef639dc37787b31f0a091432582810582043405b82b08583094c42b42b18216038c28f8299823a047c35d429784b646fa047c34b01ce21bc215877b0dde3e1473f8fbd073e172407587b3006640bc3bf87530ef20a5c161864b05021ccc17c82fb05fa023c1c485750fca1f5486285190f321acc16082b105b5023e065834b08561dec73f86ef0f663e1401980e7048a0a34145810f011e1dc40a38dcd0b3646ec44f408f8502023c36d87d510ae1acc05b9158852f0d2c19d877b085621ba073c03901ce21ba0aec39d0e65039e14c8057887210ec2168435190632147444039853210a4073805700720a2c3bd86ef1cfe0cec3d98fbd205e01e42de850302371c1443140e78072039c3bd86ef1cfe1ecc187902e81cf0a642144057853210ac01c885b0ef60cec21f403980720fa442d403985320c2c24e829906160a5c03c803900ae0a2c42d824508521dec73f902f208611aa02bc28b117e1194196403985320c2c325808b011a01fc24b805711a2) (ReplayFast.packedGroup 6 0x150c609812f006e19447b48189062904be11082290b3609fa035c45d0ca2113c2a18037051a0a2c0358c6717ae313464a8727025e321c617862508f90a06121812d8d8a197a026c025051a0134605411584662062061c2cb0501012605c80af0fbd00ee6d68d94806b0cec26b4025804a012401d886f06ea0b6c29884c505160a3c208832b0a06000418180790a8e00d2024c3d9018601241bb40c3807610e4437404987b2012401d886f08ba113c00a828b004610d4216811501420f6c2a190e11d12030c04680850fb5030e145812d17060c245bb4049818600ec4378025061e158c41e8f190df21bbc0248097114e2db440a430f818622a401d886f004a225c18783cb0092025c1e443cb84be193401d886f0a8e1bb437a8e770f92042c33c834d05f222541f783d1076a226a061c3cb01850f6e00e80051d120884119803703650f6601d886f085a10d4012801d002a008c32880971d12029c00243cb8076044443743778562230218ac817103a145c40140c3862a00ec437811b01860f9445b40c3807621bc08d8023002a0284012801d0ac61a5c061843506060f945b087f2862b00ec437831502360f943f94315807621bc2a383e5062a08f412a903d06490c5608d88aa861f00ec40f412d88722dec5be8435085a3a2201dc03b0a8e186a072c35d069e1fd201dc02501ca00ac01d88c5025a163c015828d05160c3c17a88b6861f0a341458361052337641608dc8825b0094015803b118a0d3c6f180e5807600942c9802b025a03942a3834b232103963f288c5002a008c07280a710720234695412d804a0d2c0158547052204b4441893704b2215c6d8884e852300941a58547230a00ac441422788420e0a01dc025007613142c986be80770094015803b0a8e04b210fccf9061e340a096d1910fc9023e8a99094807700941a584c50056151c01d861b11ad00ee210808e806b1f9484a82b10f9a20dc37791a0804b0a3c1458025069600d4437812d043e10648b8832b0a7201e401d421f806a21bc01282b106b6234a096c03510de0ef4012403b884e1dec377810704820d6c4194035804a0d2c7e7803508220b6c8bd8302806b00d4012403981b2001201ac111094e22f41a987f6804b00ec01a80251f9e0054147828b004600e40968315013e029c1bb8fc6825b104c422821f1d8900e601a8039004a21bc09684ef105904b621587850d9a1dec158812d0dde13bc147828b0092090441f8106825b0f2441b82532065039e073812d1cae18a4705412d8c4e18b470840e79c1e396c3158e54807700d401c80251f9e19f401d843310de0b7c358841910de10ac3bd86ef09de012641687bb112d00ee3298e89182200ec035868f10de13bc44f882d0a26225a01dc01d002a0a3c145802306620ca424b809e806b00e40128fcf0a8e117422785030a7a00d4347886f0b0613bc44f40359f9e009422e844f0a7a0a4401a82df044e10744374035804a1174227853d0a063f3c01a886f0002211201acfcf004a0a4422785030072194c22b828d002a0a2c210811701960004744841f0cfe00ec27581410092360470e8cf91aca38a4167802d006a38c2024c28d01ce38fc6818da91ad204b416a804881cf13bc073430f858e344201dc0cb051a0a2c1618f811ca235ac7128e391b0e342c01d80348073043c01c429188ba113c3d2853e80733f3c1488547004a00e4187838584ca1ee2187d0f9089e118418a886f05be176426c842b0db61dec377830f08ba113c29e8e590b8e160c46943158ca6107421a845d089e14f4147828b1d120cc40358c1085233f3c34883451f9e009401c869b0d221a5422784610bb2117429e886f0cf6151c087842b0ef61bbc148830f861e0ac43a842919bda10ac36d877f0f4615fc31586271c1900e67e780250ca61174227801d051e0a2c18a80390d361a4429e8291070a3a24608806b092e0ca21c2c41510de0ac441b87ed11810d1615888d28523009422e844f0a7a21bc2a390f9068a01ac2c187f7218a20ca035c3cb11a620dc28988c080730c547e7865300720a4420b917b213500e618a80251f9e117422b844f051a0a2c29e803921f20d142e4886f081e0f6c1ec84bb060613ac21c806a868b0a3c14591b88073009422e844f0a7a00e420784150b9221ba01cc039022a21ba01cc025062a3f3c3298e89003a0a3c1458497203a00e218ac0251f9e117422783f1080219f420e886f07c20c5429e810f051e0a2c87c833100710c5622e844f051e0a2c087909b21f20e1474e40db8fee430c419403988ba113c29f909b0b910096012805710de0d1418a854701b600e4215877b0efe1bbc3d18793097a15fc281886f1f9e0b7c22b844f09da063c1358015056220340e280d902fe06e4774887a901b063c07081c700f205f449d8239020d1e4e437842b0ef61bbc146828b05ea1e4c44a823d22ba041c2f8c0ab01bf01e4070403981b6091c0c78fcf04d6009402b886f05be0d1418a854708ba115c227828d051600e417a84ed01be026c06c81c702fa1ee429d893a81bf12f412381b90a0610ac8d9857e807309ac43782df08ae113c27587930f7200e206dc45d08ae15b2012cfcf0ca60d1418a80571036117422b85f10ada09ac437837301be092c01285030a8e160a012c18f046e113c012801508c206e40da80db038e)) (q (ReplayFast.packedGroup 6 0x41fa15bc0150bfd08be00a855c8453005486741f5802a14a2048c015012107ce00a8f4083cf005479c4181802a3c5a0a4c0151e11045600a8466804f005401340e5845e194c11480e503ce308c31d814905fa0cec15b84bd006e06042648f31022a17320a4c1f30291079e0728bdd01ca0cec117822903ea307c5ff8037097a060415b81e7128d0bf619d84bd01ca00dc0c282b71295039619d84bd006e06247b480e506ee194c17e40e586ee308c19d8ecf097a00dc32886531ed206242648f31102610dc08a83c912b2256c4a480e512a50f263538653127a25544ad81bf12a5045608a8c23086e19445fb859912b224d44a98315064642cc4a643bd884e3c2c3bc437786ee3b3c1de8547184610ec19d84bd0ca2194c7b4894b12b2256c4a984c91e62204c2138593022a24dc3bd8955126a39fc74243bd984610ec1bb833b097a08cc1148653039a02ac7b4895b22f2254a1bbc33b097a00dc0c4433b981e308c32b86550e4e19145fb8345006e2ffc5ea8b4f181605cc19d4345802a45a46a6433b92960b4c1668c031f2e301a18ac03717aa2dc40d08c12861f07142b94115806e08cc11081b31f360452181c3031452152c51643038ab2153c59742fd92f6015c49f42df928e2524100895685b70d7421442b197c6041a147c36f1e2501c600a81b9036a01c43af428d84ca432204cc01501260262145c01509160b92023c015008e0012126c35506b62bfa08dc01522ca2dd2012c2530049015e8108e711e31009611e8f10803b0c9c3208e90802b005411e801d0bba21ba00ec01d004a015a00ec3e70876007202bc3e5023622da012c3e708ae11841e98619049a0f94012828d0236015c45685e9209e0bf419c8e42849b0f9c1f2811b1165074e21387850d9a0954898401d87a6009400e41618bd2465a00ac01510ad007620e801c81cb09542d640498d5e0c9a01ac41d0d01008e11e83de803b1a1c34082690c3d005608780150226008c00e80c101ca009401a8f4d009221bc26887f70fbe153c6ab83870e220ac43ff883b0ff904f634f832681cb00d4012801d0046039400a811310de117422b844f08c23ccc09e816110861c444244161822621bc00a816108ca10fc1b781bf84ba47020b0c11322b621ba09ec015004a09943dc8345098602b46a4412f9a9e06fc6f8402b84c63aa200ac12f021e0054089886f00561e6c3f28fe5098504be0878035004a007401180e581823d3200ac035048e009422780151f3a14bc8d786a30dae192408784e5027e3d2206dc24721e501ae3488f0c807b365c66c81731b8100d606d810f21f200d401e834b022621bc147828b00d61f6c3fc87d905621ff407287f7098210a43bd877f0dde1e8c3dd85870fea140c75940e58fb6193c3f687f480d701ac01e834b022621bc214877b0dde0394097802b027904be70f883281cb00f41a5811310de10a43bd86ef0ef239dc01a810f171e074c1318e770e3a02ac0128457003a3c2c0e5822b188a0582035c035007a0d2c089886f05be036c2ba811310de00f41a5806b027a039426090c510690396089886f007a0d2c08780db0606115c227803509da00740118691018202bc6ae406b822621bc01e834b08521dec3778779021e036c2ba8671025e098c70f806a81b700d4087803d0696044c437824d05b6036c07282dfa186200a072c11310de00f41a5810f049a0b6c16f80e5027b430c41c40e5807a043c072824d21f200542278035027a044c437834b08521dfc3d187791cee1a7c16d828f05161c7405583e90716328475985030b0e05e40ba8cca85b70b7c3ff87110fed093608980e50d3e043c01e86bf2251074e3ef8e1f104504be0e9812f04b61f7a072c10f01c900d6087803501cb044c437803d06960c0a01ac01d08ae039401a82611daa043c089886f04ca093401e834b03a61a8c35f90230705074e09787df0ffe47043fb41998492449201ac01d021e43e400280e5007a0d2c089886f006a09fc1248302806b008c22e8199007a0d2c01a811310de09f411b81d305b60c0e15890c10f150b6e01e834b022621bc3518691025e1f6c3fb87ff0fbe090412d8734825f04bc41c843f0f1904be21487790ef61f243778e1f1066425c411406b8f92441c03540e581ca00f4097859b08ae113c3228f14825f00740878263004a008c09742819e163aea072c263021e009400e802301ca04be879821d21b90396158810f007a0d2c089886f21b210ac3bc877b0f921bbc3c586910d3e01ac70f87ff0ff243343f340a784ca1a0a035c839106a40ec414403d821e00f43d4811310de0a2c01e90f9065a140c8d7806b007a029c8d782b1106d029e3d4803c80d7431403540a384be42fa035c7db05021ff2026c2c91c7100f608780150046028c01e811310de10ac3bd86ef009a1fd43dd87da809b387c01e8831010a349a01ec11310de0394089886f077a00ac012803d015601342d1850322f223144618838809b044c43783bd007a02ac01586a32176109c12f877b11ae39fc24e403d802a008c05380e0806b0ffc1fb8457009a00f41798727025e43bc01a403d80d60134328845d089e0a34145803d0a7a0dc44098494807b01ac146828b1826204c182828b18060a346078c0708ea00dc012849b17aa305c01e85771fde05dc5a7406b809a01ac22e8651089e) (ReplayFast.packedGroup 6 0x48600281f4822b00143c0409f800a060202fc0050291009e002811480430014013401383e219aa002c00508c6004c20884c48027004c31a869d02ce0012009c635000a048c231812102d6059422c845109da131431c81ff03f22132002c005021e214a002c635000a048c231812102d6059422c845110a6017c32284ec800b118c0098021000a20ac04f87e9010605a2324c5590d75190620c911a8c6b18d4231463b8476188231ac12102463f72311cc7d1dd5187e12986208c3732a413a46198eb209e21d3d0b7074e393416a8d0a8823081443b440b8a2e10b21ecc13512750c5e20c866e85c3169427d85a68443038c02886b284170b8415e41e78a2e0c5a0d6c48108fe199a07fc1ad035207ba048c0e303d203f2011c26721aa063c0e381570822079c0488231046e091c23b894901fe099c86a818f1d9a151c30184770046268410589a304a641ac30c420b84ce43540c781c702ae104464f402384ce43540c781c702ae104423b802303ee18144ab402384ce43540c781c71d9a055c208854708ee08840f08f65212a31143e886ed0e721bfc403880b0f663e14011871d00de038c019820b00a23eea110c18f08ee256a07fc0ff04ce43540c781c702ae10440f38091046208dc11c8ecd0a8e180c23b8253044225644ad8807101619dc7b28c450fa21bb43df81050dfe102c071871d00a20f62110c26721aa063c0e381570822079c0488231046e091c30184770c7a08844ac46198222265a110c2530c4a201c405895502221ac44a98f1b183a398c13c835b22ba2544028877b044203cc37785c707a11846021832c81ff099c86a818f038e055c20881e7012208c411b824708ee2522048c18f08ee099c86a86031d9a151c0e3815703ce01e404d8411012203fc11b8239048e184431e8619035a1c7c3e6877b0c36262430d86f71e7d186e13390350ce518664b589a3020e095481e461184ce43540c781c702ae10440f3809101fe08dc123809b00f2180c23b89590c221f1c4aa850f004a04444c0461192d225ac4b3850f0f8d04a60948d9483cf099c32a86531d9a195c0c781c703ce1f542958ea28823099c10d81d903b60244208460384ce063c0e381570ca2092c301809101fe2742301c24b0ca2099c0c782311de210422ffc41f0c061a2c1358684835700dc0d5414784ae051a126c34f0499176e34a870285830b4416043f58d1a0fd224bc26b092d173620c91a88b93120431a4233844a08ca2d6c52516dd163601b8bd48b0705945fc41e38e82078a15bc267056d15de23f8f7c86ef080484f423384660dda2aec41f086a1a1221bc41f00d709241328691086e01aa29ec68d18bd073e1328695039d14a63c78426881f1a3c207451f849614e4829451b8136326a26cc6511fd9135e1358236828b051487144d5847a461a264c24b0c4512ee11e8bd08963094c63a427383fe09ca0b3c167004a21aa0b3c3e710f212c4129823d20ea0f740b344b190ee0814231d1691011117e1298e8088131d2c2528738862b107485541458e7239dc3e4814484431b14770414781f61632092c23d0249051638e90e52129049e20c91b0824b09cc7d987390e8201e473b8759021a10a4055834b01c100ee39c90328037090c288836904590016002826510fe006c00282630026008401d8821021e1f7404f90fc8077006c0028263024600ec84a8125021e0512092c547025d00ee3e886ff171e00ea00dc27b000b001400d8827021e1f84072845108c619442ed840908be004c010809f062a020c29e916f170e0dc414e816680370014110827f0d4e117c22886510a7a209c32884bb18250016092812700360924002401b803612c48b481230242051c7ee8800828f45a400980210992051c0b4810f013d051e09181210342051a0b4c1230242348c65781691a41132608787d71c3e1bb473b871b18622012258c125024e09f4002c237021e00120b3c87910be171c43b401b803600ea0a3ccc71b1e05b46c6403b821e1f8200dc0011d2e117c22c84510036132429e916f0076165c19083711dbe048c090818302d6051c408403b80260084065809f024604848b4803b1a42348c6928167101100ee8b48123024212c401d80d309a3334466381671999132613e8dee800b004c00d8021013e001202fc24700260494090802100be45fa262c12302424522261c4c3098a359c1698d60898b0b241668d62898732ec65c82c5197912ee43c851110e512c6041880087eb146c1fa868707e20ff4762821d0a010fd610c82251d8a0fd428044a7867635c224ec35120b5125e2b18688892b0d541ad891a88fb100420383c6839b073417281c688cf0b6c8af877a88cb14e4354403d807a11940ba908e88cb331c230c1791b1d005e00b800d014111763258724874b0c4c1f683a488af1354192444f832e3ffa21fc6010ace46b221bc3ef0d0910d6308860b022910ce0628d1a885b08fc5a6428b831e0a2a208c18f1d9a0a2e0e38e95051606ca188c7570621103e20e84130d0a0fbc34343ffa31e3c620d5c1ab035e08da1fbc24b20ee174c762852302290fbe2588ec509f605221efc05b05750f6e11f83a887b31f343e886ef0dfe04341e8cf850a3e1eca00ac01521cd0f2e00a866c879300545ba4377802a2eba19dc01516e5085e00a821685cb005417242fd802a))))) (q (q (q (ReplayFast.packedGroup 6 0x45c21a890915ce2b543f380af09722bac20e868f0cda428411c854708ad1f9e5098ae70e062b52231c69d049614bc36b85d30b9e118a360c5d30301179e53d903b147917060c091ac8b5f175c00a438f81d61b0422385c1071e179c2d747e584763a0a117c68b0ba608bc83b81f50c0246b207ec0fd1ece002a3f1c54f1ead1f8629a8523004d12762a7849c829f053c2b1826b09ca1a4c5b386830bfa05a23efcaeb22e62a623eecb2f165a2aca3d7c7af13c107be0f785b721ad1ee688b8908886b29f421a81130f711f6e00b8f428fb3140c1f947d79d4a452a3dcca4f1892242221ac11704da10d2233c4dd21b110d621a8467022d1d463a884288f571a64854446794ee2424233835d1212430c4db446788ce242239ac6bd0ed910d639a87ab14ee242421a9199218a269a21ac43513fd1ede81d8a0a886b091c7fc8909086a29fa3d7c9df0bd6270a3c5c1b90f162e3a3d5c90914264664572436b86d6430a39aca7712121cd48cc8a288e6b242414b89fe86071cd412f87ab06060d7449b47ab944e3bdc59447a982f2333a3d2cc7b1f311336266877b0dde3e623cec085010627523cdc6cf0e351cd639a8b2a86cf0dbc1b3479386a602bc371478f8caa3bc23b5c51904431e743b54003800608821e8c00307a11e360018f068017000c00546c180061b023b5c0030ed51db6001876c888f000c22346b580061ad235ec0030d791ae600186b88f17195c37c4131848e04c2371c6e30e39128e2aa867309460d023c0c36f06ca2c4a3abc75706de27723abc9e1134e06fc4ee475197de1dea3a0c14b17d11cd65168297165d063612f864d171e02b40c6904f0bc60702393d1430ef113b60b484ec8453092c11447038a9e02e478c8ed909391b9e1a786dd85f23c6405c855920a106ee19381bb1d211b5612a823b1dc51b1636290428cdf09148c3464f86b6152c8c2463b816a11043bd4639815642ea30cc24717de1eda059c051016611022fbcbbf1fb111063778e7f0881172e12d835b017242f2222c2530c75110e3b886190f89110600182451f0a041c5a180e300663fca1ddd13f0e5d0b7612f864d1cee1f24823872e85130924143c6a321e50a163e4907a8507097c7d986dd230104c63538fd681231a34368400980f23eca003c6ed0ef21efc3d9830d0851000e3ab87410c96000c31c87fb000e1d443ab4007821e2292001c287079e1d5c003800304221d02003c757042a1d02001c75722c202443c7878b0d160eec43080910eae1e2c34680030e062152001c003040a2152001c757084e1dec3b1828905060e8c316864f022e032c3bf8753050e0a14001889d07aa224c1b482d880071d5c213877b0ec60a2414183a30c5a1e14366877f0ea60a1c1d78009000e000c142813101fa3d9c36a90f105ba0f5442c43bb87761d5a048c287075e1d5c1428741084e1c9c39a8215042231c43bd8cab2176458417186ef202a041c0828bd9000e000c61e8b63012205cc06686eb21e10eee78888a2850f1d5c3a08211084e1dec37781050ec61de43b2866f0cb20a1c222828908860a1443283bb077217dc3d786e70f561114141800900060a2422080ef0b960e8a337c7810f1a219443087570cde21523c6c7570c4a1e043a0878d0f1f1a443c5478d8eae193c1428727233631c23c5c28711011e063c087570e82084410a87571e2221523c0c757050e1d043c088808c731d5c1ae86388f03105c14186910ed20eac62d42878eae0a24143864d1fa919ae20b809f0ccd10961aa842487f7181481883fb0cd63d747ad855f0ab6048c7ed80268cd7076c76b4393882e19ac333821b0a6614840f8833b072607d23b4c2490d2219aa1fac55b07e91d8630a8496856f19ec15b475f87e21a123abc64f10d91d4614482871faa08442ee474185120a1c7ea4735878a31c2337c2830512109c33787030ef618a48b6470385120a1c21387030ef20844399472785060a241438c5b1fa91c0e14482870a5208547ea406b882e01aa37ac563224119be144828507723b04213464f822619bc08887eb0c7219bc1f28359112518e61448285050e193c05782150c711b6e84a83390e391ace83887728cdf0f9435991170cdd1ace35981110fc51b262d185cf02911afe0208e748d670d64359467d8d2e0ae4825867c8d67094c327469b854e0a940068fe88c9f02bc327467f8bc60ee233ec55f006919e615382a5001a462a337c1110fe119b613582288caf1bbc5b6464f850a0a1c76d810c86274024189442d8a1e10b231cc6c90ec118d6287902e87770a2414280fb81f60eec3b48701168907f62f7825719010746135821b043a07f433d81d08c0704d426e81888abb382c688816d1b7113b60c7821b03b206d474a803f00411316133814b2201129e2538e29059238fa253c2d5059e3872231c18f029231046a8445984ce4292228d141150510de19091668563084c0cf82b0886b09741ae8559126d10462988eb0881f14bc2d143f784d63aa21f7c4ab0c7213aa002c0050c0501ae002806a8797001421b43c9800a157219dc005094d0bf60028434856f00141f7422f800a0fda114c005081d01c600280708133001404c411b800a046a00ac0050029085e00283ca83eb00141e441f1800a0cea0c0c005042d05a600282fc82cf001415b4149800a08ba091c0050451) (q (ReplayFast.packedGroup 6 0x81c3cd862b1dfe2512194c17919ad089e10384bf0b9624fa103c79b128500a6062802882ab185c0fc412b8d5214e48918389065103a607f86a91d2214e489181510c2e1fc404f4029879e00a2072c00d026620340c484af02fd011679a87ae8053011407280291dea09ec1eb842101d20dc407f86a90ade14e489185ad02a2183c30b802709c2081a07fc41f1dba18540a88133224646d47c840e9808a03940148ef504f610841c485310b36164c3019123030e16b40a8815301fd01161ea80e500520d2c77a83d7048e04ac34c86a30a62166c2c986032246061c2d682ab0a8a10ac3bc87c9100e01e41f986f3045603a40f98155008a16ec2f1879b035319d4504412b805210841c440ff8c1e009a072c3d5044e00a677a827b07ae091c210802907aa3d8c072809d025606a419486030a620aac0a8860f0c2e009c0c985ad1cc206d440483f901fd05460fc815103ed0ca63548e91083214e473a83291cc2100c1fe8813078e183c30b80270c7e081e09a81888353107c76e880f101205460ec815103e504ae77a83d71ec601e440a80291dea0f5c7b1809d07aa01cc09586911d22106429c8e750652100c1fe9005078d04ae1ae842b0efa1b1c3bc8e7707ae3bd4039827b02ca09b40cd84210d52107c0b184bd1e6a1ebc2758d7508d2112c6ca856d051a178c401862f02561c243959065040d058e20f827b048e06240c3813502c608440aa847d074d01ce763880a80533bd413d824708420f547b18079102e00a434c86a300e606a42ca82db0ef21dec3e486ef100a39ec0bec1f903ee05f482241a99dea1a8c7b1807920360d7416d82910ef602865c28a6080e70f5407283c307820f1440081f7224e04cc1158595036900a677a8f63102e07841ea827b02ca0f5c123826d033610841b1842b0ef61df4363881900e612f405086a90352178c307861707de1f8423481351e9236540148f230e121cac40182070c5d06a60fc81f7095e35d411581db0fc206d2050c41f1dba3cd47d18fb880e73d8c03c901b04f6091c8938189030e0a447a280a1026a06c40d4815300e61e3c0138501170a2984348856e90330f541eb8812902f01e41ea8ef507ae108400f88158d321a8c1ae880785b61dec37788071009007e00b80e504f6203422a8813102a12ac25484af08fa0a347e0817f0d5202840d484d9003e077a40ac27b048e449c0c48f45014206a400f914a90273b3c40548119d221aa2406ced50f5d202e3d784ad030d1ebe0c387af02fd20260c3817f090a3ee2403c803219a1ecc52248058f662a4a401c79b1409200620d80a11e8a3eaa3d4ceb10f5206d21d3c3a7078d1c9e225813e8cab45dc6df455d8caa14943ea41718aba1c9c67481711b651ffe80a82908ffb01640c3453b852214ea3fdc18f048e418475847f9880e101229dc96d099a25e20f6c263031e091c75887f503da14ea3fbc1b703661494115868e8feb06e424581b281831e3c292400f831e03047a1800f036606e482f848b0a7613ec8524405880a0e6411b43a7872e0e646148026809b0e9c6858e2509d612b402647f3883e42a23f8c56f0b590d0e0c9851c842319ec2d682fc82bb0be41a7834282070d6c48640a9864a021417c81030422057405447ed84023eca3b0c41f0ec11fae7a187e9813a07ca3f3c383054e341c71a82c91c411ee634e83268f6f40540db47af890a13aa3d4c03f1e8d1e764958927037e23e23c9c8f7123e06fc48d41f383e60254010478186b60d3c49144d78ca6063c26b47578b3636aa2fcc8df11b21c0c46d44ff8892113422581df1e3d129e7108db519da17e46fb40cd9a6634240668d5888b7116c2538f6e88b7115422d8f6e80eb13fc03a474394aa295c2e38a4c86230be4188453784aa1de43a187848a4b14dc292802683e707cc01047278f521572379c5990371129e0ef8c28843f129c10f46bb9a16356c0668d3483e707cc7c746a59d9e409c754468f872e16ea336c36f14d1179e2978e948973433454f4433a0da42741464367886a0e140434303860610d4043818d064e09244848fd70f620994532836508650c0e0c6843506061b5c043852f064e1084124827f044a44ac6a84303921210840c68435064e0d9c5bf418d886a021c3528a77060610d404389090d3e1a8c34884b904c2179c1b789dd165e090470f86ed2286063451445e7a18610a44f087270ead12e625c82630bce27745978ab304823e3470f45e786de430c3d78eff13c112e63ab8e1f09721bb2181c435010e1a94484827b060629dc3518691031e179c214836f14f1179e3bc8f0b14fd10ce21984288607021c21a86a30d221a941818908897339dc3e4871b14561edc51644338ef21f242f38a7e883b07c4111436786ce1e045944087822e0f940434413829644ba043c117086a107404b8909010e01e420982530de602bc60689ce8827271c56480af1831021e21a8117083a021c20986a10a5a199c04b837512120cbc19683011f0603044db8083015e347a043c433121210d408b841d012e1e743368253010e1bcc25c466d95aa1e4c5754433921210d408b841d012e1e740528315015e10ca25cc79313a9021e58a89e1010e0d4c646441d9212445c20e44578a8e1aea20ec90915ce10740638aea883b2b9c20e8117086a24243478327138e0d7c5e3441d8f72) (ReplayFast.packedGroup 6 0xe4400040e5880a081a06ac263031e091c75887d51572452a04ec001072208c202cc5a70b46134c06a80590ae5007e007801f1226097c835855911e9007e77a801f008b091c7fc401f879e003c00f80e501d20f5c0228327084e1de43bd8e770f9239fc04e81d9212e3ef449885c71255007e0748ef504ca007c0e7800f036217e4193813281d3003c07485f701c903a677a801f001e073c34880e902660f542798daa8267238447188dd0257091436240ff82ee3682074c247083e10cc76e84b502be05f42b6800d0e4d027678c88fa80e715342b8401f87aa007a022c7810089007e00f800f084212547d4404581ca01cc0df86e71245007e06283d5003e3bd4210804502c6091c130815301fe027430480e9025502760a8809d0266062431f87f681ff098407f4163808a007c210816303e61914257863f102107ce0b18045003e003c210818903e60e9c10884950712377448642118d523a442b583cf203107ce76384210712003c24a81f3079a1ffa0b1cef5008a3b1c00f800f0d22058c6ba84270ef61c7c48841d9925a425c49940459dea09ec210801f02fe061c09a80450422115426d81d90d5108460c386450f5d07ce48d85cb11ed011620f8187039e01120efc60f225d007e1ea801e82fb01642b6401f803e07cc0a98ef5001e10841c5836304223b3c0ef822702fa0f5c275417d9dea091c00f8261001e11fc0be80e50bc6407c03941df83be0622113c24704c2073c30a84eb08fe05f20f9c01f02fe061c09a83d507de07e2072c8fb0e2223f2039c92f0e06249200fc3d5001e1e04210838700e608447638ef5084207cc07282270aee04d400f81b6844f0aa483c82908423246c48c870311ed07ce763800f1dea073c32281890f26077e772829080e73bd40c3817f026a0fbc7728133001e1e042108387075e077c03987af10120a343c983cf0f3a432c3f384c30742129c71141df8c8a061a0e2d14d0fb61fea007cef5001e036c062800f173506c678d843302e21f047ee414d8a62444a02cc193178100a6130878e80333b1433484172195003e77a8029031e098c0078059082242640078ef5005201642088247031e14c40da80790d4610841eb8019038a164c2c78f4300b6061c02190fb1b560d7421482910ef62e144bc413f831e3d2c0ef803d080e08da02cc4211dea0f5c014800f0032063c123813f005601647a18eb10fea0e9c108828c827f108477a83d70052003c0c78247027e1aa41d38e91036a123c75281b0827f00a42108ef507ae003c00c81c504c6063c123841f0cf600f420381f9080900f61e383d50d490066131818f048e3d341ce84b50aba02842088531013a02540da803d027e113400c804782ae0ca4023823680333dec38b801903be3d2c23e8236807b063c27a814d007a0522050cf4d01421aa47518ea503b33a440d8c3cf0bbd02861ce8f4d04c6091c0508157101e076c0ec87e90515028612382631e9a0e7405084b5036214941cb8717080502860c79089014106c67a6839d096a1574131818f048e3ac40da809d01423dec38b813f0032100c20384fe8143063c27a814d03ea00f60ee81f2801f3bd40148263031e0f5c123842100a60fcc3c78155007a0f0c3f081690d5218548a8800e807b00a41f98ef502aa063c12383d71e9a0e7423b8157007a1a8c2c9858f0b1606d402183d506ba3b7c113853a807b0fcc0148ef51e9a091c029818f04c61e3c145847702aa0f5c210803d0ad21aa47518523036a00fc09f403d86ba10841c380291dea3d341238053031e098c1f9878f051601e42a3847707ae1a44215877b0efe1bbc3d184650a0606c47e68129045600f42bf83d5097e0282232c35d07e63bd4348842b0ef600a40298247031e11dc21083871e9a098c3c7828b00f20e740ab815507aa063c0da804302723b7c2324403883e19ec1e343f39dea091c014826308060f0c1f986a30b1616542cc802b00b21f6c8a687fb0d860f540c7835d0e1a3b7c14884290ef62fbc53043f39dea00a420183c301560fcc0298263031e0f5c12384210d5213643ed838706ba453477981b309db077c22a8ea5005601643bb83d5031e1c3476f829108561de485d8f0b04ae2a9a201cef50052098c0c782471e9a0e7425a84030d46164c2c7858b1d6206d403c8017007e3dec301835d08521dec1ea8edf0552119614880a0880700a477a8f4d07e6014c131818f07ae091c21086a909b23a940ef8ab905150fce77a802900a6063c12386990d22135c1f983c30fb63bcc3fa903703bd0fce77a86910052014c1238699031e098c20284211e9a07b47828207079e106a0aac15902a90f0e0c782470f510f060e281f8874f14c423240538002014c1c8c50321ed0ca60ed815909d908ae4cd89a11d422612103c653072106a612b90bc82b7107c76e402987aa00a201ec99d1f32260a014c0291dea091c210827b040e0d2c1c183890a621a64351859b06521d5c01e815b00f210ac3bc877b1cee1bbc805880482b706e4115842b0ef21f2473b815b0e3607dc2f181a886531e6c19442079dea00a41eb82070d320e9c1ae8227844e36fa1d3d1990653028c4a242278caa0ca46ec84af09e212146ca817319ad081e01483d709e60d746df8dd906520e9c1ae8ef51b7e00a41eb84f31bb20ca43488227040e26743168eb8874f))) (q (q (ReplayFast.packedGroup 6 0xde404c40f18d3a1064296837922121b24333409f8d1a0fd4145809e813302640784063821e29440318a8082f705ec1c985210a6617440fa833a80c7018c4dc417b96d20e4c33585d70ace0cea0a1c1d5071d03c6196832f05460c0401040638792050c1e3823d03a217fc1d7825304da44d413787391cee0f3c086826d226a2a0c538825304de1ce473b810b016a02dc39e86c70e7e1e8c39d86ef039a21a408280ed00c605ec4a9406381e221a403141d184a640cc39c8e77021a094c81987391cee17fc1d780ab079e318c05b80b50216047c819873b0dde078453881cd90d23ecc082808901fb03ac07e417b8982073431785070a1a17b40f5838e828708f40a1826d002605ec1e38217226905ee129826f0e7239dc1e8414384da004c1e382170286047c383821b029642b40c3817f090a0ada0a1c25304da004c1e3823d04de1ce473b810d01561cf4363873f0f461c6439d86ef042e10641e6821d08ee2a0c4a981cd0982140c31885bd0cce07440a1817b034246821e6c25304da004c1e3823d04de1ce473b810d01561cf4363873f0f46085c20c83df07990ade20c82b7089e07c21efc14b1aa60adc0e5421784d61a2c88483df042e086c1f781f5089e009a1f7c68b0b9e3c0a1efc4530ace17021e8d155147d018e065816500c633421e6ca8312a613040e691050c61047e08f8a82879308ec7378a86878f40ac50043bd897e0d5c2c343b19f42289a139c01307320ef450083c1049614bc34683f50da2105c11e8a3f150629c478c81470df239dc53b86ef0e72460413980790762254a1dec3bd14020f0602b8a86877b14bc34683f504d21b4436b8a0107e23d7417c868703e2151c1de43298ab20be419443bd8902169c1a583fe876306dc0dc8135044a0f221ccc3b113710e5e1418a3e80bf0fd411190a907e2017a1c5c4e521b1027e1fa868d0cd6027c29383970245016602c8f18845f08f430f40138026299a0e6c4c120ba0ce42c041b384d61d020d5c72d088d004e52880131fc22a0203ac68b00e905f60a58c6b02fa054a0d2ca830716254a0bec0bd01763f0401040638d72018a009ca5100262a04129842d1509004e5288a8715020694009868b077a01d6135822f07e24284342856502f9004e0d28075077a00e489a818f04d6094c12586511f6609dc03c87391d2a06cc3fa82311cee06ac08680ab039a16dc3af801280eb094c0d2824b0ca20ef40c78039226a3ecc03c8e9504621fd4332852309ae0f0420f82fd0732103477e807501c20f541c043c194ee2a0c2048a3e8073063c135824b000a036405e80391d2a1fd43c787e103ea05641fb43bd8e0628020d2c1a513c60ec61298e8c834b06944dc43a7941a1024518439d811a27221cbc1f11fa1047e1028952823b047408f872e811f145c04741d7871a1cc4821400b83ae002a1c8c25508d6418a1c5c20504e10d8e2b182230c022e4a1a7c46b207509ce128827286530d341ff42a985520ae2181c2051d150b967a69099229a1fea143c247050d011e3468046856b40343dd42b383e21a22158c24b0a6a0f62154c3df09663b3c0e5428d81c60f42145c4490abe0cea13dc2b3056a1cd20d6c3f50da21b5c2e9817d07e209ea02cce790dbd011e1fa8563215210741f88527035a167a008c1310dae173c23186d107f20fc4125852f0ca2011c80085a71c5644ec02c84a9044a004422d427b8b9e1a042af8026829f1a4c2b1814f182a30ea115c2650e8243ca113c64d05f2152c74c834107621c92109d1730bd22a72108c5a50b4214bc35542079432408457d41f384aa00ec11f8c2105ba0ac481741ed9e361d8435841a58a2608ec7468213034900f611e8536806f00dc01e41e384322fba003c1a3000d0766135841f214215941e486850c16159c0c7824b0fc20f6489c41c5800a03640b14007848a001a0dfc7590e4506f682b8672834b1eec04681a4836b1a6478d41b186ba12520bec68b0d8105de133841282c7092c2f3415f801e0c0a0aac68d07f5054e0c7847680a7032c0294151837a160a09fc23b03c504ce1298bfc81d32c041b48b1e81cb08f429440d5869e0d5456340a186b60d3c56c40719f7a16ac3d9902f011601fc28485150e69011e34e840e807f1ba4005401f86fa138a007cef5048e007c131800f04fd00f60c78046801f3bd400f803d001e1a64131818f077a244a01ecef5003e063c1238421007a00fc1eb80a11de6027435483a7227a13d485680710ffa0f541f7409d883e3b7430a83c0807f007c77a803d02aa098c0c782470842035404e878f07ae1aa43f08eb1078606d484c8477007e2e6206ac00f1dea007c01e8263048e107c3488edd0c2a203c3c090ad03b610a40e2828b0ef601e437787b3122100f600f8ef5084200f406a83d704c6063c12386a9074e02843288eb11de642640728ea5080204fa072c263031e091c75887d50fae426206ac03d1dea007c131818f001e091c21083870f020f5c35480d501560f0c8a68ef30fb608c40d984ed09b1035613182471e9a0e747518ea505ca0a2c87b80d4807b3bd40e7801f04c6063c21080e5014200f420382311d5a426402d8402807b3bd4779841f003e098c0c78247080a135c8a3803c81cb3bd434883cf001e1e0477a801f04c6063c1238421083623fc12b90bd01563d340f68f0501ca) (ReplayFast.packedGroup 6 0x1ed433b854b15cd0576157815c851b1efc3e28e770d960a321c7c20513390bf639c873b0dde0472146c10b023b39dc325810d023a0a3217dc4b915f10ad629b842904a60ad20a1cb3f133e08046318ac281ef10841f540898ef61bbc8d08089231203ac03e80f702850a66479871111dd014612982450c96109c8ac91610ef601443778e7f05320414083828d0cba197c076806f08e60e7c001844108ba1e6417d82f90a310b762b186930b45002e213877b0ef2458485d82990e5e014400542b784d6158c349908718820d8a00ac241084e1dec37785dd234201e43dd8421002a1aac6bc8cdd00960b7444c8ae304be0ada16ec241084e1dec73f85dd0c96410c4508afb01760b7200ac4270ef639fc32f85030ef239dc2b182fd07820e3c362825706f22da454b8c2b0b420cb4241801485fb158c56d837916d230ac2d0832d092e120c0f882fd22d5050e35e877f0f46050a1e6cafd0e222bd21e4c64d01750f1e05189ee8783109c3bd864b048a1b1414c82b68653095c8b14301879e10d20cac427071a3eda05dc4270ef239dc12f906b09421c7487a83b50651024e05b863a80ef065405d8301012601da18ecdbd19aa05e46e8431b86360c742ce43bd9cae38fc1db8d8881ff37a407f8cdc8763361c1db8e38874f0a3408543999e320d5436743978b461694269812087272ac41bb8b26856f091485d82b722c10e3e0958ad285bb091421382dd07261dea177c5730952169a11dc09b036d06662fb8131871e08ec01289f7073204c40878198826301140988a091e6e27d20ccc8f514060bbc4fd870f0ef239dc0cc8ea1140d066601289f707322d144fa826103320e3a177c8f514060dbc1cc802513ee08ec1c784290ef604f4503864b05de1c941c6839685df23d4501836f047600944fb84290ef639fc1c7813d140e3ef42de86ef0f6601e4217850307321de473b8b4513ea0bdc17780a314110bbe34a8c370c0a0fc4615864706620bbc0364399871e0f5c4ff423b847627dc4d290c5021e23d21cbc3e313f908ee4d2823b0bb903f611e8253084e456429491610ef602dc05a82010dde03f4083438f871e009408789f68547014415143938dde0a8a1c7ca0511ea43144d2815f071e27dc16d87790ef61dfc73b87c90dde39fc3a98b4513ea09848d38a09008a1ca45018a0706de3ae475087b3208240bc2de89fb00f227f4281870507c20a4c4fc81a5897e06921c7c47b11e90d9612b842722c242ec3bd80f70dde110403787b2867b0cf439942dd825a109c3bc877b05ba1bbc0cf87b286530cf47ea42b79d7e0a36028828d02090ad673b87c9021a0ce484a42a38482468403e80fd820a00cc07e4143897e0ef42c285070a1a15240a1876c851f17a42fa8a4284e70d94336407380e62432137c7b3205e01e43ec41eb9fbe16820efc2130fbd07562f7891683a317a42fa8914839b11cc3b541c3813614c48be851a835b2c542f78aaa834b0abc16c4191847a0a3a0c0d0c51355055e11e861a82ab0de404d85310c22146a0a2c5411b3103c634985630b4903262e48f51090e167a059c2531dd61ce439d8e77021a02cc08540998a060262024c0b90fc5011e085810d003f02d402884408027114470740098026011c00f852f06f2026c125905503223a548d787b90012038405580c9009244d439b8a5080930894267401f821e011c00980490d3a14bc004801f08c6299c500832914b501260238049002607140b1807914a20e5c0044063804e0d148994049828a2942009c047002600740314013821e002433880470092004a031c10f00250026004810f14a10026023800902aa09b402380130d3a06b4543400980c6011c1258009013614e474a80f10a7a2ce455f8a3504023ec2078c23d008e092c04d85391d2a03c455d8a3122323e82078c23d008e092c04d85391d2a0c14129819b019603c44208a0d074e08043a583b102661ce439d8e770dde043405a83cf144a460408280ed00063fc2004c06304a609b4023801302ae2ce458e8abf04e60804004816282af09b400980470d1a1b441f890a9028b09cc533406380c6011c0a28155864e1a2c543414584da004c0aa8a8680c7018c11e8047167200e412986211461018e31280470496018c04d8539028a14f474a83c11469051602383270c4a09b43578039140203c678c80b90dfa39dc39087391502153c0e1406384da004c533806304da09ca031c1c5008f26e40318047028a03c402c8a010c922a1a0a2c10f0349016620c869d0a5a199c2e78c5f043244241fa81811fea009a023c9b9021e29445418063008e06941bc8147150e016489a913680b3018c0238a51034a0de40a383c114022a1c2968241082e016408f814502ae0e540a041a594a20e6453341478a5a1a341fa853d0cd608642af8683095616720a0c41703a101661bc814b18d643640bf809909ba00340a04047821e018c023913514a228fc5418a7100b228040a3909f150d051e34687f3028e29da02cd13500b22942023c06314a229c411d81e104a6011c54383c11402075453b81df023e06940998fb30e7601f439b86ef00a207320efc2670296436426281df09ba05220eaca8304a608ec2f491a7209e1f4c05586cd18c60692023c68d07ea011c50082b514ce0de409384571fee0cea08acc2b065a045434241d18a5a)) (q (ReplayFast.packedGroup 6 0x9941e580f50ca2006c0d8853f02de109c69a84fb09fa0ae43bc83ab1ad6342c7278683046e38e43ad8e09009a00cc0f7833f093e27344e98db7093a1e9a036c0150492006c05e89c100da1a8c051805721e62392036c9c104be42fc14c404980160f84024801b1361012605e800b00920c0400a91af017a006c095806d078e23ba036c7110036002c02483cf13c10126213877b1cfe1bbc3bc87650eb639dc02480bd0016005400d80f9168a01b40398105048a1ecc32f865d00f2140c2de8705054226ec34c812701da26b2082c8f113da1c6c05782af0d320604602822307da19fa036c4270efe1d4c3bd86ef058610842ba8369071226fc122822d0f66140c03c832d052601b207cc4270ef21f240248015003646bc095810501f104ae00580150492173405e91af06aa0b0c2108389009210543b486910756013207cc9eb234e27ba039c4270ef21f24039864b01762702039c9f1234e27ca036c1a51379006e00583e1017a006c8628902803702f4005801506d601b4024801b00e61a644878bb106d60904213877b0dde39fc8d091a30cbe01e448283c10b7a140c1cc82570e0a04c447f82a101db2da420e407386d6243c489825f0781006e32c836b003501b61b580bd122201b41b580bd002a46bc07c406d86d602f40248911017a002c00a841704920dac48687ad06d2241403985cd00d61da434883ab00da0132024c3e30017002c4da800b009202f4095814101da26f20a0c01511ce26fc12281a70e3604c413191c7043a0b6c3bc877b1e1639fc4e0865f0a060ada093c12711cd04ae02480bd001600544738289024f466409840ed825626fa024c00b017a01244de89bb11ce0dbc14b8431026226fc07681058e222702076d11d002901260058049002a20944df89bb048a069c08788e706de10a411687790ef6142c282875b0dde39fc3d981051f7a020403d80eb0b86028c4e081cf0d2a10d45a2827b015e26b47f183468093002c024407d86de4302024c0150d3e09244dd810f11ce0a5c03e400ba18a002c05e89068017431400580bd024e431405e8015049224340398691009201f687981308017002c05e8241121e1b14488407392261c44486401b9222243400d8902801702f4039812700160f5c21a400b817a01cc09384270ef21dec73b86ef1cfe09048629189020e244407580ed079201f45a2864b205e3ef42e1891311fe067c843800b04b604c2093c015235e431407cc74f120901ce05e8073084e1dec73f90c507a101ce00a869f049202f41c2827f04c6109c098877b0dde466403983de817b043c00a409d86c20a547c487550ec60e9204cc219222902265278329146d00561518421022e06640448127013a005407c8f5f06f202ac05e841514ae0f845248355084a42f43bd82571cfe28dc32f8395013103e61bc80ab07c217540a380f9028202f410340f9872a45e420381a9154103de52c8a5500b3433451b4015824e027404480ab00b203dc0938089015645e452c809d072e027409389af002a295a02cc0ab01f2016452c8057026103e61bc80f9022b45e452c40f98ac60fe207bd15b02610276093809d011202ac05090bd041a10a43bd86ef020e292c04689ae813b049c529809d024e26bc2218a56813b3bd40938a5306b610641f78127011202ac85e825b013a0dcc1f08131042e26bc04480ab217a083409384290ef61bbc083807d020a00cc77680e300f21dfc3d18779042a21445268a5501ee0f5452740f781f242bc35e82f70e160cac19782930e26140c0ca8d9520ba469204ec089015642f4106812708521dec377810700f21dfc3d187530ef239dc1f7809d02f60fca04ec089024e0fbc05590bd04ae0fcc51b8217013a03da02cc379028e016408a4127847a02240558e7c822b0de4296868d07ea14f409382192196036408a43f98a5a1a342d143978d260de42b182230bfa0e5a044c4210112045a06fc6ed0dde0fe47c440898546009406f8088840f0f3c206825f084e1de473b87c907f6418c103440d94360e64568440786aa2b420d9ca1d00ae2c0a084c399159502260448025084e1de473b81091e32285a084c3f301130094213877b0dde022408489cb0f762b62084c089004a26bc3d68a4a811300945298025135e0fbc0128089084e1dec73f877114ae109c3bd86ef234201e43bf87a30ea61de473b817a81f302dc07c810882f70f3c1f183e1082a29245278a5506d20abc5a284bf146e0b640bd82930366252482e85850a06151c5b483310e0a0ff42d743ef804a0fba202c71115410ffe1b484ee87f73c6450943f38b9604c20dfc71114b1012612d8279037e012216ec56301e21a4c16e847f0b81022604482a3804a109c3bd86ef135e1eec5254089804a022406fc379084e1dec37780de811300941f984270ef239dc1fb84270ef61bbc4d791a100f20384529835b084e1dec73f877114ae085c52a8851149a10841b98a4907d60ebc1518c63146e022418542a394a6295452484bf10a21dec377894909e635dc7b0808905450fce1f98025084e1de452c83f98f9239dc36d43f387e610ac3bd86ef06f213bc06fc9af01be46821fbcf1902610fce27783ef94b21c445294021a2a2099c88f802086bb0dbc26a410386ba040a1efc9131c3e27020dec35b0a9606f21e8c911121a1dc4473425984b2) (ReplayFast.packedGroup 6 0x9452c80250072028421487790f92002c0288003034603941eb82588073000c1f4800300a2002c0a7818f004a0354214877b00722fbc10c828114b100e601280d5000601440058463029e00140c78ae115fa2b74567864d0502086401c405180060fa4002805f004a002c036805908520d6c084805080bf000c1f4802501aa10a402cc7791cee0fda028c35506b6287a01ec355159500e617c800b017a3a7c04e40078a62026c1bc815502fa444427281eb01c100161f18003821e001c001800b00a200e40018007000a295472f84290ef639fc5358a890c6e2a3a01cc09b06e603840558a8914aa0d6c8ae4007821e002c0cc818f000e18f4055800522b20162003c00500a2002c21086ab00be000c00380390dee29aa003c0050006002c0cc8a6b1522001c5474005821e002c0cc818f0a3e000c0288089000a397c21487791cee290c5a283d514f500e652a8a43007a2a42002c089001606640c7851f000600e413380051cbe02ac140915d15f502260058199000601441be81630992071404880fd08420224108854720d62a42044c4e70201000e0878002804729141948a7c8007008c001805980a20f843a184270ef639fc7de8a568047008c0288253024a0804001809307aa28f2011c00b0332094c09282050c72008a001c00b0332014402c803900060f5404440038016066402c803900a202441358671031e147c12582c304a604941008205109628ec52082df04f20d6c17c82b10ef21dec3bf915d1cee1d6c37787550f4602ac05b80b51cc64604732907d00f2022c071854703ea08c474a80030f1a0d042d481dd09ae140c3a385fb228e16cc837857f0f2e345202cc05901be03a40df8253024a08043888a4681bf002c0cc80050156456408a4059801606640b181c500f2037c02c8a5881bf094c09291810402037c52340e9951a294c1bb8a4081cb101454d409386520f04522409186fa024202fc14d02a90146049805f01ca043c524801b0196094c02881571611039607280930332017c005818f0072147c12684290f0a1b340878a3904ee292202fc09300160664072801b0196043c02f8a4900a22982049c10f01da006c06580f7020a03a404983ff1511024e07e8af311422be454e836904f20c2c04990bc81d303b408280fd01ee002c07c818f0842147c0748381084e42f43bd80ab0dde038403c918114a9041607b800b01f20394076801b019600e4082836909de2952082caf300a22cf207bc00b01f20394076818f0c7a02ac07b80fd06aa42f207ec25704a62a7207bc00b031e18f405586f50ec2055421387791cee1d6c086825315d2057456d40ed821e039407c801b019603b407e810501ee048c093ca5710a20d9451b4123884e1e14366801b019601443a58a4481ef109c3c286cd01ed041607280f901da108407e86b10016006c065817d09e6041425f8de8820b294c21387850d9a08f4028838f21c503f607280f901da109c3c286cd04d6002c0c78421049600e428f838101fa095c3a590bb011202ac0ec87f920fa071c767840281fb109c3bd86ef146e45642f8918081ef294c3a58a4081db109c3bc875b1cee002c0c7863d015645640868257146e1bd43b08155149e0574525405f849614bc346801900bd018e301806281cb043c005819901ca03b421086af01ee2b44586825301fa05f40928201154d03f65858b0d09e6424c4bd40f781da03943888a5c81cb043c07e80ed01ca2bec1ff8b3e81cb03b407e819901ca0da421587850d9a03dc523874b14b103de0768199001603f40728369097e1084357801b019603dc09340e595ee456412980ab01ca08140a140fd821e066407680fd020a002c579823d084a1de429b81a3158103f60cc80ed01fa04161b48423050a1de207bc18f0a3e05f407b40fd8016109c3bc87c9219a068c8d3888b15362acc07e83cf155d03de1c084f31c9903a61b080e881db043c07b80ed0036032c082812315a20144587412394be048c8668aa5041e2a52091c00b03463f62082c0f7001603b40c78163038a147c03c810515a22c3455382530fd904160828acd05062a8a082c25f020a0ddc2f580d508f1041654a80df230103b608780f7020a03b45688b0f161a094c1e040ed8842041435580f70016048c298809b06f201b407682ff1ddd041607b810515a2288405c9158820b03dc005852f0496048c1bc806d020a3f9a091c1b30dce04c207bc10f001603e421387790ef61bbc07b81231522002c0c78f0b034608645f78af9158a08f415a41238036032c091812794b2014454941238016109c3bc87c9219a068c12f91a707820bec4478ab501fa0f3c1c940f782c6071403c918101ed03b61bc853101d904161d586f081f30e6409840ed85de46f2048c24b0a5e0fd434680910cd2168c2d383f10902157c27380271aa216c41128684813b0d842118295013a1dec816839f062502f61b08423052a0c42051c67103bd01ce1d7821280db0de40e1405f8d1a017a035c453051501360988a008037066c00d4049849644ea00ac1e102a1002e00d800b017a00544df84cd11cd005600d80491365002e00583e1017a0054124800b082e01b43488ec50ed21744132804908420e0c02681230abe1a0c25585a4809b012421080bd0706005400580a50492105c03686911d8a01ac20087690bae)))) (q (q (q (ReplayFast.packedGroup 6 0x3a6001898081cb000c4ca40df8006288a06cc003142903560018a308183000c58b40bd80062bc205dc003163902de0018b3a816b000c59c40b3800628d204ec00313d1024e0018111150101d60488075211613d2048c14b0126448404e809104363d3a054c5450d1d02760499121013a05240ed8706813b14ac7aa409382a61f6c06c81528123063c5fa8e9480e31ebc279404780063a3a01dc023000b000c0888009150a000c0028111019621a4129845f07b61ce439d8e77008d007e00f810a800b000c0888009150a0444002801b80062a02002c1110c9600cc00d83e3000629dc3498a71007626e40a7800507d20134533809114b500ee001838d007628fc5a286ff0e0211c45338397009a02e409f403ba10e305422b804c8067000c0888a8100060444543811100e2006c02b8033013a00ea038c11100e2000c0048a8480e304440498003150e000c11f864b10d229dc53882f9071a42bc22e86ed0f7e1f3437c875d1f0a1ecc186906716d6128c07580b700e100ce0018a7714ce0554019409d87160132019c0331371024e1f1801a8077000c53b8f37147d00ce12a864d007639dc3e490f50e3a19d484a83b50679006e00d809c8043000c541401b800600cc01081110126000c0048003150a094c22f8409150228fc222804d003602a2049c1110042000c1298a871cd6418a048cf1905f20abc1a680b91db5008600180930006022c0488003006600840888003137221a40658253081202cc51f804d02fa02a603d80a19d160282010c00301160084048c1111509008600180210067044453b40218006022c0488111150e2a044dc8003047a02a41bc80dd14ce0be40108a7100661e4402640a98006094c05484511f7a1efc3e28e770d9604342f887b28153000c2048a3f0736028403d801b009a00ce001823d04a60e6c1468fbd0b8a16fc050862910d23c6405c86f90dfa1bec3778ebd1d6e3e143d9803307c2296c15783bf077203cc1f680ef06921b942ab85530d690286129823d04ee0bf4099409181220276001809382222a0a048c003011609540888a7710d22a142f4906307221f343e886ef0dfe091412a83a7209d022e00181110011022600189b881030c8c80d401380061514009407d81a234fa03dc003023e2942034c19d077501460018a5a8047000c52840218c96075a00ec6930041006e2b1826b029611648b281c90c26119c119400f858601a2005c1d100a1000e001800f0332002c0458ef5050e091c8e3801b017a0584547401b9dea003c0cc800b050e008c05e8a92801f006c03d800e8037006c007808b0c9602ea00dc023122611ec52c400f803a024c045801d0332002c0c7800f0036008c4898a8d15260dbc07a84290ef239dc5a28a4700fa3a4489e85d1016901f6011891300462a341b784290ef61bbc5378325041a42fa00ec01d00fa0244005801b011209cc214877901021dea03ec01d1202193c486401d8016006c0118913151a01f400e409195160d7452b40818dde1d6c3e4808b00160224139808106ba313c534408194a6089c525401d8046244c5498a59189e0224537401b803a006c03dc0bd0015006e00e807b084e1dec37787b3048a04b47c28e7f1f7a02041cf90d3060e13e42e186c508e61de43e4801b01161ed40818091013a21c45298519230a1554110409d820602042e1865906ba21443a181bd014217cc0d582088123007403d866f120102064838a4d06ba29ca00ec07b0332002c0c7809100f602040e9800b0046108452b801d064d020621381d30ef61d543778779120229340548a4a80f7008c210891310fa29d4546836f013a2a4c5a0843113822a440af8427071a10bc05e8eb90ef21dec3bf850b0a0a296435685bd0b861d94377875323023e14040807b01d60e8413d83b90bc6191c25e83e905b2298a04ec023151a29d448981990016022c0078427071a1dec377876301823a4429c85bd07460a4c06a8a59027a027454881fd148d03560c89181042a01e47ea82f71d65030601184270ef61d543778779122602a453740bd8c32066205ad0ad209a4482050c02308421ab48818e08803b0074357409d8492008c005818f027a3a4429c90cb1aa20f6476181770bbd024e0cc800b031e024621391450ef1022e005800302bd02260118421037501de8d781168047000c0118ef480bf1ac478d402380060e1400582470b720664005805f020601dc214877b22be002c007805f020610a43bd86ef0332091c1328023217e3f5c115820d00d60c942b38e6900e629b203bc2470ea2244203ad1210296046a039d151223e1fac036c18f048e3ac411880c080d7063c172405f808a002a02cc4af03f10046894801080a30754498403d870e0e24292829e807342a41fe83f1044618342b1806b024214742cf833109060cea010c26b0446158c21f8c410bfa04848948020804b086c8cf4021a10e03c416e819709ca0d8a003c07315f617bc550400586f214c480081548007043c00183e9001601440c780390a3e000c0038077000a009400d80cb007a10a43bd86ef1cfe01645298a570e3e2fbc7de9015043606bc2de826f16d2049c30280210b7604dc0b34059879a016452c403d86b600f202cc18f08520a040f1877a8073009401c80a108521dec73f800b00a2000c02c807514ae292c31a8a5280b3) (ReplayFast.packedGroup 6 0x3bea056cddd015a070a059c001022d02b66ee857b0afa37aa03ecdbf00fa3342039cd2d00e632dc68e406d80da007a02bc16f00ae027204ac2af003d0236810811a80eb002c484407381a2033c658406d8366338466f82cd1be901ae3508c5e80d3007c10f8ee501fd014e0cd82aa80a30bd4061801e808f0a5400f4043800202240418047023e010c5a080da808f1a8c00d80458d22031c08d4043823e03dc010820302aa181c130902f037e1a6408d864b0482097c70f87c700d21bb200fc043003e2922021c11300a1007e0288111045e007c88b88f6807b145c3dd808d2071007e01e89030086443c00f404380a2010c18a801a8087007c021803d0fca247a00fd1170086014400f8111123d007e1358051003e08a408888ea803f08f400f873b0751007e00f803d1239007e0288315007a08f43f7801b04a62f34129801f16d5010e02182550975010e481803d8222014201bced1024500ae2d0801a8053000403d4015821e00ea000c10f000200540e4807502ca048c02282470052063c059913d0056041c0228001002a00a40878123039202cc0c7807502ca44f405a402b829e41a40a84029821e048c0228001002a072401086a70036011c0878123008a000400a81c900421a9c00d8ef7023500560008075021e048c0228691048e047c0aa80151cce013200ac1550d2a00840568014800301d40878045006e1a5434c86910002048c00d811f0056048c0b28021009a3a8405684c10e3604946a386f9017e1bbc73f871f20be1ecc7de80431fd601e4014402b80360594793804d1d421c6c09286f91cfe1c7c8178fbd0086040428180298e0a0642000c075021e048c02280370d32006c348869504c20594123818f0056014c2b3867b000201cc6a88387018237846ed81610a1e0572000c567031e091c2818001005207d4292848b090e00f4060812880a70984035402b848e04e47e6847f005500de08d813d031e043c1308123048e3b9c0ac8135006e014c014816907863d342a38f2c806f05640c78261048e068c0368095006d04d60878135024502d6834811e80eb01d407b80b5027b013402b811a826b031c00d40db8d4e006a05ac0b51d26046a05ac045021e048c0e480b3026a036c09e80c7016904d600d80110d4e41a405a40db821e048c12380db029e041e73380b681b7043c063812281670084353869f003602cc05d906902bd02ce750811e80eb036c05980f7008a1a4403a810f0246091c5f786f920ca055206dc0450d22047a059c0b3008a1a44132810f0246091c07b811f009a02b412d8f19048a192c37c86ef1cfe1c7c083865f026a01e428181b90316064c0f881c08167011434c801b0d22043c091824702aa047c0268245211a0d7c2a7901100f244b43d0404583a201941238ff9019601141238fd70392036c8e381d3016501160228575048e3f5c00887b102362e3c0e786f90cae0eca0e9c6710aea091c7eb8011021e048c0e48021238e1ec4026822503a61e2a06dc0db01a9074e2ba82471fae004429881cf03a3043c09141cf8f4a04920e4c15503922e2c08d41c9815e048a0cfc2491fad065610e821b04c6097c73b87c90e3a02ac0fb8d73207d03160628113032103165478743047e06440888e83121d02c60ca812c8153183c0ed83cf015101260cf8130803308fc12181028023047c0e4801b0022006403b824b01621a8c024822504fd02c676881c880ef02240aa812504823cea00cc01b0392047c8d78ed080230724065801b023e01dc0e4801b023e032c08b86a304920a241c2827f044a02c4321852f03721b5c00b80110032406476a857320463002008c3850d460f5c00840b18196029404280cb018a346c058804c810b032c04241c9823e05f6004812282af002408b4085810a055c082414582fa0512015cfa70055071e59f8b2d158107160df8088838737942bc8de6837f047c288801a837b370c6cc81751bc906ee07680f3176203a20abc083011a055a0d9cdf71bfa0b2467141b18362036412e80bc8363095412880b280271aac00941ab84d20aca061c1ab05220b0406141af878a0b8c86f41ab852206ac16982c519f906ae67782cd1c2906a63ba8fbf0069000e001856f1ca501be03787348147028c0038aea834f459c3db41158212002408a41a591d20dfc4e540c186be0d4c06041a3848e31520cfc12d1762040a0cec0090d61066e24184890b4d06663e586eb105d065e22281668127026c29883790659006e00d8a5304a608f40498bd11219006e089801a8007000c5174009800600220cac00307390646001845080bb000c02e4065800601920c0c003205105f60018b3282f7000c1274177800644d20b7c0031351059e0018a3282c7000c465416180062cda0afc003163505760018b1882af000c4904155800628fa0a9c003155105460018abc829f000c55f414d80062ab20a4c00315bd051e0018a248287000c590414180062c8a09fc003164904de00189da8267000c588413180062bba096c00315ad04ae0018aec824f000c43441258006299a091c003121504860018a70823f000c542411b80062a1a08ac00311d9043600189c48213000c4f341058006275a081c003139103f600189d881f3000c4f240f78006254a07ac003128103ce001893881e3000c4b140ed8006265a075c0031315)) (q (ReplayFast.packedGroup 6 0x4341eb823f18423cdc87581370a2e04ca01bc03700e201dc0b6812302d2196434c83e9032215140ac8ddf0ac6168c281865b01a6336a038c15507d605b434981690cb2055421a8123006e099400085b9011208742ed8493010601c4071816500c217840608f1d09a100de01b816d821e05b2072c0e50b8e03aa0b6c155007505a62ba8011023e01fc01341558aea055400881b5004d055632c815507ae107c3d5854502c7064408781599a96048a0aac02707ae04860bb8023004204841298e8a8137026c0178fb88297334c66a810119b1050e0a18de4824b1684056801a805f052c24184e1005e058c767810782aa3722027c1251c4900be0ac8485090611fc26e84e109be11a40b281631d9e10e4091838100120c140b6816903220e6c027829b005d013e6d38cc9020e368a017ce1719e2013c017416d82b210e4091847f090a138426e8381047600240e2416988fe1204720879f020e344a017c02f200e400a0aec15d1a2d058e26e844909be13843d7415d9c5e041c722415989ba13847fe415599ae041c6e7414b89ba006c2708158822b04546748e09026a036c7018f971c1505267128d0b003e393208ec149023a053c09e8ce4829337dc671801f1c09047666f80db1bf104566748dfb029e3822085cd85029e35fa07ac1071b05031e06380ff026a33e2063cd03029e3872025c04b1c6a341c0838e208097012c70c813519e9012e0a7804a805b00b43ee40a99c0e339c09a8e008137163c279406389e601746f4405f8292011c0964027828a008c0138ed102460024049806300be094c11e82750e761bbc39c8e771e32042c06a816701ea0c0c08e406384a608f413a87391cee3c6406f8e8d02dd017e76881230012008c0a2800502b6017c054855b00c5024e0118ed1024600240494027822e008c00480270127031c00240278012008c0a28115004e017c002402781360de41a185310126146c61584910356157c01380a90009045601180cb02960454311816e8297008c222804c828b008c1eb8005022d017e1eb805e828704046e941279b9a375c0838cdc824b342c0838e3881e33ef48178e1f039903be041833281c301dc1c140d782be349a064c117024601dc00080a5010a349c1a9812480ef0fa4070837b00020df40918371019201fc03b40c981c20dec000837d02460dc404280a5019234a41f0819081930dc41bd837d0246021405280e1069602bc68d80d70dc6405c37086ef01de1a642b180c9044503be0cd80ba81c71a9c69540e186fa0dec08b40a78d32029a040c2e90b22072a03fc6a3033d01c607b804d2222387c0a586ed094a0552037ccf701fe3402033ce231c6e041c684404b99fe03fc68340318296436403884ab09521162016c1c7034617a4561402b9ec60384091400f801e365c016802b05ce0bb46638d931b22126c027846f0062012c1f283e90f7a1b4c0fd87490f2a05a40c583050aea019c0d3800900020512033c46f093607ec3ca84c7031500ae7b6802a8097331c00784611b2d00ae016800f07aa0fa41f08cc71b2a365c6c7818902f20394315862d1b42367c6ce86330e8a3f4c015402d801e365c0168d9501b6331a016c439001e365c0168d930272331a016cbd3009636440168319063e16348098715001e060c0b58d8d1b2e35bc6c7876703ca36740788f83035e07e2025c00f1b2e007c663402d805a331a01fc143008e0572016cd6f001e365c09c801f01b6012c6c98d911b2a12346af8d9d005a038c236803f0cf2020421b82a7054a0f4c1eb83c51a42366400684491b3e3ebc10584990c4e16ac6cd8d3d02c613dc037403f801e365c1ee83e3079e1c540b5818301ca189c0dc400f801e331a014c0950869003e0078d9502fe364c17981071b22403c01f8321036e36640148d210112020c091800906f206fa01fc17f1b26003c6ca82f3020e36446af8d6f01c600a4016900f1a42013c77d839b024e0494077807f007d00a60d9800f9b4210ec007801b06be003c00d817f1b2604d401484e909c205941788d910062013c033833502461b4c6cd8009034e1d241a8816908ea36640008eaa8053003c0148d2101a63db40918da1001219140b640299eda003c0bf8d93026a3684322817f1b260f541f08d6f1b1e01ec087827d031a00a41db8d9f09563dac7e58d9d062e06420b6c10f0d61003e0bf8d93001e0cd46cd4029814a00a46c7400f82fe364c09a84e705e2364419b8d3d0062013c72e85891b1a366423a830902d21d3436c800f02da363a0e0c00d055506e63ba8d9e836710e46ca417f838234f40bf8d9503660bac663814f1b223e540dc83391b35070625682eb057906e62c78da082ff06cc0bf859b1b4105fe17584f31d9e05fa0d9c6451b41069e00486b11b4106966868e49026a38ea0d1c5ef038d05d665881751965066e3dd809c8327412c0fc418f813a2ec405d4147a042051a033c2c300cd062e16184ca82d30b0c795401f85aa007a030c061003d057e1ac801e82b30d5c00f415186da007a0a7c2d3003d04f6168801e82730b3c00f4135859a007a094c2cb003d041e164801e82030b1c00f40ff858a007a06dc2d7003d034625f801e80731a6401c40c18d260302067c1a50205031e1eb81ec816b0bc405a40c3a036069a002c26d000903061358362817f019409140b587ba) (ReplayFast.packedGroup 6 0x57c17085a51a8a15841878186807f02bc00d8ed10026000406583e902be35148a68f5319ae038c030808301e500c600d8ed117421a64026871b0dfe1f44046402b803601fc768400180023b42013c0ff1981006e78080650036008c0138045023d009e7808023000202245a0801a803303841c3400587aa000e002800300560f5c1e7803f021e00fc00c8388800b000c21e802a8007009c08883d70056009c0028003001313cc017804e800700ac01380050036002408783d700060174068803102c204ac31180d4800700ac013800507ae3c6c00190d900c5009e1e7802b004e0f5c1e98389022e01fc0c88df280570f4c1e783d70056010408b80090196009c1d781e1008e06440b28d6d1b16066468b404780f60452020c02b004e0f5c08983cf04c2043c05f807f03223f0c66d8ddf1d9e04d46ea402b87a60f3c1eb802b007f045c004819d02da1aaa015c03f07a60f3c0248055008e3b3c02882ab008200aa02ac3d3000200fc1e7805480930f4c000803f079e012402ac055030a07e438983c500a101567678051202a0622024c3d3007e0f3c01383d7008e3b3c02890150912049472e80490d2206d402e81910349012675186a3021e048c0c8807d00863672023c3d3079e07e41e28051202a05ac07b403f879e0f4c01383d70136056c02384f3007e1a8c024819100961dd43b7404787ae026c0ad83cf07a6009c017804f218e011c01f404f807a01642754049a2ea010401f802b821e4534015404782261a8c0b1403f82ae1aaa01ec4f3005e3a9a013c3d307ae009c00483cf0a89009e1e7802707ae151480c90cb0cc6198408b86a30796006c1c4863f0ad202b2013c3d307ae0f3c01380090a8900ce063804e804f02fc08b807f0a89006608980138696004c002812301c246bc01380010031009e00080b7021202bc04186e2802700140098315004e048c1a581170002015400ac3150aea004431e80ab0029009e0028013062a03842b180930d323f5c10e80990071004e21c8005016600141a580130246006605780159d0e0222009c005024602bc03b8071069615d4008809f0212059c12d80ee800b0014087837f00120de40098019002a04b431180de803304240cb8130802b2ec41bf810f002600141bc834b002a0434013803e802b004c0658575021e033c002837f02de094400c80330f0e080402f4005821e00cc1bf800906f2004c1a58575000a005400880570092011c01e8bb106ee017e1f180f880af041409680d3017500f601e809c808f004401e810c8067043c019403f813a041436e816e80670dfc01b800906f2004c019801503620244040803f0816015a01fc019017a040c06c808e80670dfc1bc801300ee0d2c2ba80110066011c0814033869601dc009837906fe15d40088033007e0432019c37f006e05ec1a5807706f2004c01985750022017c00c81ff00d209c439d8e7f0ee607cc05d406986fe0de40098575002200dc04e80fd069e030407c404781ba04b201fc14d0242054a019c03306fe004c0048037012200641bc8077069600fc0348141008e197c74d813e812302dc084864902cd020605d80df0c92041201fc03f00d302ec06f81050daa04b201fc1b1007e145c04e816f05f2156405c87ce807f00648394033807e00ca02fc0f301d6030c074403f87ae01dc01f8ecf0102061a01fc37f00120014355837900ee00fc77d8182807f0dfc03b8009000a1aac0c1837900ee3b940c4403386fe01dc1f5807706fe15d400a8011000a004c1bc80cb006604dc0c740338696033c096805f0162079a00ac01306fe00241bc803f071606ec1bf807706f2004c00a803f07ae0aa4044806901220394019859901da372c0bc814a81db3b9480d81bd001e05cc0d0817481cb01dc2cd80e4812301dc01f83d705520a4c048859b024d024603b803f07ae0aa40488dd7020237a2048c077007e0f5c154837f06f2002400980150b32050c0a08133012a0c72034c37f00ee0de40098015007e0f5c154808900d236ec6e28dbd0b3604046e04069886e3b9480d90a6807f0054087800500260dfc004837900ee1aac03485970b223bec262809101da017c8a7803e81db01dc1bc80e59df63732034c01500260dfc004837900ee0d2c03490d901da039407980eb01d21e2417c851720e101a6087837f001200141bc807700d1048602380c281bb017c061c51705f21aca048c0e901da03ac2da80f280d31aac019401586fe0f3c00a400581ba0dfc1bc8013075a00dc0048049079e0012009c37f02d2004a019c0691d9e05c2009c37f000202442ba801307c60dfc0008091001201ec3558dc480270024019807b002502461bc807706fe15d409785930b2200040aa80c3030e00cc04840c3879e0dfc000803a8123002425a8ecf018602445de8573089617640ae4091801215d40488121002104be097837f02b20f8c01b4159825e05641bf857500670f5c0198022825f0564097837f001201dc0bf86ab024e0de430180771dca1e0c11a818881b302f42ac80d8830715140aec19102b905fe1bf816982b2055601b83cf007504be1bf80771d9e05540c382e9039604bc026415986fe00020aac0771d9e30220a0c0470282145c07e40eb81d6011c074414784aa39b4833413f828e04fa09bc575002203045d880d383e6054a060c5750022))) (q (q (ReplayFast.packedGroup 5 0x1c5415f8f73096e167400a81f90a0607a43e38ac4801700bc018800523060042003c019006e02948ca864100861afc80c90cb057601440138f7100da0d142d8804d004a07a45214001805e00c4014802b00060074002801b0002002c825803b000d002e01f80508003000402c40078052013c0178715010e18940fc8015000e17a40d684b1001500fe77d8048803700140158029005e006c01f91ab2096039a01fc029000a00bc00e8061010d008e014802f00aa46ac82580148037006c31280310a8900867238e51026a346200dc029006200bc010801b0c4a46bc02180230436086411c90cb05723b0c04581f7006618948658ec305721afc73a914d007e02a40398074807f39d48a686bf010e18948658ec3007e018c051815f0199018e3128201148e0a3c0a3403f9202080447f4021805600a4010802f007e0d9c030c0951bad017e0a7813d1a21009e0138d7d01ea330a013c027026a053c6bd40138026392c68781351c7901160028048803f0114085801f01b635f202cd1ab0065009e0138cbe8093017c0248059026a344202fce4d1c7204e4685405d877a004c1d880598252012202bc10700ae03fc0a78cd480af334c09a8dc680ab00bc018803980720aec22481c0809f00c434d40138026340406d8e36809b019c037814f026a386a024ce3f01b6340a023c4a9001d001e30e8007002901166618cbf027a3312000c0b50001010e035800080833f1c000403f8352000201ac035000100ee33e8000807343b40004037812e0002018c3dd000100be1e9800080570444000402987ca0002011c6a10001008634b8000803b044c000401b86ea000200cc3e70001005600a80191a1204f46874019803e053c72540159c4e33dc06d8e22802704a409c8d0880231f0c019400588760002001c43900030004091810f000600840028001004605f408f8253000605dc050400580020014091400f89e600bc2754005800a00ea001c14503a2000600a801100560074018800100363b442ba80cb002602bc001801917b603247eb813b060a003c08c80430042046c69f8e73209e450c8a685550aa2179437687bf1ea603c46928083021100660088ed1002a00c408d81950dda000470f80888007004401580310196057c00182a90052373a00ac0110062000400d8ed101961a641d6914d1ea63f5c10e8039010a006406480d68023007400080cb002206045bc86f90dde072470f80f88023006c76880130aea004432c801d0062098c00080cb006e1a642b180a70d6e42442d18b8921b60ff42a1827f043a026400a829d02bd007600d8ed10d4e00c40658013015e00fc1f484e5003a) (ReplayFast.packedGroup 3 0x64018802f0012001c0058075005a054401991752306453435d400b807a011c01a4007895a003a000c029000600ac0038005005e24240008060800f00040188007019600147b18057229a014a000c0010062001c017800b00b600ac00e80871ec61c54156801912520e3407d81931229002e01782ba800f00bc01580050016005c8ca8531000e01540208fbf23560c6a003c02b00160034017803100020014003801900360314008401b80321512008c04b22ea006a005c02f006200040158005000e006403c800b00223e6c35f859d1ee6031400dc1a5003604e40948d06803733fc06d8e3480230064028801f023a)) (q (ReplayFast.packedGroup 2 0x400c8031005e002400580070041002e00180150072004a004c02f005200c40058039000200bc0188029000a00ac00180090016052438a81f9003200e400f811d001e0034315805f1c51003e0f480390239003648a81511581002e004801d005e00ac0438003000a00a402e4009800600ac00280290002) (ReplayFast.packedGroup 0 0x180050bc6008c014800300020064002803d0089001600180050052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25994 : (runProg 6 (evenMask 217) (s25994,get4 s25994 0) p25994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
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
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h26 h39 h46 h64 h76 h79 h80 h88 h90 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s25994 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4254,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1420,(R (R Z5516 u26 26) u90 90),Z1420,Z1420⟩,⟨(R u109 Z2321 109),(R (R Z6454 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3030,(R Z7703 u92 92),Z3030,Z3030⟩⟩,⟨⟨(R u14 Z258 14),(R (R Z4467 u26 26) u90 90),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1659,(R (R Z5643 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u113 Z2550 113),Z6622,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3258⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4827 u26 26) u90 90),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u109 Z1906 109),Z5758,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,(R Z6854 u68 68),Z2731,Z2731⟩,Z3467⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5385,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z2077 u103 103),Z6080,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7361 u64 64) u75 75),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4314,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1488 93),Z5550,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2435,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2435,Z2435⟩,⟨Z3050,Z7745,Z3050,Z3050⟩⟩,⟨⟨(R Z295 u78 78),Z4541,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1755,Z5662,Z1755,Z1755⟩,⟨(R u49 Z2588 49),Z6702,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3304⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4871,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1962,Z5844,Z1962,Z1962⟩,⟨Z2768,(R (R Z6947 u24 24) u88 88),Z2768,Z2768⟩,Z3540⟩,⟨⟨Z1114,Z5415,Z1114,Z1114⟩,⟨Z2156,(R Z6194 u74 74),Z2156,Z2156⟩,⟨(R Z2889 u88 88),(R (R (R Z7511 u24 24) u64 64) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4401,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5594 u26 26) u90 90),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2493 49),Z6534,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u108 Z3090 108),Z7788,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4616,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R Z1817 u103 103),Z5702,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2646,(R (R Z6770 u68 68) u75 75),Z2646,Z2646⟩,Z3327⟩,⟨⟨(R Z934 u90 90),Z5335,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R u39 Z1998 39) u47 47),Z5879,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2784,(R (R Z7108 u24 24) u88 88),Z2784,Z2784⟩,Z3618⟩,⟨⟨(R Z1169 u24 24),(R (R Z5442 u26 26) u90 90),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u108 Z2217 108),(R Z6270 u75 75),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2949,(R (R (R Z7637 u24 24) u88 88) u92 92),Z2949,Z2949⟩,Z3874⟩⟩,⟨⟨⟨Z160,(R (R Z4443 u26 26) u90 90),Z160,Z160⟩,⟨(R u93 Z1580 93),(R (R Z5615 u26 26) u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),Z6572,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3195⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4796,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1845,Z5736,Z1845,Z1845⟩,⟨Z2670,(R (R Z6830 u68 68) u92 92),Z2670,Z2670⟩,Z3393⟩,⟨⟨Z986,Z5357,Z986,Z986⟩,⟨Z2041,(R (R Z6026 u64 64) u68 68),Z2041,Z2041⟩,⟨Z2820,(R Z7248 u74 74),Z2820,Z2820⟩,Z3697⟩,⟨⟨Z1360,Z5498,Z1360,Z1360⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6412,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R Z2998 u90 90),(R (R Z7665 u24 24) u88 88),(R Z2998 u90 90),(R Z2998 u90 90)⟩,(R (R Z3998 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4262 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1436 u12 12) u26 26),(R (R Z5520 u26 26) u90 90),(R (R Z1436 u12 12) u26 26),(R (R Z1436 u12 12) u26 26)⟩,⟨(R u109 Z2325 109),(R (R Z6462 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3035,(R (R Z7711 u64 64) u92 92),Z3035,Z3035⟩⟩,⟨⟨(R u14 Z264 14),Z4492,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5647 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z6660,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3263⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R Z4832 u26 26) u90 90),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨Z1936,Z5784,Z1936,Z1936⟩,⟨Z2742,(R Z6861 u68 68),Z2742,Z2742⟩,Z3493⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z5389,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨(R Z2081 u103 103),Z6094,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2867,(R (R Z7387 u64 64) u75 75),Z2867,Z2867⟩,Z3769⟩⟩,⟨⟨⟨Z35,Z4324,Z35,Z35⟩,⟨(R u93 Z1492 93),Z5573,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R Z6502 u92 92),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3056,(R Z7758 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R Z299 u78 78),Z4552,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1761,Z5675,Z1761,Z1761⟩,⟨(R u113 Z2602 113),(R Z6710 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3311⟩,⟨⟨Z883,Z4886,Z883,Z883⟩,⟨Z1971,Z5853,Z1971,Z1971⟩,⟨Z2772,(R (R Z6979 u24 24) u88 88),Z2772,Z2772⟩,Z3582⟩,⟨⟨Z1127,Z5426,Z1127,Z1127⟩,⟨(R u108 Z2174 108),(R Z6220 u74 74),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2893,(R Z7538 u64 64),Z2893,Z2893⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4420,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1530 93),(R (R Z5598 u26 26) u90 90),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),Z6546,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3105,Z7805,Z3105,Z3105⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4668,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1822,Z5711,Z1822,Z1822⟩,⟨Z2650,(R Z6801 u68 68),Z2650,Z2650⟩,Z3335⟩,⟨⟨Z960,(R (R Z5341 u26 26) u90 90),Z960,Z960⟩,⟨(R (R u39 Z2003 39) u47 47),(R (R Z5968 u68 68) u75 75),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u39 Z2793 39),(R (R Z7114 u24 24) u88 88),(R u39 Z2793 39),(R u39 Z2793 39)⟩,Z3633⟩,⟨⟨(R Z1196 u88 88),Z5459,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u108 Z2269 108),(R Z6280 u75 75),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2963,(R (R Z7644 u24 24) u88 88),Z2963,Z2963⟩,Z3880⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4449 u26 26) u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1592 93),(R (R Z5621 u26 26) u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,Z6592,Z2522,Z2522⟩,Z3206⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4802,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1850,Z5740,Z1850,Z1850⟩,⟨Z2674,(R (R (R Z6838 u64 64) u68 68) u92 92),Z2674,Z2674⟩,Z3417⟩,⟨⟨Z992,Z5369,Z992,Z992⟩,⟨Z2047,(R Z6038 u75 75),Z2047,Z2047⟩,⟨(R Z2834 u103 103),(R (R Z7264 u64 64) u74 74),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3724⟩,⟨⟨Z1370,Z5502,Z1370,Z1370⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6426,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3005,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3005,Z3005⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4274,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1472 29),Z5531,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2357 109),(R (R Z6474 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3042,(R (R Z7732 u64 64) u92 92),Z3042,Z3042⟩⟩,⟨⟨Z276,Z4512,Z276,Z276⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5651 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6672 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3294⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4836 u26 26) u90 90),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1945 u46 46),Z5802,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2749,(R (R Z6873 u64 64) u68 68),Z2749,Z2749⟩,Z3500⟩,⟨⟨(R u93 Z1076 93),Z5403,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2107,Z6118,Z2107,Z2107⟩,⟨Z2872,(R (R Z7502 u24 24) u88 88),Z2872,Z2872⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4336,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1496 93),Z5578,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u108 Z2472 108),(R Z6518 u92 92),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z7768 u64 64),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u39 Z310 39),Z4576,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u39 Z1772 39),Z5691,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2612 113),(R (R Z6720 u68 68) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3316⟩,⟨⟨(R Z908 u26 26),Z4902,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1975,Z5863,Z1975,Z1975⟩,⟨Z2776,(R Z7000 u64 64),Z2776,Z2776⟩,Z3591⟩,⟨⟨Z1140,(R (R Z5433 u26 26) u90 90),Z1140,Z1140⟩,⟨Z2203,(R Z6242 u75 75),Z2203,Z2203⟩,⟨(R u113 Z2921 113),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4425 u26 26) u90 90),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1555 29),(R (R Z5603 u26 26) u90 90),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),Z6556,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7817 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z360,Z4712,Z360,Z360⟩,⟨Z1830,Z5716,Z1830,Z1830⟩,⟨Z2654,(R (R (R (R Z6818 u24 24) u68 68) u88 88) u92 92),Z2654,Z2654⟩,Z3351⟩,⟨⟨Z970,(R (R Z5346 u26 26) u90 90),Z970,Z970⟩,⟨(R u39 Z2033 39),(R (R Z5988 u68 68) u92 92),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u39 Z2801 39),(R Z7120 u92 92),(R u39 Z2801 39),(R u39 Z2801 39)⟩,Z3649⟩,⟨⟨Z1200,Z5468,Z1200,Z1200⟩,⟨(R u108 Z2273 108),Z6350,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2978,(R (R Z7654 u24 24) u88 88),Z2978,Z2978⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4453 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5633 u26 26) u90 90),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R Z6599 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3211⟩,⟨⟨(R u15 Z524 15),Z4811,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u108 Z1858 108),Z5746,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2678,(R Z6843 u68 68),Z2678,Z2678⟩,Z3455⟩,⟨⟨Z999,Z5376,Z999,Z999⟩,⟨Z2068,(R (R Z6056 u24 24) u88 88),Z2068,Z2068⟩,⟨(R Z2838 u103 103),(R (R (R Z7320 u24 24) u75 75) u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3738⟩,⟨⟨Z1404,Z5506,Z1404,Z1404⟩,⟨(R u109 Z2313 109),Z6436,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3012,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3012,Z3012⟩,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4288,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1484 93),Z5539,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),(R (R Z6482 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3046,Z7738,Z3046,Z3046⟩⟩,⟨⟨Z286,Z4525,Z286,Z286⟩,⟨Z1736,Z5657,Z1736,Z1736⟩,⟨(R u49 Z2577 49),Z6692,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3299⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4859,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1951,Z5808,Z1951,Z1951⟩,⟨Z2757,(R (R Z6883 u64 64) u68 68),Z2757,Z2757⟩,Z3512⟩,⟨⟨Z1091,Z5411,Z1091,Z1091⟩,⟨(R u109 Z2122 109),(R Z6166 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2880,(R (R Z7507 u24 24) u88 88),Z2880,Z2880⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4368,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1500,(R (R Z5588 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z6528 u92 92),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3083,(R Z7775 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4596,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R Z1812 u103 103),Z5698,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2616 113),(R (R Z6754 u68 68) u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3320⟩,⟨⟨(R Z930 u90 90),Z5322,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u39 Z1987 39),Z5867,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2780,(R (R (R Z7041 u24 24) u74 74) u88 88),Z2780,Z2780⟩,Z3614⟩,⟨⟨(R Z1145 u88 88),(R (R Z5438 u26 26) u90 90),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R Z6252 u75 75) u92 92),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u113 Z2939 113),(R Z7622 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4431 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1566 29),(R (R Z5607 u26 26) u90 90),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),(R Z6566 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3158,(R Z7847 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z381 80),Z4785,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1839 u44 44),Z5721,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2662,(R (R (R Z6823 u24 24) u68 68) u88 88),Z2662,Z2662⟩,Z3359⟩,⟨⟨Z980,(R (R Z5350 u26 26) u90 90),Z980,Z980⟩,⟨(R u39 Z2037 39),(R Z6008 u68 68),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u39 Z2807 39),Z7150,(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3677⟩,⟨⟨(R u93 Z1292 93),Z5489,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2279 108),(R Z6399 u64 64),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2993,(R (R Z7661 u24 24) u88 88),Z2993,Z2993⟩,Z3988⟩⟩,⟨⟨⟨Z247,(R (R Z4462 u26 26) u90 90),Z247,Z247⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5639 u26 26) u90 90),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2530 49),Z6612,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u15 Z530 15),Z4819,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5750,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2687 49),(R (R Z6847 u64 64) u68 68),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3462⟩,⟨⟨Z1009,Z5380,Z1009,Z1009⟩,⟨Z2072,Z6066,Z2072,Z2072⟩,⟨Z2843,(R (R (R (R Z7342 u24 24) u64 64) u75 75) u88 88),Z2843,Z2843⟩,Z3758⟩,⟨⟨(R (R Z1410 u75 75) u92 92),(R (R Z5511 u26 26) u90 90),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2317 109),(R Z6446 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3023,(R Z7691 u92 92),Z3023,Z3023⟩,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4256,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1422,(R (R Z5517 u26 26) u90 90),Z1422,Z1422⟩,⟨(R u109 Z2322 109),(R (R Z6456 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3031,(R (R Z7704 u64 64) u92 92),Z3031,Z3031⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4468 u26 26) u90 90),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5644 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6626 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3259⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R Z4828 u26 26) u90 90),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1920 u103 103),Z5760,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2734,(R (R Z6855 u64 64) u68 68),Z2734,Z2734⟩,Z3488⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z5386,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R Z2078 u103 103),Z6084,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7362 u75 75),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4316,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1489 93),Z5554,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),(R (R (R Z6492 u24 24) u64 64) u88 88),(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3051,Z7746,Z3051,Z3051⟩⟩,⟨⟨Z296,Z4543,Z296,Z296⟩,⟨Z1756,Z5669,Z1756,Z1756⟩,⟨(R u49 Z2589 49),Z6704,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3305⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4872,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1963,Z5845,Z1963,Z1963⟩,⟨Z2769,(R (R Z6959 u24 24) u88 88),Z2769,Z2769⟩,Z3542⟩,⟨⟨(R Z1118 u24 24),Z5417,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6196 u74 74),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R Z2890 u88 88),Z7526,(R Z2890 u88 88),(R Z2890 u88 88)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4408,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1509 29),(R (R Z5595 u26 26) u90 90),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2497 49),Z6536,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u108 Z3092 108),Z7792,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R Z349 u103 103),Z4618,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1818,Z5704,Z1818,Z1818⟩,⟨Z2647,(R (R Z6771 u68 68) u75 75),Z2647,Z2647⟩,Z3328⟩,⟨⟨Z936,Z5337,Z936,Z936⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R Z5907 u24 24) u88 88),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2785,(R (R Z7109 u24 24) u88 88),Z2785,Z2785⟩,Z3619⟩,⟨⟨(R Z1172 u24 24),Z5448,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u108 Z2220 108),(R Z6272 u75 75),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2952,(R (R (R Z7638 u24 24) u88 88) u92 92),Z2952,Z2952⟩,Z3875⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4444 u26 26) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1581 93),(R (R Z5616 u26 26) u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z6578,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3196⟩,⟨⟨(R u1 Z408 1),Z4797,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u108 Z1846 108),Z5737,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2671,(R (R Z6831 u68 68) u92 92),Z2671,Z2671⟩,Z3395⟩,⟨⟨Z988,Z5358,Z988,Z988⟩,⟨Z2044,(R (R Z6027 u64 64) u68 68),Z2044,Z2044⟩,⟨Z2822,(R Z7249 u74 74),Z2822,Z2822⟩,Z3708⟩,⟨⟨Z1362,Z5499,Z1362,Z1362⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6414,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2999,(R (R (R Z7666 u24 24) u64 64) u88 88),Z2999,Z2999⟩,(R (R Z3999 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4263 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1437 u12 12) u26 26),Z5526,(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨(R u109 Z2326 109),(R (R Z6464 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3037,(R (R Z7722 u64 64) u92 92),Z3037,Z3037⟩⟩,⟨⟨(R u14 Z265 14),Z4497,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5648 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),Z6664,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3291⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R Z4833 u26 26) u90 90),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨Z1937,Z5785,Z1937,Z1937⟩,⟨Z2745,(R (R Z6862 u64 64) u68 68),Z2745,Z2745⟩,Z3495⟩,⟨⟨Z1042,Z5398,Z1042,Z1042⟩,⟨Z2082,(R Z6098 u64 64),Z2082,Z2082⟩,⟨Z2868,(R (R Z7396 u64 64) u75 75),Z2868,Z2868⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4326,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1493 93),Z5574,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R Z6510 u92 92),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩,⟨Z3061,Z7760,Z3061,Z3061⟩⟩,⟨⟨Z300,Z4556,Z300,Z300⟩,⟨Z1762,Z5679,Z1762,Z1762⟩,⟨(R u113 Z2603 113),(R Z6711 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3313⟩,⟨⟨(R Z905 u26 26),Z4888,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1972,Z5856,Z1972,Z1972⟩,⟨Z2773,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2773,Z2773⟩,Z3585⟩,⟨⟨Z1128,Z5429,Z1128,Z1128⟩,⟨(R u108 Z2176 108),(R (R Z6230 u64 64) u74 74),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u49 Z2895 49),(R (R (R Z7567 u24 24) u88 88) u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4421 u26 26) u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1535 93),(R (R Z5599 u26 26) u90 90),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),Z6548,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7806,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z353,Z4697,Z353,Z353⟩,⟨Z1824,Z5713,Z1824,Z1824⟩,⟨Z2651,(R (R Z6805 u64 64) u68 68),Z2651,Z2651⟩,Z3337⟩,⟨⟨Z967,(R (R Z5342 u26 26) u90 90),Z967,Z967⟩,⟨Z2030,(R Z5980 u68 68),Z2030,Z2030⟩,⟨(R u39 Z2795 39),(R (R Z7115 u24 24) u88 88),(R u39 Z2795 39),(R u39 Z2795 39)⟩,Z3639⟩,⟨⟨(R Z1197 u88 88),Z5460,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u108 Z2270 108),(R Z6284 u75 75),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z2968 u26 26),(R (R Z7646 u24 24) u88 88),(R Z2968 u26 26),(R Z2968 u26 26)⟩,Z3881⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4450 u26 26) u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1594 93),(R (R Z5622 u26 26) u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z6594,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3207⟩,⟨⟨(R u14 Z466 14),Z4803,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u108 Z1852 108),Z5742,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2675,(R Z6839 u68 68),Z2675,Z2675⟩,Z3427⟩,⟨⟨Z993,Z5371,Z993,Z993⟩,⟨Z2048,Z6046,Z2048,Z2048⟩,⟨Z2835,(R (R Z7271 u64 64) u74 74),Z2835,Z2835⟩,Z3733⟩,⟨⟨Z1376,Z5503,Z1376,Z1376⟩,⟨(R u108 Z2289 108),Z6428,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3006,(R (R Z7678 u24 24) u88 88),Z3006,Z3006⟩,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4277,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1474 29),Z5536,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),(R (R Z6476 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3043,Z7733,Z3043,Z3043⟩⟩,⟨⟨Z277,Z4515,Z277,Z277⟩,⟨Z1712,(R (R Z5652 u26 26) u90 90),Z1712,Z1712⟩,⟨Z2574,Z6680,Z2574,Z2574⟩,Z3295⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4837 u26 26) u90 90),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1946 u46 46),Z5803,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2750,(R Z6875 u68 68),Z2750,Z2750⟩,Z3503⟩,⟨⟨(R u93 Z1077 93),Z5408,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2115 109),(R (R Z6122 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2874,(R (R Z7503 u24 24) u88 88),Z2874,Z2874⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4356,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1497 93),Z5579,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u108 Z2473 108),(R Z6520 u92 92),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3079,Z7770,Z3079,Z3079⟩⟩,⟨⟨(R u15 Z314 15),Z4580,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u39 Z1782 39),Z5694,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2613 113),(R Z6725 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3317⟩,⟨⟨Z921,Z4903,Z921,Z921⟩,⟨Z1976,Z5864,Z1976,Z1976⟩,⟨Z2777,Z7014,Z2777,Z2777⟩,Z3595⟩,⟨⟨(R Z1142 u88 88),(R (R Z5434 u26 26) u90 90),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2204,(R Z6244 u75 75),Z2204,Z2204⟩,⟨(R u113 Z2928 113),(R (R Z7587 u64 64) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4426 u26 26) u90 90),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z5604 u26 26) u90 90),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2511 113),Z6560,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7839 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z366,Z4716,Z366,Z366⟩,⟨Z1831,Z5718,Z1831,Z1831⟩,⟨Z2659,(R (R (R Z6819 u24 24) u68 68) u88 88),Z2659,Z2659⟩,Z3352⟩,⟨⟨Z971,(R (R Z5347 u26 26) u90 90),Z971,Z971⟩,⟨(R u39 Z2034 39),(R Z5992 u68 68),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u39 Z2803 39),(R (R Z7127 u64 64) u92 92),(R u39 Z2803 39),(R u39 Z2803 39)⟩,Z3656⟩,⟨⟨Z1254,Z5469,Z1254,Z1254⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z6354 u24 24) u88 88),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2983,(R (R Z7655 u24 24) u88 88),Z2983,Z2983⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4454 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5634 u26 26) u90 90),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R Z6600 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u15 Z525 15),Z4812,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u108 Z1861 108),Z5747,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2679,(R Z6844 u68 68),Z2679,Z2679⟩,Z3456⟩,⟨⟨Z1003,Z5377,Z1003,Z1003⟩,⟨Z2069,(R Z6058 u92 92),Z2069,Z2069⟩,⟨(R Z2839 u103 103),(R Z7324 u75 75),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3739⟩,⟨⟨(R (R Z1407 u75 75) u92 92),Z5508,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2314 109),Z6440,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3016,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3016,Z3016⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4300,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1485 93),Z5541,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2381 u78 78),(R (R Z6484 u24 24) u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3047,Z7739,Z3047,Z3047⟩⟩,⟨⟨Z289,Z4532,Z289,Z289⟩,⟨Z1737,Z5659,Z1737,Z1737⟩,⟨(R u49 Z2578 49),Z6694,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3300⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4864,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1954,Z5809,Z1954,Z1954⟩,⟨Z2762,(R (R Z6889 u24 24) u88 88),Z2762,Z2762⟩,Z3531⟩,⟨⟨Z1095,Z5412,Z1095,Z1095⟩,⟨Z2136,(R (R (R Z6186 u24 24) u74 74) u88 88),Z2136,Z2136⟩,⟨Z2883,(R (R Z7508 u24 24) u88 88),Z2883,Z2883⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4376,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1502 29),(R (R Z5589 u26 26) u90 90),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R Z6530 u64 64) u92 92),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨(R u108 Z3084 108),Z7784,(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z329,Z4604,Z329,Z329⟩,⟨(R Z1813 u103 103),Z5699,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z6755 u68 68) u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3323⟩,⟨⟨(R Z931 u90 90),Z5326,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u39 Z1990 39),Z5868,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2781,(R (R (R Z7056 u24 24) u75 75) u88 88),Z2781,Z2781⟩,Z3615⟩,⟨⟨(R Z1147 u88 88),(R (R Z5439 u26 26) u90 90),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z6256 u75 75),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z2942,(R (R (R Z7633 u24 24) u88 88) u92 92),Z2942,Z2942⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4432 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5612 u26 26) u90 90),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2515 113),(R Z6567 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3180 u64 64),(R Z7852 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z383,Z4790,Z383,Z383⟩,⟨(R Z1840 u44 44),Z5722,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2663,(R (R (R Z6826 u24 24) u68 68) u88 88),Z2663,Z2663⟩,Z3372⟩,⟨⟨Z983,(R (R Z5351 u26 26) u90 90),Z983,Z983⟩,⟨(R u39 Z2038 39),(R Z6016 u68 68),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2815,(R Z7151 u64 64),Z2815,Z2815⟩,Z3680⟩,⟨⟨(R u93 Z1293 93),Z5494,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2280 108),(R (R Z6402 u24 24) u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z2994 u90 90),(R (R Z7662 u24 24) u88 88),(R Z2994 u90 90),(R Z2994 u90 90)⟩,Z3992⟩⟩,⟨⟨⟨(R u14 Z249 14),(R (R Z4464 u26 26) u90 90),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u80 Z1642 80),(R (R Z5640 u26 26) u90 90),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2531 49),Z6614,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3242⟩,⟨⟨(R u15 Z531 15),Z4822,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5751,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2708 113),(R Z6848 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3463⟩,⟨⟨(R Z1011 u24 24),Z5381,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2073,Z6070,Z2073,Z2073⟩,⟨Z2846,(R Z7353 u75 75),Z2846,Z2846⟩,Z3759⟩,⟨⟨(R (R Z1411 u75 75) u92 92),(R (R Z5512 u26 26) u90 90),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2318 109),(R Z6448 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3025,(R (R Z7696 u64 64) u92 92),Z3025,Z3025⟩,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4258,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1431,(R (R Z5518 u26 26) u90 90),Z1431,Z1431⟩,⟨(R u109 Z2323 109),(R (R Z6458 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3032,(R Z7706 u92 92),Z3032,Z3032⟩⟩,⟨⟨(R u14 Z262 14),Z4472,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5645 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6628 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3260⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R Z4829 u26 26) u90 90),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1924,Z5779,Z1924,Z1924⟩,⟨Z2736,(R Z6857 u68 68),Z2736,Z2736⟩,Z3489⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z5387,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R Z2079 u103 103),Z6090,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7371 u75 75),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4317 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1490 93),Z5567,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R Z6496 u92 92),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47)⟩,⟨Z3052,(R Z7747 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R Z297 u78 78),Z4547,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1759,Z5670,Z1759,Z1759⟩,⟨(R u49 Z2590 49),(R Z6706 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3306⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4875,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1966,Z5846,Z1966,Z1966⟩,⟨Z2770,(R (R (R Z6971 u24 24) u88 88) u92 92),Z2770,Z2770⟩,Z3559⟩,⟨⟨(R Z1119 u24 24),(R (R Z5418 u26 26) u90 90),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z6212 u74 74),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R Z2891 u88 88),Z7533,(R Z2891 u88 88),(R Z2891 u88 88)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4412,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5596 u26 26) u90 90),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2502 49),Z6538,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u108 Z3095 108),(R Z7795 u64 64),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4620,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1819,Z5705,Z1819,Z1819⟩,⟨Z2648,(R (R Z6773 u68 68) u75 75),Z2648,Z2648⟩,Z3331⟩,⟨⟨Z941,Z5339,Z941,Z941⟩,⟨(R (R u39 Z2001 39) u47 47),Z5947,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2786,(R (R Z7110 u24 24) u88 88),Z2786,Z2786⟩,Z3620⟩,⟨⟨Z1193,Z5449,Z1193,Z1193⟩,⟨(R u108 Z2223 108),(R Z6276 u75 75),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2957,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z2957,Z2957⟩,Z3878⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4447 u26 26) u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1583 93),(R (R Z5619 u26 26) u90 90),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2520 113),Z6580,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3198⟩,⟨⟨(R u1 Z414 1),Z4799,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1847,Z5738,Z1847,Z1847⟩,⟨Z2672,(R (R Z6833 u68 68) u92 92),Z2672,Z2672⟩,Z3412⟩,⟨⟨Z989,Z5362,Z989,Z989⟩,⟨Z2045,(R (R Z6028 u64 64) u68 68),Z2045,Z2045⟩,⟨Z2828,(R (R Z7256 u64 64) u74 74),Z2828,Z2828⟩,Z3716⟩,⟨⟨Z1368,Z5500,Z1368,Z1368⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6416,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3000,(R (R Z7673 u24 24) u88 88),Z3000,Z3000⟩,(R (R Z4000 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4264 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1468 29),Z5527,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),(R (R Z6470 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3038,(R Z7724 u92 92),Z3038,Z3038⟩⟩,⟨⟨(R u14 Z267 14),Z4504,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5649 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),Z6666,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3292⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R Z4834 u26 26) u90 90),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨Z1940,Z5787,Z1940,Z1940⟩,⟨Z2747,(R Z6871 u68 68),Z2747,Z2747⟩,Z3496⟩,⟨⟨(R u29 Z1044 29),Z5399,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2084 45),(R Z6100 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2869,(R (R Z7489 u24 24) u88 88),Z2869,Z2869⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4328,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1494 93),Z5576,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z6512 u92 92),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3067,(R Z7762 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u15 Z308 15),Z4568,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1765,Z5688,Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R Z6712 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3314⟩,⟨⟨Z906,Z4899,Z906,Z906⟩,⟨Z1973,Z5857,Z1973,Z1973⟩,⟨Z2774,(R Z6984 u92 92),Z2774,Z2774⟩,Z3587⟩,⟨⟨Z1138,(R (R Z5431 u26 26) u90 90),Z1138,Z1138⟩,⟨(R Z2187 u74 74),(R (R Z6232 u64 64) u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u49 Z2901 49),(R (R Z7570 u24 24) u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4422 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1553,(R (R Z5601 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u113 Z2508 113),Z6552,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7807 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z354,Z4700,Z354,Z354⟩,⟨Z1825,Z5714,Z1825,Z1825⟩,⟨Z2652,(R (R (R Z6806 u24 24) u68 68) u88 88),Z2652,Z2652⟩,Z3339⟩,⟨⟨Z968,(R (R Z5343 u26 26) u90 90),Z968,Z968⟩,⟨(R u39 Z2031 39),(R (R (R Z5982 u24 24) u68 68) u88 88),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2796,(R (R Z7116 u24 24) u88 88),Z2796,Z2796⟩,Z3641⟩,⟨⟨(R Z1198 u88 88),Z5464,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u108 Z2271 108),(R Z6286 u75 75),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z2970 u26 26),(R (R (R Z7651 u24 24) u64 64) u88 88),(R Z2970 u26 26),(R Z2970 u26 26)⟩,Z3882⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4451 u26 26) u90 90),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1606,(R (R Z5623 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u49 Z2524 49),Z6596,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3208⟩,⟨⟨(R u14 Z477 14),Z4808,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u108 Z1855 108),Z5744,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2676,(R Z6840 u68 68),Z2676,Z2676⟩,Z3451⟩,⟨⟨Z997,Z5373,Z997,Z997⟩,⟨Z2049,Z6050,Z2049,Z2049⟩,⟨(R Z2836 u103 103),(R (R Z7291 u64 64) u74 74),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3735⟩,⟨⟨Z1380,Z5504,Z1380,Z1380⟩,⟨(R u45 Z2306 45),Z6432,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3008,(R (R Z7680 u24 24) u88 88),Z3008,Z3008⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4278,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1476 29),Z5537,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2360 109),(R (R Z6478 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3044,Z7735,Z3044,Z3044⟩⟩,⟨⟨Z283,Z4516,Z283,Z283⟩,⟨Z1723,Z5653,Z1723,Z1723⟩,⟨Z2575,(R Z6688 u64 64),Z2575,Z2575⟩,Z3297⟩,⟨⟨(R u80 Z823 80),Z4846,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R Z1948 u46 46),Z5806,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2751,(R Z6881 u68 68),Z2751,Z2751⟩,Z3505⟩,⟨⟨(R u93 Z1082 93),Z5409,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2116 109),(R (R Z6124 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2877,(R (R Z7504 u24 24) u88 88),Z2877,Z2877⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4360,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1498 93),Z5580,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z6524 u92 92),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3080,Z7773,Z3080,Z3080⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4584,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u39 Z1783 39),Z5696,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2614 113),(R (R (R Z6736 u24 24) u68 68) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3318⟩,⟨⟨Z922,(R (R Z5314 u26 26) u90 90),Z922,Z922⟩,⟨(R u39 Z1983 39),Z5865,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2778,(R Z7015 u64 64),Z2778,Z2778⟩,Z3596⟩,⟨⟨(R Z1143 u88 88),(R (R Z5436 u26 26) u90 90),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2205,(R (R (R Z6246 u24 24) u75 75) u88 88),Z2205,Z2205⟩,⟨(R u113 Z2933 113),Z7589,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4427 u26 26) u90 90),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1557 29),(R (R Z5605 u26 26) u90 90),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2512 113),Z6562,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7841 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4724,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1834,Z5719,Z1834,Z1834⟩,⟨Z2660,(R (R (R Z6820 u24 24) u68 68) u88 88),Z2660,Z2660⟩,Z3355⟩,⟨⟨Z972,(R (R Z5348 u26 26) u90 90),Z972,Z972⟩,⟨(R u39 Z2035 39),(R Z5996 u68 68),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u39 Z2804 39),Z7133,(R u39 Z2804 39),(R u39 Z2804 39)⟩,Z3672⟩,⟨⟨(R u29 Z1267 29),Z5475,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z6356 u24 24) u88 88),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2984,(R (R Z7657 u24 24) u88 88),Z2984,Z2984⟩,(R (R Z3922 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4456 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5637 u26 26) u90 90),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2528 49),Z6606,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z528,(R (R Z4813 u26 26) u90 90),Z528,Z528⟩,⟨(R Z1867 u68 68),Z5748,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2680,(R Z6845 u68 68),Z2680,Z2680⟩,Z3458⟩,⟨⟨Z1004,Z5378,Z1004,Z1004⟩,⟨Z2070,Z6062,Z2070,Z2070⟩,⟨Z2840,(R (R (R Z7334 u24 24) u75 75) u88 88),Z2840,Z2840⟩,Z3741⟩,⟨⟨(R Z1408 u92 92),(R (R Z5509 u26 26) u90 90),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2315 109),Z6442,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3018,(R Z7688 u92 92),Z3018,Z3018⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4308,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1486 93),Z5542,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2411 109),(R (R Z6486 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3048,(R Z7740 u64 64),Z3048,Z3048⟩⟩,⟨⟨Z292,Z4539,Z292,Z292⟩,⟨Z1749,Z5660,Z1749,Z1749⟩,⟨(R u49 Z2579 49),Z6696,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3301⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4866,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1960,Z5810,Z1960,Z1960⟩,⟨Z2763,(R Z6890 u92 92),Z2763,Z2763⟩,Z3533⟩,⟨⟨Z1102,Z5413,Z1102,Z1102⟩,⟨Z2145,(R (R (R Z6188 u24 24) u74 74) u88 88),Z2145,Z2145⟩,⟨Z2887,(R (R Z7509 u24 24) u88 88),Z2887,Z2887⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4380,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5592 u26 26) u90 90),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u80 Z2481 80),(R (R Z6531 u64 64) u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u108 Z3086 108),Z7785,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z332,Z4608,Z332,Z332⟩,⟨(R Z1814 u103 103),Z5700,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2628,(R (R Z6756 u68 68) u74 74),Z2628,Z2628⟩,Z3325⟩,⟨⟨Z932,(R (R Z5327 u26 26) u90 90),Z932,Z932⟩,⟨(R u39 Z1993 39),Z5869,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2782,(R (R Z7083 u24 24) u88 88),Z2782,Z2782⟩,Z3616⟩,⟨⟨Z1148,(R (R Z5440 u26 26) u90 90),Z1148,Z1148⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6258 u75 75),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z2946,(R (R (R Z7634 u24 24) u88 88) u92 92),Z2946,Z2946⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4436 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1568 29),(R (R Z5613 u26 26) u90 90),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),(R Z6568 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u80 Z388 80),Z4792,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1842 u44 44),Z5723,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2667,(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),Z2667,Z2667⟩,Z3375⟩,⟨⟨Z984,Z5353,Z984,Z984⟩,⟨(R u39 Z2039 39),(R Z6020 u68 68),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2817,(R Z7162 u64 64),Z2817,Z2817⟩,Z3682⟩,⟨⟨(R u93 Z1299 93),Z5495,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R Z6404 u24 24) u88 88),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R Z2995 u90 90),(R (R Z7663 u24 24) u88 88),(R Z2995 u90 90),(R Z2995 u90 90)⟩,Z3994⟩⟩,⟨⟨⟨(R u14 Z255 14),(R (R Z4465 u26 26) u90 90),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u80 Z1648 80),(R (R Z5641 u26 26) u90 90),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2532 49),Z6618,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3245⟩,⟨⟨(R Z536 u12 12),Z4825,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5752,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2714 113),(R Z6850 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3464⟩,⟨⟨Z1019,Z5383,Z1019,Z1019⟩,⟨Z2075,Z6072,Z2075,Z2075⟩,⟨Z2852,(R Z7354 u75 75),Z2852,Z2852⟩,Z3760⟩,⟨⟨(R Z1412 u75 75),(R (R Z5514 u26 26) u90 90),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2319 109),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3026,(R Z7697 u92 92),Z3026,Z3026⟩,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4261 u26 26) u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1434 u12 12) u26 26),(R (R Z5519 u26 26) u90 90),(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨(R u109 Z2324 109),(R (R Z6460 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3034,(R Z7710 u92 92),Z3034,Z3034⟩⟩,⟨⟨Z263,Z4476,Z263,Z263⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5646 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),Z6656,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3261⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R Z4831 u26 26) u90 90),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1934,Z5780,Z1934,Z1934⟩,⟨Z2738,(R Z6860 u68 68),Z2738,Z2738⟩,Z3491⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z5388,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨(R Z2080 u103 103),Z6092,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7376 u64 64) u75 75),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4318 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1491 93),Z5572,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),(R Z6500 u92 92),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3054,Z7757,Z3054,Z3054⟩⟩,⟨⟨(R Z298 u78 78),Z4548,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1760,Z5671,Z1760,Z1760⟩,⟨(R u49 Z2591 49),(R Z6708 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3308⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4885,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1969,Z5852,Z1969,Z1969⟩,⟨Z2771,(R (R Z6974 u24 24) u88 88),Z2771,Z2771⟩,Z3581⟩,⟨⟨(R Z1121 u24 24),Z5425,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 Z2165 108),(R Z6216 u74 74),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2892 u88 88),Z7534,(R Z2892 u88 88),(R Z2892 u88 88)⟩,Z3835⟩⟩,⟨⟨⟨Z88,Z4416,Z88,Z88⟩,⟨(R u93 Z1528 93),(R (R Z5597 u26 26) u90 90),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),Z6540,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3100 u92 92),(R Z7796 u64 64),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4656,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1821,Z5708,Z1821,Z1821⟩,⟨Z2649,(R (R (R Z6794 u24 24) u68 68) u88 88),Z2649,Z2649⟩,Z3333⟩,⟨⟨Z959,(R (R Z5340 u26 26) u90 90),Z959,Z959⟩,⟨(R (R u39 Z2002 39) u47 47),(R (R Z5964 u68 68) u74 74),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z2787,(R (R Z7112 u24 24) u88 88),Z2787,Z2787⟩,Z3632⟩,⟨⟨(R Z1195 u88 88),Z5458,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2241 u75 75),(R Z6278 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2958,(R (R Z7643 u24 24) u88 88),Z2958,Z2958⟩,Z3879⟩⟩,⟨⟨⟨Z164,(R (R Z4448 u26 26) u90 90),Z164,Z164⟩,⟨(R u93 Z1590 93),(R (R Z5620 u26 26) u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),Z6584,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3205⟩,⟨⟨(R u1 Z415 1),(R (R Z4800 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u108 Z1849 108),Z5739,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2673,(R (R Z6837 u68 68) u92 92),Z2673,Z2673⟩,Z3413⟩,⟨⟨Z991,Z5364,Z991,Z991⟩,⟨Z2046,Z6030,Z2046,Z2046⟩,⟨Z2831,(R Z7257 u74 74),Z2831,Z2831⟩,Z3719⟩,⟨⟨Z1369,Z5501,Z1369,Z1369⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6420,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3003,(R (R Z7674 u24 24) u88 88),Z3003,Z3003⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4265,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1470 29),Z5529,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2356 109),(R (R Z6472 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3041,(R (R Z7731 u64 64) u92 92),Z3041,Z3041⟩⟩,⟨⟨Z270,Z4505,Z270,Z270⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5650 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),Z6668,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3293⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4835 u26 26) u90 90),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1943,Z5788,Z1943,Z1943⟩,⟨Z2748,(R Z6872 u68 68),Z2748,Z2748⟩,Z3498⟩,⟨⟨(R u93 Z1070 93),Z5401,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2089 45),Z6114,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2871,(R (R (R Z7501 u24 24) u88 88) u92 92),Z2871,Z2871⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4334,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1495 93),Z5577,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2470 80),(R Z6516 u92 92),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z7767 u64 64),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4573,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨(R u39 Z1770 39),Z5689,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2605 113),(R (R (R Z6719 u24 24) u68 68) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3315⟩,⟨⟨(R Z907 u26 26),Z4900,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1974,Z5859,Z1974,Z1974⟩,⟨Z2775,(R (R Z6991 u64 64) u92 92),Z2775,Z2775⟩,Z3589⟩,⟨⟨Z1139,(R (R Z5432 u26 26) u90 90),Z1139,Z1139⟩,⟨Z2189,(R Z6238 u75 75),Z2189,Z2189⟩,⟨Z2916,(R (R Z7572 u24 24) u88 88),Z2916,Z2916⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4424 u26 26) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1554 29),(R (R Z5602 u26 26) u90 90),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),Z6554,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7814 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z357,Z4709,Z357,Z357⟩,⟨Z1828,Z5715,Z1828,Z1828⟩,⟨Z2653,(R (R Z6817 u64 64) u68 68),Z2653,Z2653⟩,Z3341⟩,⟨⟨Z969,(R (R Z5345 u26 26) u90 90),Z969,Z969⟩,⟨(R u39 Z2032 39),(R (R (R Z5984 u24 24) u68 68) u88 88),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u39 Z2797 39),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u39 Z2797 39),(R u39 Z2797 39)⟩,Z3642⟩,⟨⟨(R Z1199 u88 88),Z5467,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6288 u75 75),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2973,(R (R Z7652 u24 24) u88 88),Z2973,Z2973⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4452 u26 26) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5624 u26 26) u90 90),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2525 49),(R Z6598 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3209⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4809,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1856,Z5745,Z1856,Z1856⟩,⟨Z2677,(R Z6842 u68 68),Z2677,Z2677⟩,Z3452⟩,⟨⟨Z998,Z5375,Z998,Z998⟩,⟨Z2050,(R (R Z6054 u24 24) u88 88),Z2050,Z2050⟩,⟨(R Z2837 u103 103),(R (R (R Z7308 u24 24) u75 75) u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3737⟩,⟨⟨Z1401,Z5505,Z1401,Z1401⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47),Z6434,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47)⟩,⟨Z3009,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3009,Z3009⟩,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4280,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5538,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2361 109),(R (R Z6480 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3045,Z7736,Z3045,Z3045⟩⟩,⟨⟨Z285,Z4520,Z285,Z285⟩,⟨Z1735,Z5656,Z1735,Z1735⟩,⟨(R u49 Z2576 49),Z6690,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3298⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),Z4848,(R u80 (R (R Z827 u78 78) u79 79) 80),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨(R Z1950 u46 46),Z5807,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2754,(R (R Z6882 u64 64) u68 68),Z2754,Z2754⟩,Z3506⟩,⟨⟨(R u93 Z1083 93),Z5410,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2121 109),Z6148,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2878,(R (R Z7506 u24 24) u88 88),Z2878,Z2878⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4364,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1499 93),(R (R Z5587 u26 26) u90 90),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u108 Z2478 108),(R Z6526 u92 92),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨(R u108 Z3081 108),Z7774,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4588,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1789,Z5697,Z1789,Z1789⟩,⟨(R u113 Z2615 113),(R (R Z6737 u68 68) u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3319⟩,⟨⟨Z928,Z5317,Z928,Z928⟩,⟨(R u39 Z1984 39),Z5866,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2779,(R Z7030 u64 64),Z2779,Z2779⟩,Z3613⟩,⟨⟨(R Z1144 u88 88),(R (R Z5437 u26 26) u90 90),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2209,(R (R (R Z6248 u24 24) u75 75) u88 88),Z2209,Z2209⟩,⟨(R u113 Z2934 113),(R Z7611 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4428 u26 26) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5606 u26 26) u90 90),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2513 113),Z6564,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7842 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4732,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1837,Z5720,Z1837,Z1837⟩,⟨Z2661,(R (R (R Z6821 u24 24) u68 68) u88 88),Z2661,Z2661⟩,Z3357⟩,⟨⟨Z979,(R (R Z5349 u26 26) u90 90),Z979,Z979⟩,⟨(R u39 Z2036 39),(R Z6000 u68 68),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u39 Z2806 39),Z7148,(R u39 Z2806 39),(R u39 Z2806 39)⟩,Z3675⟩,⟨⟨(R Z1278 u26 26),Z5476,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6384,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2989,(R (R (R Z7659 u24 24) u64 64) u88 88),Z2989,Z2989⟩,Z3986⟩⟩,⟨⟨⟨Z244,(R (R Z4458 u26 26) u90 90),Z244,Z244⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5638 u26 26) u90 90),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2529 49),Z6608,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u15 Z529 15),Z4816,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1871,Z5749,Z1871,Z1871⟩,⟨(R u49 Z2682 49),(R Z6846 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3460⟩,⟨⟨Z1005,Z5379,Z1005,Z1005⟩,⟨Z2071,Z6064,Z2071,Z2071⟩,⟨Z2841,(R (R (R Z7337 u24 24) u75 75) u88 88),Z2841,Z2841⟩,Z3756⟩,⟨⟨(R (R Z1409 u75 75) u92 92),(R (R Z5510 u26 26) u90 90),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2316 109),Z6444,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3021,(R Z7689 u92 92),Z3021,Z3021⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4312,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1487 93),Z5547,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),(R (R Z6488 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3049,Z7742,Z3049,Z3049⟩⟩,⟨⟨(R Z294 u78 78),Z4540,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1750,Z5661,Z1750,Z1750⟩,⟨(R u49 Z2587 49),(R Z6698 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3303⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4867,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1961,Z5811,Z1961,Z1961⟩,⟨Z2764,(R Z6900 u64 64),Z2764,Z2764⟩,Z3536⟩,⟨⟨Z1105,Z5414,Z1105,Z1105⟩,⟨Z2146,(R (R Z6192 u74 74) u92 92),Z2146,Z2146⟩,⟨(R Z2888 u88 88),(R (R Z7510 u24 24) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4386,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1504 29),(R (R Z5593 u26 26) u90 90),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),(R (R Z6532 u64 64) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3089,(R Z7786 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R Z347 u79 79),Z4612,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1815,Z5701,Z1815,Z1815⟩,⟨Z2645,(R (R Z6769 u68 68) u75 75),Z2645,Z2645⟩,Z3326⟩,⟨⟨(R Z933 u90 90),Z5330,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u39 Z1996 39),Z5870,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2783,(R (R (R Z7107 u24 24) u88 88) u92 92),Z2783,Z2783⟩,Z3617⟩,⟨⟨Z1167,(R (R Z5441 u26 26) u90 90),Z1167,Z1167⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6262 u75 75),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z2947,(R (R (R Z7635 u24 24) u88 88) u92 92),Z2947,Z2947⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R (R Z4442 u26 26) u90 90),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5614 u26 26) u90 90),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2517 113),Z6570,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u80 Z394 80),Z4795,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1843 u44 44),Z5733,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2669,(R (R Z6829 u68 68) u92 92),Z2669,Z2669⟩,Z3392⟩,⟨⟨Z985,Z5354,Z985,Z985⟩,⟨(R u39 Z2040 39),(R Z6024 u68 68),(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨Z2818,(R (R (R Z7203 u24 24) u74 74) u88 88),Z2818,Z2818⟩,Z3684⟩,⟨⟨(R Z1304 u90 90),Z5496,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u108 Z2282 108),(R Z6408 u92 92),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R Z2996 u90 90),(R (R Z7664 u24 24) u88 88),(R Z2996 u90 90),(R Z2996 u90 90)⟩,Z3996⟩⟩,⟨⟨⟨(R u14 Z256 14),(R (R Z4466 u26 26) u90 90),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5642 u26 26) u90 90),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2549 113),Z6620,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3254⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4826 u26 26) u90 90),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u109 Z1905 109),Z5757,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),(R Z6853 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3465⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z5384,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z2076,Z6078,Z2076,Z2076⟩,⟨(R Z2861 u64 64),(R Z7356 u75 75),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3761⟩,⟨⟨Z1418,(R (R Z5515 u26 26) u90 90),Z1418,Z1418⟩,⟨(R u109 Z2320 109),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3029,(R Z7699 u92 92),Z3029,Z3029⟩,Z4048⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25994 ok25994)
