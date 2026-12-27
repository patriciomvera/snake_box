import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s38339 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389566573) (lf 7305649320498383061004) (lf 57349)) (node (lf 85837127663781805736280084) (lf 1134996726899245086) (lf 9076843027138708570180) (lf 85837127663781805736280084)) (node (lf 1515703) (lf 8264916051025648255006) (lf 1515703) (lf 1515703)) (node (lf 6510272537) (lf 1130484879860072462) (lf 6510272537) (lf 6510272537))) (node (node (lf 1122313) (lf 3178789) (lf 8781541969884674048014) (lf 1122313)) (node (lf 10846928735012479320070) (lf 963877535526600768) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575607) (lf 8264961094718503436332) (lf 12953575607) (lf 12953575607)) (node (lf 8523603999) (lf 138004682096672) (lf 8523603999) (lf 8523603999))) (node (node (lf 2214715401) (lf 3539279) (lf 8560181045397803286550) (lf 2214715401)) (node (lf 130304007577765) (lf 8264852997332330070040) (lf 130304007577765) (lf 130304007577765)) (node (lf 4899528773) (lf 8264961099116549947444) (lf 4899528773) (lf 4899528773)) (node (lf 16577798375) (lf 1130531063107223622) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615582834835) (lf 864774695835664408) (lf 1071986461069115424) (lf 100615582834835)) (node (lf 33538930286629) (lf 7526983236581629083676) (lf 33538930286629) (lf 33538930286629)) (node (lf 1504262753647902734) (lf 963875881829974080) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 909417) (lf 936838891573641224) (lf 909417) (lf 909417)))) (node (node (node (lf 1204363) (lf 8523620417) (lf 8781541968785162420236) (lf 1204363)) (node (lf 105014031999119) (lf 1008900885470511148) (lf 1099008065410072684) (lf 105014031999119)) (node (lf 417835) (lf 9297969747952281223198) (lf 417835) (lf 417835)) (node (lf 680011) (lf 698140415546802196) (lf 680011) (lf 680011))) (node (node (lf 80396297311661228071944203) (lf 3359023) (lf 828743699054985236) (lf 80396297311661228071944203)) (node (lf 15637733541) (lf 1135017070347386952) (lf 15637733541) (lf 15637733541)) (node (lf 869299194305118384) (lf 8265060173910305767468) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 942183) (lf 1130511269750145062) (lf 942183) (lf 942183))) (node (node (lf 12013707411) (lf 3318163) (lf 1107975676205760544) (lf 12013707411)) (node (lf 34637770711055) (lf 7527055291976643887128) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035269) (lf 8265060178308352278580) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908965) (lf 1130538761970434152) (lf 1908965) (lf 1908965))) (node (node (lf 7895918115861830975622) (lf 107212585287704) (lf 1044949473765949476) (lf 7895918115861830975622)) (node (lf 134702322458773) (lf 6715398554930970476572) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 9298122895628379537484) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 8781532959386884407304) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 7305586271203111387150) (lf 9463472261)) (node (lf 53330676293663) (lf 819754099167117364) (lf 53330676293663) (lf 53330676293663)) (node (lf 1548349) (lf 7527172388865490616350) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 85222217744406) (lf 1663131) (lf 1663131))) (node (node (lf 112711552835723) (lf 3359035) (lf 8560172037099036901396) (lf 112711552835723)) (node (lf 15637880969) (lf 1008922877850550356) (lf 15637880969) (lf 15637880969)) (node (lf 55531042086981) (lf 810743598894448686) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 1071953475719790619) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117108257235091) (lf 3539315) (lf 1062946276330831904) (lf 117108257235091)) (node (lf 8781442908838841073806) (lf 819738703521300504) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 42336231399437) (lf 7527172402059630149686) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 8781280757807751200776) (lf 7315497005) (lf 7315497005))) (node (node (lf 18143619751945) (lf 954848888547205148) (lf 8707691961886615994416) (lf 18143619751945)) (node (lf 34638307581975) (lf 819740902544556060) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269653364932) (lf 1130484879457419272) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298262528114529304756) (lf 639588115048153100) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 2617368583) (lf 3277079) (lf 1107963581577822222) (lf 2617368583)) (node (lf 1351717) (lf 900827140072210486) (lf 1351717) (lf 1351717)) (node (lf 16980091061) (lf 9298167906335885885470) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 91269867290656) (lf 14832804045) (lf 14832804045))) (node (node (lf 253967) (lf 3342661) (lf 7305649325995941199894) (lf 253967)) (node (lf 24741897609229) (lf 5829873772398985314328) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670170696942895236) (lf 8265042160611307880494) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 1130537659237564472) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822230220957683957892) (lf 3359103) (lf 1098986069003108384) (lf 7822230220957683957892)) (node (lf 12953460911) (lf 9298077831044803428376) (lf 12953460911) (lf 12953460911)) (node (lf 130306960662733) (lf 7822320312737077985344) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 936831194992132104) (lf 1957999) (lf 1957999))) (node (node (lf 84122707067016) (lf 810737553727979550) (lf 9076861030542101807152) (lf 84122707067016)) (node (lf 1515577) (lf 9298077833243826683932) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 1130484879725854732) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577798329) (lf 8559964867118130970636) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 286727) (lf 1139548161054703836) (lf 7305703363693911605260) (lf 286727)) (node (lf 846763051944411276) (lf 86869874860062) (lf 1071971073811923014) (lf 846763051944411276)) (node (lf 12953526453) (lf 6715398556030482104350) (lf 12953526453) (lf 12953526453)) (node (lf 5704851481) (lf 1130494775464869902) (lf 5704851481) (lf 5704851481))) (node (node (lf 4899020805) (lf 3326245) (lf 1071971070053826574) (lf 4899020805)) (node (lf 12282355879) (lf 1008913531800387648) (lf 12282355879) (lf 12282355879)) (node (lf 12819292319) (lf 7527136367765052981292) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 135250333057056) (lf 1843297) (lf 1843297))) (node (node (lf 3288440841) (lf 3424599) (lf 9076843001849941131286) (lf 3288440841)) (node (lf 130303739076749) (lf 6641602569237720039448) (lf 130303739076749) (lf 130303739076749)) (node (lf 4899528713) (lf 7527136372163099492404) (lf 4899528713) (lf 4899528713)) (node (lf 16040911047) (lf 1130537660177088582) (lf 16040911047) (lf 16040911047))) (node (node (lf 118208171548823) (lf 918823944382414872) (lf 1108019656671526944) (lf 118208171548823)) (node (lf 64324987297813) (lf 9297870667660967264284) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027423944) (lf 8265060189303468556360) (lf 14027423944) (lf 14027423944)) (node (lf 7315726385) (lf 6789194527430081380360) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 1597587) (lf 794689) (lf 1071971069919608844) (lf 1597587)) (node (lf 999886538786652302) (lf 94566456254508) (lf 9076870070726705397868) (lf 999886538786652302)) (node (lf 1548459) (lf 7527091324072197799966) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 747682760227078164) (lf 1810643) (lf 1810643))) (node (node (lf 11476787339) (lf 3522863) (lf 1044916484389994516) (lf 11476787339)) (node (lf 12416508041) (lf 109964250038344) (lf 12416508041) (lf 12416508041)) (node (lf 106115624272048) (lf 954857687458938924) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990885) (lf 1062940781927301158) (lf 1990885) (lf 1990885))) (node (node (lf 7748434236364146507923) (lf 3309923) (lf 891803990382395424) (lf 7748434236364146507923)) (node (lf 91277957943850287122169870) (lf 783709906502271000) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044949476249747652) (lf 954862085505450036) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040960235) (lf 1108015258624950299) (lf 16040960235) (lf 16040960235))) (node (node (lf 7896026205551422750854) (lf 774708756574732316) (lf 1107999868549251108) (lf 7896026205551422750854)) (node (lf 9002839869819446395028) (lf 8264925057125391384604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933445) (lf 963886876946251860) (lf 5704933445) (lf 5704933445)) (node (lf 13724936101521842143284) (lf 8781541966586139164680) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 9076473702282449567758) (lf 10000375941)) (node (lf 4362346525) (lf 918833290969448500) (lf 4362346525) (lf 4362346525)) (node (lf 4094074925) (lf 9298059819944828796958) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 828747553654112278) (lf 6510321741) (lf 6510321741))) (node (node (lf 112711552966797) (lf 3506491) (lf 738672804677025814) (lf 112711552966797)) (node (lf 1044936279761125512) (lf 116556688949315) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 97926681115941660810297348) (lf 7896026214343152943150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 1130538758212337712) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516339658901) (lf 3277175) (lf 882806686598234144) (lf 99516339658901)) (node (lf 1450033) (lf 7896071238244798824472) (lf 1450033) (lf 1450033)) (node (lf 12249052438445024641036) (lf 900819989488533558) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104127639725) (lf 936826796945555464) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1677893641) (lf 1008892084880695324) (lf 8781532981377116962864) (lf 1677893641)) (node (lf 105015777091751) (lf 7896071240443822080028) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653250196) (lf 1130504670667014152) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13798732086116386390102) (lf 8559928838321111941132) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4765048839) (lf 3375389) (lf 8707610878401625505806) (lf 4765048839)) (node (lf 10773348927598900822020) (lf 100066497904694) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9298023808193998979228) (lf 7379481350381815316524) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 14832738461) (lf 138000520839200) (lf 14832738461) (lf 14832738461))) (node (node (lf 3154370575) (lf 3293511) (lf 7305658333195195957270) (lf 3154370575)) (node (lf 59926672416805) (lf 7084252369413516525592) (lf 59926672416805) (lf 59926672416805)) (node (lf 6912811079) (lf 9298077843139431333934) (lf 6912811079) (lf 6912811079)) (node (lf 16443547813) (lf 1130512371275055172) (lf 16443547813) (lf 16443547813))) (node (node (lf 30238650343447) (lf 3473791) (lf 1062958370958917664) (lf 30238650343447)) (node (lf 3691421747) (lf 954846692342661144) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 900825487046672448) (lf 121509793800333) (lf 121509793800333)) (node (lf 909359) (lf 747672307484590088) (lf 909359) (lf 909359))) (node (node (lf 237595) (lf 878307491057238046) (lf 9076680890955053170744) (lf 237595)) (node (lf 35737953542169) (lf 9298113862040845713436) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804653068439) (lf 792710508485935116) (lf 135804653068439) (lf 135804653068439)) (node (lf 16510779576) (lf 738667307118886924) (lf 16510779576) (lf 16510779576))))) (node (node (node (node (lf 1138821) (lf 9335178535360133824700) (lf 8781478918390379118604) (lf 1138821)) (node (lf 8117414155484147122316) (lf 864785697394393132) (lf 9003056051943247773766) (lf 8117414155484147122316)) (node (lf 12953526425) (lf 7895990176750040891422) (lf 12953526425) (lf 12953526425)) (node (lf 1549291054145536024) (lf 1130511268139532302) (lf 1549291054145536024) (lf 1549291054145536024))) (node (node (lf 110511187370119) (lf 3309863) (lf 9076861011850404134926) (lf 110511187370119)) (node (lf 15503515783) (lf 105564056043584) (lf 15503515783) (lf 15503515783)) (node (lf 4362592313) (lf 9298023798844391161900) (lf 4362592313) (lf 4362592313)) (node (lf 15101313244) (lf 828752501791981604) (lf 15101313244) (lf 15101313244))) (node (node (lf 1225005487863463944) (lf 3293529) (lf 828752495148040224) (lf 1225005487863463944)) (node (lf 8707709976289488486540) (lf 7822194189957278826520) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259970569) (lf 9298023803242437673012) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 138004548681836) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615985488019) (lf 963859940656201752) (lf 936849888569131044) (lf 100615985488019)) (node (lf 93091568025196665124454420) (lf 7084324429206577840156) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728595) (lf 954873080621727816) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 8560081958509419560968) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 5534689832924518449166) (lf 1409359877)) (node (lf 18144022470681) (lf 900827139535339566) (lf 18144022470681) (lf 18144022470681)) (node (lf 1564827) (lf 819742002056183838) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 828747553519894548) (lf 1827027) (lf 1827027))) (node (node (lf 3020005387) (lf 3473717) (lf 1107966880112705556) (lf 3020005387)) (node (lf 11879620745) (lf 1135019267223158860) (lf 11879620745) (lf 11879620745)) (node (lf 614467) (lf 1008900882987483180) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1130538757541249062) (lf 1990887) (lf 1990887))) (node (node (lf 46732801155093) (lf 3260777) (lf 1071947978161569824) (lf 46732801155093)) (node (lf 97318524477583) (lf 8264952076524132401176) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044949476249731208) (lf 1008905281033994292) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943787) (lf 1130537662861443182) (lf 16040943787) (lf 16040943787))) (node (node (lf 31337759301653) (lf 819740898585133084) (lf 936857585284857894) (lf 31337759301653)) (node (lf 31339772796967) (lf 7379508363183486566428) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852433429) (lf 9298167937122211463254) (lf 7852433429) (lf 7852433429)) (node (lf 16980549861) (lf 1062963870396416008) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 828740400520101902) (lf 13221666949)) (node (lf 6509830169) (lf 1008905283517022260) (lf 6509830169) (lf 6509830169)) (node (lf 8389107757) (lf 9298077834343338311710) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 1130531059885998102) (lf 6241820701) (lf 6241820701))) (node (node (lf 918828892453707914) (lf 3408193) (lf 882787994900365334) (lf 918828892453707914)) (node (lf 3154485291) (lf 117656200593475) (lf 3154485291) (lf 3154485291)) (node (lf 112713432342661) (lf 7379562416274619760686) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 138002669436984) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136316053) (lf 3187075) (lf 1062950674377408544) (lf 117110136316053)) (node (lf 4362477615) (lf 7822320290746845429784) (lf 4362477615) (lf 4362477615)) (node (lf 114912724082885) (lf 9298113876334496874550) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307497500845) (lf 666607513789169672) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3825475609) (lf 1134992876326379548) (lf 8781541988576371720240) (lf 3825475609)) (node (lf 135802505322647) (lf 7822320292945868685340) (lf 135802505322647) (lf 135802505322647)) (node (lf 5839052823) (lf 1130512367248523272) (lf 5839052823) (lf 5839052823)) (node (lf 16577880279) (lf 666609712812425228) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13355786375) (lf 3490077) (lf 8781442890692871716878) (lf 13355786375)) (node (lf 12148056197) (lf 918839888039215168) (lf 12148056197) (lf 12148056197)) (node (lf 4362592287) (lf 9297942734051098345516) (lf 4362592287) (lf 4362592287)) (node (lf 794719) (lf 138001057775648) (lf 794719) (lf 794719))) (node (node (lf 86871016292486) (lf 3440973) (lf 8781442895090918227990) (lf 86871016292486)) (node (lf 90673421238059478307651620) (lf 9297861658262689251352) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127007083520135) (lf 954858786970566702) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986815079) (lf 1130531062973005892) (lf 7986815079) (lf 7986815079))) (node (node (lf 47832446984211) (lf 702645109250031640) (lf 127557308317728) (lf 47832446984211)) (node (lf 16308936883) (lf 9298167903037351002136) (lf 16308936883) (lf 16308936883)) (node (lf 8707800064226900869260) (lf 9298077853035035983936) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877742) (lf 114358336356360) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1286299) (lf 918823944785068062) (lf 1071971072872398904) (lf 1286299)) (node (lf 106115288719541) (lf 9298167905236374257692) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951382) (lf 1130531059214909452) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056315) (lf 882782497342226444) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1138823) (lf 8523849825) (lf 8781532961585907662860) (lf 1138823)) (node (lf 86441664234464075638292494) (lf 918841537910636588) (lf 1071984268622545000) (lf 86441664234464075638292494)) (node (lf 516157) (lf 7084360459103108497438) (lf 516157) (lf 516157)) (node (lf 1007709) (lf 1071934784021946382) (lf 1007709) (lf 1007709))) (node (node (lf 13490004101) (lf 3440941) (lf 936831195797438484) (lf 13490004101)) (node (lf 8486322024707295297670) (lf 954873077803057219) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362477601) (lf 9298059827641410191404) (lf 4362477601) (lf 4362477601)) (node (lf 843877) (lf 792724797103849499) (lf 843877) (lf 843877))) (node (node (lf 1204243) (lf 3440987) (lf 1044925280483049504) (lf 1204243)) (node (lf 26941189316623) (lf 774702707247513624) (lf 26941189316623) (lf 26941189316623)) (node (lf 110514274869385) (lf 8265042163909842763828) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 1062977065811017832) (lf 15638257865) (lf 15638257865))) (node (node (lf 118208171532423) (lf 1134990677303123992) (lf 936857585150640164) (lf 118208171532423)) (node (lf 134702591025317) (lf 7895981168451274506268) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 1008916276150272072) (lf 14430150867) (lf 14430150867)) (node (lf 16443662515) (lf 7305793433487435923464) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 8781316789903305113614) (lf 4630618117)) (node (lf 35736342749209) (lf 1008913530592428078) (lf 35736342749209) (lf 35736342749209)) (node (lf 1400987) (lf 7896071241543333707806) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 1130531059751780372) (lf 1728715) (lf 1728715))) (node (node (lf 5167751181) (lf 3178809) (lf 9002803822876323872788) (lf 5167751181)) (node (lf 15637717129) (lf 112158642372675) (lf 15637717129) (lf 15637717129)) (node (lf 1663171) (lf 7527082325669036064814) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 138002669371440) (lf 1925315) (lf 1925315))) (node (node (lf 83418980840614172431630340) (lf 3375473) (lf 882802288551657504) (lf 83418980840614172431630340)) (node (lf 96218744414351) (lf 7379517368183718068248) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980235) (lf 7896071254737473241142) (lf 13758980235) (lf 13758980235)) (node (lf 59930564993069) (lf 7231754255613330292744) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 2214797335) (lf 900805692213452828) (lf 7231952435987167510576) (lf 2214797335)) (node (lf 65424767508503) (lf 9297969746852769595420) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 137997836312584) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547829) (lf 8781695088973470040072) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1543577607) (lf 3522835) (lf 1044913185855111182) (lf 1543577607)) (node (lf 1351843) (lf 98964502765620) (lf 1351843) (lf 1351843)) (node (lf 12953559197) (lf 9298113863140357341214) (lf 12953559197) (lf 12953559197)) (node (lf 15101305045) (lf 1130537656955863062) (lf 15101305045) (lf 15101305045))) (node (node (lf 3154239499) (lf 3178821) (lf 1062931982679539734) (lf 3154239499)) (node (lf 15772016811) (lf 123158389571680) (lf 15772016811) (lf 15772016811)) (node (lf 125907840311429) (lf 9298023799943902789678) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906709733) (lf 1062950677531951160) (lf 15906709733) (lf 15906709733))) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 891820483057057824) (lf 6641530511650192507012)) (node (lf 401453) (lf 900803496814116888) (lf 401453) (lf 401453)) (node (lf 130305886871693) (lf 9298167919530025418806) (lf 130305886871693) (lf 130305886871693)) (node (lf 1067481769849749676) (lf 675614713043927048) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101715094462613) (lf 107212853723164) (lf 1071971072335527984) (lf 101715094462613)) (node (lf 9076653869361651925142) (lf 900805695837372444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641372183) (lf 1130533257969762312) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577650871) (lf 675616912067182604) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 7305793436785970806798) (lf 11208417415)) (node (lf 125906229502117) (lf 954868679756505152) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341879) (lf 9297969755648862617644) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 138004279394336) (lf 8523604055) (lf 8523604055))) (node (node (lf 783713206178758790) (lf 3359055) (lf 8781478923887937257494) (lf 783713206178758790)) (node (lf 97318390292621) (lf 7084261376612771282968) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035937878814244998) (lf 1008901982499110958) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 1130537660042870852) (lf 7986798663) (lf 7986798663))) (node (node (lf 84023517546408279848181778) (lf 783715955561054232) (lf 135253889826848) (lf 84023517546408279848181778)) (node (lf 1482805) (lf 6420178592157042720796) (lf 1482805) (lf 1482805)) (node (lf 7449698375) (lf 9298113881832055013440) (lf 7449698375) (lf 7449698375)) (node (lf 131407344877742) (lf 1098953083653980168) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1286173) (lf 963859941058854942) (lf 8707755023276515573828) (lf 1286173)) (node (lf 12953526455) (lf 6715389548831227346974) (lf 12953526455) (lf 12953526455)) (node (lf 6510272597) (lf 1130534357749841932) (lf 6510272597) (lf 6510272597)) (node (lf 2072827) (lf 1062926485121400844) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 155653) (lf 8389566557) (lf 936838891842076684) (lf 155653)) (node (lf 85837127663781805736280076) (lf 1134993975838007326) (lf 9076861041537218084932) (lf 85837127663781805736280076)) (node (lf 12416639129) (lf 9297933719155262193694) (lf 12416639129) (lf 12416639129)) (node (lf 5839069209) (lf 85221680873486) (lf 5839069209) (lf 5839069209))) (node (node (lf 1677795335) (lf 3195173) (lf 9076689875064563744782) (lf 1677795335)) (node (lf 10847144912193109418018) (lf 1008911876090232867) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575599) (lf 9297978762848117375020) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 134150821412896) (lf 15101321431) (lf 15101321431))) (node (node (lf 3288457225) (lf 3391829) (lf 1044949472826425366) (lf 3288457225)) (node (lf 103915728511117) (lf 9297870665461944008728) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259987013) (lf 9297978767246163886132) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 1062958374113345606) (lf 15638257863) (lf 15638257863))) (node (node (lf 118207768879251) (lf 878307490654584856) (lf 1099008059235991584) (lf 118207768879251)) (node (lf 31339638464533) (lf 7822131141761518780444) (lf 31339638464533) (lf 31339638464533)) (node (lf 1504262754990112782) (lf 9298167925027583557696) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 7449944113) (lf 7231871349203642138632) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 1335435) (lf 1024097) (lf 9076689873965052117004) (lf 1335435)) (node (lf 122606218043535) (lf 1008913530458210348) (lf 1108015264664830060) (lf 122606218043535)) (node (lf 94905178124558540946620442) (lf 810734802801426462) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 614427) (lf 1130485979774369812) (lf 614427) (lf 614427))) (node (node (lf 9597722763) (lf 3408175) (lf 882786895388737556) (lf 9597722763)) (node (lf 12416589991) (lf 109959619084323) (lf 12416589991) (lf 12416589991)) (node (lf 869299194305118384) (lf 9298077842039919706156) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 106994141370981130044981282) (lf 1130512369261789222) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 14161191059) (lf 3514795) (lf 792724797103849504) (lf 14161191059)) (node (lf 61026049777679) (lf 7895990173451506008088) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455598217) (lf 918833288486420532) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908937) (lf 1130534364192292972) (lf 1908937) (lf 1908937))) (node (node (lf 7896026205551489900690) (lf 734173611149213724) (lf 1062963872275464228) (lf 7896026205551489900690)) (node (lf 6936804533563976614036) (lf 7084333436405832597532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309182611) (lf 963882478899740748) (lf 16309182611) (lf 16309182611)) (node (lf 68727329169461) (lf 936857583271591944) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 936831195394785294) (lf 10000343173)) (node (lf 2214830105) (lf 864790095440904244) (lf 2214830105) (lf 2214830105)) (node (lf 4362575925) (lf 7822320294045380313118) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 738675561106538518) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 95118293049477) (lf 3391803) (lf 8560181044298291658772) (lf 95118293049477)) (node (lf 828759099600830600) (lf 1135023665269669972) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 97926681115943860034904130) (lf 7084369475098456277038) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876069) (lf 1071953476592713776) (lf 1876069) (lf 1876069))) (node (node (lf 99516339626131) (lf 3195253) (lf 1071953475719790624) (lf 99516339626131)) (node (lf 8781505959783715651726) (lf 7379562404179991855128) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51132458639373) (lf 7896107283534492270646) (lf 51132458639373) (lf 51132458639373)) (node (lf 68726792429613) (lf 639585916024897544) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 31338296188949) (lf 963859940924637212) (lf 7305793455477668479024) (lf 31338296188949)) (node (lf 65424633159703) (lf 7379562406379015110684) (lf 65424633159703) (lf 65424633159703)) (node (lf 990909030104334484) (lf 1130485978969063432) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023543) (lf 7231763265011608305676) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764852231) (lf 3293463) (lf 936838891976294414) (lf 4764852231)) (node (lf 29140078338053) (lf 918834384642531382) (lf 29140078338053) (lf 29140078338053)) (node (lf 12684992669) (lf 1008893186406088734) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 137999849668640) (lf 16980353237) (lf 16980353237))) (node (node (lf 385039) (lf 3162439) (lf 936838892513165334) (lf 385039)) (node (lf 59926403964965) (lf 6346382606463792283672) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172895966150788) (lf 9298059828740921819182) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 1107986673805738040) (lf 15906676933) (lf 15906676933))) (node (node (lf 7822230220957885309060) (lf 3383707) (lf 1107993268392067104) (lf 7822230220957885309060)) (node (lf 12953460909) (lf 918817895323631640) (lf 12953460909) (lf 12953460909)) (node (lf 121510062301325) (lf 7896107289032050409536) (lf 121510062301325) (lf 121510062301325)) (node (lf 909419) (lf 8781325793804024987656) (lf 909419) (lf 909419))) (node (node (lf 101165338640532) (lf 819744752982736926) (lf 7305793459875714990136) (lf 101165338640532)) (node (lf 35737953558581) (lf 918820094346887196) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164759) (lf 85221546655756) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443580601) (lf 8707538819708075819020) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 548871) (lf 1139548161054703804) (lf 936845488911941644) (lf 548871)) (node (lf 990878240020267148) (lf 107212987940894) (lf 1107999870830952518) (lf 990878240020267148)) (node (lf 12416622745) (lf 7084333437505344225310) (lf 12416622745) (lf 12416622745)) (node (lf 6510157849) (lf 1130500273023090702) (lf 6510157849) (lf 6510157849))) (node (node (lf 4899151881) (lf 3162407) (lf 1107999867072856078) (lf 4899151881)) (node (lf 11745419399) (lf 1135012670153392192) (lf 11745419399) (lf 11745419399)) (node (lf 12819226783) (lf 7822284272944942678060) (lf 12819226783) (lf 12819226783)) (node (lf 794657) (lf 135248185573408) (lf 794657) (lf 794657))) (node (node (lf 3288604685) (lf 3178841) (lf 9076861016248450646038) (lf 3288604685)) (node (lf 6936768500368374268044) (lf 6715389545532692463640) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259986953) (lf 7822284277342989189172) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1130538759688732742) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615582834823) (lf 918817891968114712) (lf 936839992964333604) (lf 100615582834823)) (node (lf 93089501971846011145191444) (lf 711654511487467548) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15034097868) (lf 9298077857433082495048) (lf 15034097868) (lf 15034097868)) (node (lf 892977) (lf 7231916385199915925512) (lf 892977) (lf 892977)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 1107999866938638348) (lf 7158066364012550996100)) (node (lf 999903581552459926) (lf 810743601377476654) (lf 9076897092324469669996) (lf 999903581552459926)) (node (lf 2056381) (lf 7822239229252087496734) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 1130494775867523092) (lf 1810635) (lf 1810635))) (node (node (lf 13624270987) (lf 3375413) (lf 1062930883167911956) (lf 13624270987)) (node (lf 15637880999) (lf 954875282128011340) (lf 15637880999) (lf 15637880999)) (node (lf 106115490054320) (lf 9298122878036193493036) (lf 106115490054320) (lf 106115490054320)) (node (lf 1876163) (lf 1130533259983028262) (lf 1876163) (lf 1876163))) (node (node (lf 1220629) (lf 3342691) (lf 114360349671456) (lf 1220629)) (node (lf 91277957943850287122137102) (lf 7084360455804573614104) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 936859236700815496) (lf 9298122882434240004148) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726091) (lf 1108015261108060268) (lf 15906726091) (lf 15906726091))) (node (node (lf 1253401) (lf 783715955829489692) (lf 9076861023945032040484) (lf 1253401)) (node (lf 9002857884217955877012) (lf 9297942725255005323292) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135158341) (lf 9298167936022699835476) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549875) (lf 9002902895471056437256) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 11074117765) (lf 3457291) (lf 738668406630514702) (lf 11074117765)) (node (lf 6509830173) (lf 954862087988478004) (lf 6509830173) (lf 6509830173)) (node (lf 4094074909) (lf 900806795349000222) (lf 4094074909) (lf 4094074909)) (node (lf 6510321693) (lf 1130504671606538262) (lf 6510321693) (lf 6510321693))) (node (node (lf 774704907278172292) (lf 3522875) (lf 747680004065984534) (lf 774704907278172292)) (node (lf 1044936280432230536) (lf 116561319805012) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 97926681115943859833552900) (lf 8264961095818015064110) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 882806692436803640) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108525703317) (lf 3309943) (lf 891813885987192864) (lf 117108525703317)) (node (lf 35737416622125) (lf 8265006119719660945432) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249124496039062568972) (lf 7896125297933001785398) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130307900154029) (lf 8707502788712033533960) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3825410069) (lf 1008895937198424092) (lf 936857585955946544) (lf 3825410069)) (node (lf 101717107859607) (lf 8265006121918684200988) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 882790748243132424) (lf 1761367) (lf 1761367)) (node (lf 13798732086116386258998) (lf 8707502790911056789516) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 9597689991) (lf 3391773) (lf 6789194530728616263694) (lf 9597689991)) (node (lf 12148121765) (lf 900825489529700416) (lf 12148121765) (lf 12148121765)) (node (lf 1564735) (lf 7527055302971760164908) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 101158828113947) (lf 16980353181) (lf 16980353181))) (node (node (lf 96217938911371) (lf 3342663) (lf 6789194535126662774806) (lf 96217938911371)) (node (lf 59926672416781) (lf 7379400274593406222360) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217821732469624815622) (lf 918829989951537198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 114362363183131) (lf 15369543845) (lf 15369543845))) (node (node (lf 47830836387863) (lf 3506559) (lf 1071965570347876384) (lf 47830836387863)) (node (lf 7717969971) (lf 8265105198911463276568) (lf 7717969971) (lf 7717969971)) (node (lf 130305886822541) (lf 7822338327135587500096) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960495) (lf 828737101985218568) (lf 7449960495) (lf 7449960495))) (node (node (lf 253979) (lf 900809546275553310) (lf 8560181064089500958776) (lf 253979)) (node (lf 1405154423445291032) (lf 954848891365916700) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 135804116066455) (lf 1130500272888872972) (lf 135804116066455) (lf 135804116066455)) (node (lf 135256306679992) (lf 747674506507845644) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 1204357) (lf 8523800687) (lf 7305793435686459179020) (lf 1204357)) (node (lf 1302559) (lf 878307491996762156) (lf 9076843028238220197958) (lf 1302559)) (node (lf 1581241) (lf 8264925058224903012382) (lf 1581241) (lf 1581241)) (node (lf 1549291054011318296) (lf 138002669092878) (lf 1549291054011318296) (lf 1549291054011318296))) (node (node (lf 13490004103) (lf 3326247) (lf 675621310113693716) (lf 13490004103)) (node (lf 100617059360903) (lf 105561572532288) (lf 100617059360903) (lf 100617059360903)) (node (lf 35737953509409) (lf 864785694911365164) (lf 35737953509409) (lf 35737953509409)) (node (lf 123709958095056) (lf 114360216412196) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1225005489071439884) (lf 3342681) (lf 882795691481792544) (lf 1225005489071439884)) (node (lf 8707709974640019669132) (lf 7895981166252251250712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028745) (lf 864790092957876276) (lf 7047028745) (lf 7047028745)) (node (lf 9076870068535266164902) (lf 130855843250203) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118208171532435) (lf 963853888912908312) (lf 7305793448880598712356) (lf 118208171532435)) (node (lf 99517816152213) (lf 7379472334386467536924) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 9298122893429356281928) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395719213236274) (lf 8781442887394336833544) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 666610812324053006) (lf 2483101701)) (node (lf 2214846493) (lf 918829992434565166) (lf 2214846493) (lf 2214846493)) (node (lf 2056383) (lf 7379562407478526738462) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 1130504671472320532) (lf 1827019) (lf 1827019))) (node (node (lf 3020005381) (lf 3359031) (lf 6789140490831622602772) (lf 3020005381)) (node (lf 15637815461) (lf 1135019264605519939) (lf 15637815461) (lf 15637815461)) (node (lf 680003) (lf 1135001672554086444) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1130504673351368752) (lf 1892547) (lf 1892547))) (node (node (lf 46732801187861) (lf 3309929) (lf 1098969576328445984) (lf 46732801187861)) (node (lf 131403519221927) (lf 9297969744653746339864) (lf 131403519221927) (lf 131403519221927)) (node (lf 630859) (lf 1135006070600597556) (lf 630859) (lf 630859)) (node (lf 9224444023324234301610) (lf 1130538762373087342) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1677910037) (lf 864780749122306076) (lf 8560181054193896308774) (lf 1677910037)) (node (lf 34638441930791) (lf 7527082315773431414812) (lf 34638441930791) (lf 34638441930791)) (node (lf 64327135043605) (lf 1008923972731666518) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549845) (lf 1071971069651173384) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13221798021) (lf 3490065) (lf 882783596853854222) (lf 13221798021)) (node (lf 6510092321) (lf 1008913530995081268) (lf 6510092321) (lf 6510092321)) (node (lf 8389107741) (lf 918821193858514974) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 1062934734277804054) (lf 8389369933) (lf 8389369933))) (node (node (lf 918828892453707908) (lf 3473729) (lf 891795194289324054) (lf 918828892453707908)) (node (lf 11745468587) (lf 1135030262339436640) (lf 11745468587) (lf 11745468587)) (node (lf 117111478853765) (lf 7822284274044454305838) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 1044936279022436408) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516339626117) (lf 3219847) (lf 1071957873766367264) (lf 99516339626117)) (node (lf 401455) (lf 7896107267041817853976) (lf 401455) (lf 401455)) (node (lf 114912724082829) (lf 954863185017077814) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127393965) (lf 6493920521460625080328) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3825410057) (lf 1135014318951071772) (lf 9076689893756261417008) (lf 3825410057)) (node (lf 135801968320663) (lf 7896107269240841109532) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986667543) (lf 1044920334828765192) (lf 7986667543) (lf 7986667543)) (node (lf 16577880247) (lf 6789068428839538032652) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10134610055) (lf 3522845) (lf 7305739393590442262542) (lf 10134610055)) (node (lf 15369412773) (lf 918839882200670272) (lf 15369412773) (lf 15369412773)) (node (lf 8523358271) (lf 783720901618548780) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 107756703186971) (lf 8523620447) (lf 8523620447))) (node (node (lf 95667109314694) (lf 3457357) (lf 9076590800270807924758) (lf 95667109314694)) (node (lf 90673421184014633310388236) (lf 702645113209454616) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127008023044231) (lf 9298122879135705120814) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274567) (lf 1062957274601717828) (lf 7047274567) (lf 7047274567))) (node (node (lf 47832447049751) (lf 734173610880778264) (lf 129756331606048) (lf 47832447049751)) (node (lf 12282388627) (lf 1008889887871205400) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 918839885556187200) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877742) (lf 1044909887320227848) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1302683) (lf 918821190502998046) (lf 9076861034940148318264) (lf 1302683)) (node (lf 12416639157) (lf 1008892086894460956) (lf 12416639157) (lf 12416639157)) (node (lf 1108003719927611542) (lf 1062926485121359884) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1024123) (lf 891789696731185164) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1204359) (lf 8523849793) (lf 936857583540027404) (lf 1204359)) (node (lf 86441664369572614550798358) (lf 954857689941966892) (lf 1099005866386817128) (lf 86441664369572614550798358)) (node (lf 499755) (lf 7379508364282998194206) (lf 499755) (lf 499755)) (node (lf 778315) (lf 1071934784895041550) (lf 778315) (lf 778315))) (node (node (lf 13490135177) (lf 3457325) (lf 738671705165398036) (lf 13490135177)) (node (lf 11879637157) (lf 963880284506996808) (lf 11879637157) (lf 11879637157)) (node (lf 96716463925156082222497824) (lf 900814491930394668) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 942181) (lf 1130500274633703462) (lf 942181) (lf 942181))) (node (node (lf 1543675923) (lf 3473755) (lf 1062939679260966944) (lf 1543675923)) (node (lf 61026184060967) (lf 6715398552731947221016) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035271) (lf 9298059832039456702516) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908967) (lf 1130533264412213352) (lf 1908967) (lf 1908967))) (node (node (lf 118209782210711) (lf 83571339714584) (lf 8560181053094384680996) (lf 118209782210711)) (node (lf 134702591025301) (lf 8264916049926136627228) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309199059) (lf 1135017065716875336) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 936856483759947784) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 675618011578810382) (lf 2483200005)) (node (lf 53328528793625) (lf 1135002774548742190) (lf 53328528793625) (lf 53328528793625)) (node (lf 2056363) (lf 8265006123018195828766) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 1062934734143586324) (lf 2056403) (lf 2056403))) (node (node (lf 42334217805837) (lf 3211577) (lf 7305739396888977145876) (lf 42334217805837)) (node (lf 12416589961) (lf 112163273293900) (lf 12416589961) (lf 12416589961)) (node (lf 1728707) (lf 7822230230848925761582) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1130531061630828592) (lf 1925283) (lf 1925283))) (node (node (lf 83418980840616371656237060) (lf 3457393) (lf 891809487940616224) (lf 83418980840616371656237060)) (node (lf 131403384938639) (lf 7527091320773662916632) (lf 131403384938639) (lf 131403384938639)) (node (lf 1053954476615417994) (lf 8265006136212335362102) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315693613) (lf 7305541231908302716936) (lf 7315693613) (lf 7315693613))) (node (node (lf 31337759301641) (lf 918823944650850332) (lf 7305739412282139934768) (lf 31337759301641)) (node (lf 30239992635415) (lf 810733703289798684) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206597) (lf 16844587035) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443416757) (lf 9076861008551869251592) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2617319431) (lf 3195157) (lf 1062927584633028622) (lf 2617319431)) (node (lf 1368227) (lf 864791188510081078) (lf 1368227) (lf 1368227)) (node (lf 16980123837) (lf 954849990877544478) (lf 16980123837) (lf 16980123837)) (node (lf 15101305037) (lf 1130538756467507222) (lf 15101305037) (lf 15101305037))) (node (node (lf 2080497671) (lf 3195205) (lf 1071939182068498454) (lf 2080497671)) (node (lf 8633859947400709554314) (lf 138549404876924) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670172896167502018) (lf 864786794422992942) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 1130533261190987832) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822122132367603810436) (lf 3473789) (lf 114362363183136) (lf 7822122132367603810436)) (node (lf 532529) (lf 7822338305145354944536) (lf 532529) (lf 532529)) (node (lf 121510062301381) (lf 1008906380545622070) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413930401964) (lf 6124994647185017716744) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 101715094462601) (lf 774708756708950046) (lf 8707908134668730171440) (lf 101715094462601)) (node (lf 9076626847213796245654) (lf 7822338307344378200092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 1130534357481406472) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 6789077436038792790028) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13355901063) (lf 3473695) (lf 8560172033800502018062) (lf 13355901063)) (node (lf 125906229436549) (lf 954870336271843392) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228243487) (lf 810742499382820908) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 129752774836256) (lf 6376054815) (lf 6376054815))) (node (node (lf 1006739465) (lf 3408207) (lf 7305793441184017317910) (lf 1006739465)) (node (lf 130304007577771) (lf 7379409281792660979736) (lf 130304007577771) (lf 130304007577771)) (node (lf 8486466154191170060422) (lf 1135002772065714222) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 1130538759554515012) (lf 7986798631) (lf 7986798631))) (node (node (lf 84023517546404981246148614) (lf 810737553325326360) (lf 1062977062656868384) (lf 84023517546404981246148614)) (node (lf 31339638579237) (lf 6715326497336932417564) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449665551) (lf 954868682575216704) (lf 7449665551) (lf 7449665551)) (node (lf 7449976937) (lf 1107960283042938888) (lf 7449976937) (lf 7449976937))) (node (node (lf 18143888187405) (lf 963857187447791646) (lf 8781541999571487998020) (lf 18143888187405)) (node (lf 106115288719513) (lf 7379472335485979164702) (lf 106115288719513) (lf 106115288719513)) (node (lf 5839167561) (lf 1130537656284774412) (lf 5839167561) (lf 5839167561)) (node (lf 2056435) (lf 1071933684510359564) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 548869) (lf 114852565098911132447113276) (lf 936839991353720844) (lf 548869)) (node (lf 85837127663780156267462668) (lf 1135014319085289502) (lf 1044949476047650886) (lf 85837127663780156267462668)) (node (lf 12953526453) (lf 774706005782396958) (lf 12953526453) (lf 12953526453)) (node (lf 6510256201) (lf 78073580224526) (lf 6510256201) (lf 6510256201))) (node (node (lf 4899020807) (lf 3260709) (lf 1044949472289554446) (lf 4899020807)) (node (lf 10847144907794593103878) (lf 1008911880586788928) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575583) (lf 819749698637578284) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 138005084799008) (lf 15101321375) (lf 15101321375))) (node (node (lf 3288604687) (lf 3424597) (lf 1071971070590697494) (lf 3288604687)) (node (lf 130304007577741) (lf 711652312464211992) (lf 130304007577741) (lf 130304007577741)) (node (lf 40136939708425) (lf 819754096684089396) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 1130533262130511942) (lf 15638257831) (lf 15638257831))) (node (node (lf 87421443301511) (lf 900809545872900120) (lf 1108015258624950304) (lf 87421443301511)) (node (lf 64325255864357) (lf 7895918118056491204636) (lf 64325255864357) (lf 64325255864357)) (node (lf 1504262754990080014) (lf 1008911878103760960) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 909361) (lf 7305658325498614562824) (lf 909361) (lf 909361)))) (node (node (node (lf 1597579) (lf 1024065) (lf 1044949472155336716) (lf 1597579)) (node (lf 122608365592719) (lf 1135001675037114412) (lf 8781713156148537688168) (lf 122608365592719)) (node (lf 1564861) (lf 7084369466302363254814) (lf 1564861) (lf 1564861)) (node (lf 104576584825608356753915930) (lf 85222083526676) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 11476770955) (lf 3457327) (lf 891794094777696276) (lf 11476770955)) (node (lf 11879637129) (lf 109962102554696) (lf 11879637129) (lf 11879637129)) (node (lf 106115624304824) (lf 918828890439909420) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892581) (lf 138002669289510) (lf 1892581) (lf 1892581))) (node (node (lf 12013723795) (lf 3162467) (lf 828753594659684384) (lf 12013723795)) (node (lf 91276186993368266130636814) (lf 8264925054926368129048) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595131529) (lf 7896161325630509187124) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 1099008061853302892) (lf 1925227) (lf 1925227))) (node (node (lf 7896026202252887867526) (lf 711654507528044572) (lf 1071971071530221604) (lf 7896026202252887867526)) (node (lf 9002857885867424759972) (lf 7379481341585722294300) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8929188018558074372242) (lf 1008918475173527628) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936101522781667380) (lf 8560181037701221892104) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 11074084997) (lf 3260681) (lf 8707538820807587446798) (lf 11074084997)) (node (lf 35736342732825) (lf 900818892459933748) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362575917) (lf 7896107270340352737310) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 1130494776001740822) (lf 1810525) (lf 1810525))) (node (node (lf 112710479093893) (lf 3440955) (lf 8781541973183208931348) (lf 112710479093893)) (node (lf 1044936280432230564) (lf 1135023662652096579) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 97926090784102505085681668) (lf 7379517380278345973806) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315726437) (lf 1130534360165761072) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108525670547) (lf 3277173) (lf 1098975073886666784) (lf 117108525670547)) (node (lf 8781505959783715618958) (lf 7527136356769936703512) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928551661581) (lf 8265042165009354391606) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 7231763262812585050120) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2214797333) (lf 963856087936163868) (lf 936856486444302384) (lf 2214797333)) (node (lf 93694038668630720082395158) (lf 7527136358968959959068) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364884) (lf 1130494775062216712) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 65428660084791) (lf 7305550241306580729868) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 2617434119) (lf 3326231) (lf 8781388847497343172622) (lf 2617434119)) (node (lf 10773132750418740527108) (lf 954863182198366262) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16980091053) (lf 1134993975972691998) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 96760244731931) (lf 14832803997) (lf 14832803997))) (node (node (lf 3154239499) (lf 3211591) (lf 9076536757075279380502) (lf 3154239499)) (node (lf 33538393350181) (lf 6420169582758764707864) (lf 33538393350181) (lf 33538393350181)) (node (lf 1630279) (lf 900815591442022446) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1130538758749208632) (lf 15906676901) (lf 15906676901))) (node (node (lf 1237015) (lf 3408255) (lf 114362497417248) (lf 1237015)) (node (lf 105564995961004) (lf 8265096191712208519192) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306155323533) (lf 8265042170506912530496) (lf 130306155323533) (lf 130306155323533)) (node (lf 1040495) (lf 9076473698983914684424) (lf 1040495) (lf 1040495))) (node (node (lf 101165338640520) (lf 864780749256523806) (lf 936856486981173304) (lf 101165338640520)) (node (lf 31339772813337) (lf 7896161312436369653788) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804653068487) (lf 137998104789004) (lf 135804653068487) (lf 135804653068487)) (node (lf 16510779624) (lf 8781325796003048243212) (lf 16510779624) (lf 16510779624))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1139548161054572732) (lf 936849886958518284) (lf 77978150488493595035746308)) (node (lf 990895282651873428) (lf 783720904101576748) (lf 8707908146763358076998) (lf 990895282651873428)) (node (lf 1515701) (lf 7379481342685233922078) (lf 1515701) (lf 1515701)) (node (lf 1549291054145634376) (lf 828747553117241358) (lf 1549291054145634376) (lf 1549291054145634376))) (node (node (lf 9740205143286557491204) (lf 3211559) (lf 8781695092272004923406) (lf 9740205143286557491204)) (node (lf 15503581351) (lf 1135012667535679552) (lf 15503581351) (lf 15503581351)) (node (lf 864796144030826654) (lf 7896071249239915102252) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958095056) (lf 138005219033120) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 3288604681) (lf 3211609) (lf 747687700647411744) (lf 3288604681)) (node (lf 8707709976289488486564) (lf 7084324427007554584600) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028805) (lf 7896071253637961613364) (lf 7047028805) (lf 7047028805)) (node (lf 16577781959) (lf 138004280246376) (lf 16577781959) (lf 16577781959))) (node (node (lf 118207768879239) (lf 954852741401444376) (lf 7305703376888051138596) (lf 118207768879239)) (node (lf 93091568025198314593337380) (lf 6420241642551826022428) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15034097864) (lf 918844283602698312) (lf 15034097864) (lf 15034097864)) (node (lf 860209) (lf 7305703361494888349704) (lf 860209) (lf 860209)))) (node (node (node (lf 1089541) (lf 3187075) (lf 8781695091172493295628) (lf 1089541)) (node (lf 999903581552459918) (lf 864786796906020910) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564851) (lf 8264961087021922041886) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 792714906532446228) (lf 2056413) (lf 2056413))) (node (node (lf 7453250302387237781643) (lf 3391797) (lf 1071938082556870676) (lf 7453250302387237781643)) (node (lf 15637733513) (lf 954875276826345539) (lf 15637733513) (lf 15637733513)) (node (lf 565315) (lf 963864886713696300) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1130534359494672422) (lf 1876131) (lf 1876131))) (node (node (lf 29139004497941) (lf 3178857) (lf 1044926379994693664) (lf 29139004497941)) (node (lf 97318524510351) (lf 7379508360984463310872) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044945627757707400) (lf 963869284760207412) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726059) (lf 1108015258960576620) (lf 15906726059) (lf 15906726059))) (node (node (lf 18143619768341) (lf 810737553593761820) (lf 7305793449980110340134) (lf 18143619768341)) (node (lf 9002857885867424645268) (lf 783712105525526556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7852433477) (lf 1008922873220038740) (lf 7852433477) (lf 7852433477)) (node (lf 16443662549) (lf 9076689871766028861448) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13221601413) (lf 3375377) (lf 747675606019473422) (lf 13221601413)) (node (lf 53330676293661) (lf 954870335466537012) (lf 53330676293661) (lf 53330676293661)) (node (lf 8389107765) (lf 7896125284738862252062) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 1130511268676403222) (lf 6241820749) (lf 6241820749))) (node (node (lf 918820095354028164) (lf 3350935) (lf 792716001010778134) (lf 918820095354028164)) (node (lf 1044936280432214152) (lf 1135024762163740739) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 117111747322053) (lf 9297978763947629002798) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 1130511270958104632) (lf 7852630117) (lf 7852630117))) (node (node (lf 99516071190661) (lf 3342711) (lf 114361557778464) (lf 99516071190661)) (node (lf 3288719405) (lf 9298023787849274884120) (lf 3288719405) (lf 3288719405)) (node (lf 12249124504285601153036) (lf 9298077847537477845046) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127590605) (lf 8781289765007005958152) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 31338296188937) (lf 1008892084880957468) (lf 8560181059691454447664) (lf 31338296188937)) (node (lf 135802102669463) (lf 9298023790048298139676) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839151175) (lf 1130511267736879112) (lf 5839151175) (lf 5839151175)) (node (lf 13798700558169410289718) (lf 8781289767206029213708) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 10134560903) (lf 3440925) (lf 936845489046159374) (lf 10134560903)) (node (lf 11611185285) (lf 900825483422752832) (lf 11611185285) (lf 11611185285)) (node (lf 4362592311) (lf 7895990184446622285868) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 101165472088096) (lf 1826911) (lf 1826911))) (node (node (lf 96217938911367) (lf 3375437) (lf 7305703369191469744150) (lf 96217938911367)) (node (lf 59926403915789) (lf 7526974227183351070744) (lf 59926403915789) (lf 59926403915789)) (node (lf 127008023060679) (lf 8265096203806836424750) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 114362363633732) (lf 1892455) (lf 1892455))) (node (node (lf 47832447000599) (lf 3539327) (lf 1098987168514752544) (lf 47832447000599)) (node (lf 12282405043) (lf 9298122867041077215256) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 7896125303430559924288) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 882780298318970888) (lf 8523735087) (lf 8523735087))) (node (node (lf 221203) (lf 900806791725080606) (lf 1044949475108126776) (lf 221203)) (node (lf 1405158271937331224) (lf 9298122869240100470812) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1108007568553951430) (lf 1130511268005314572) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16510681272) (lf 792710503452639244) (lf 16510681272) (lf 16510681272))))) (node (node (node (node (lf 1335429) (lf 115457101795695841518534718) (lf 936856484028383244) (lf 1335429)) (node (lf 18144022421519) (lf 900814494413422636) (lf 9076861042636729712710) (lf 18144022421519)) (node (lf 12953526425) (lf 9297942726354516951070) (lf 12953526425) (lf 12953526425)) (node (lf 778333) (lf 1130531059349127182) (lf 778333) (lf 778333))) (node (node (lf 10268778629) (lf 3375405) (lf 6493929535256949604372) (lf 10268778629)) (node (lf 127005875364007) (lf 107215269642304) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362543153) (lf 7896107278036934131756) (lf 4362543153) (lf 4362543153)) (node (lf 15101313232) (lf 138002669273124) (lf 15101313232) (lf 15101313232))) (node (node (lf 1225005489071439880) (lf 3359067) (lf 891802890870751264) (lf 1225005489071439880)) (node (lf 8707709976289488437388) (lf 8264916047727113371672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455614661) (lf 7822320306140008218676) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 138004682899566) (lf 1908841) (lf 1908841))) (node (node (lf 118209782145171) (lf 1008895936929988632) (lf 936856485638996004) (lf 118209782145171)) (node (lf 134702322573461) (lf 7527046286976412385308) (lf 134702322573461) (lf 134702322573461)) (node (lf 5704933395) (lf 963880279876485192) (lf 5704933395) (lf 5704933395)) (node (lf 16577896691) (lf 7231952413996934955016) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 6789068429939049660430) (lf 4630585349)) (node (lf 53328528793629) (lf 954858784151855150) (lf 53328528793629) (lf 53328528793629)) (node (lf 1466539) (lf 7527136360068471586846) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 1130512368053829652) (lf 2056415) (lf 2056415))) (node (node (lf 3020136461) (lf 3408183) (lf 936838892378947604) (lf 3020136461)) (node (lf 12416491657) (lf 1135019269370642508) (lf 12416491657) (lf 12416491657)) (node (lf 1614019) (lf 6715425586424339398702) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 1130511270421233712) (lf 1892515) (lf 1892515))) (node (node (lf 83418980732527781374738436) (lf 3342697) (lf 1107976775717404704) (lf 83418980732527781374738436)) (node (lf 105015240155279) (lf 810731504266543128) (lf 105015240155279) (lf 105015240155279)) (node (lf 614411) (lf 7379562420672666271798) (lf 614411) (lf 614411)) (node (lf 1941613) (lf 1130538762775740532) (lf 1941613) (lf 1941613))) (node (node (lf 18143619768329) (lf 864776894858919964) (lf 1071971071664439334) (lf 18143619768329)) (node (lf 31339772698647) (lf 7896017197248293535772) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726246480931749908) (lf 1135024762298269782) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549813) (lf 1107999866670202888) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1105927) (lf 3522833) (lf 891790796242812942) (lf 1105927)) (node (lf 303139) (lf 1135006073083625524) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 7896161313535881281566) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 1130533258909286422) (lf 6241755165) (lf 6241755165))) (node (node (lf 1171471) (lf 3506497) (lf 114359275880470) (lf 1171471)) (node (lf 11611234443) (lf 1135030264486920288) (lf 11611234443) (lf 11611234443)) (node (lf 125908377247941) (lf 7896071250339426730030) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 1044936276874952760) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108525670533) (lf 3375485) (lf 1098979471933243424) (lf 117108525670533)) (node (lf 4362477613) (lf 8265042148516679974936) (lf 4362477613) (lf 4362477613)) (node (lf 130305886871749) (lf 9298122883533751631926) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 6789068426640514777096) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 84626873552489231146975240) (lf 89620667678748) (lf 1044949474571255856) (lf 84626873552489231146975240)) (node (lf 7010591510958326464662) (lf 8265042150715703230492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 1130531058946473992) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 8707529812508821061644) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 8707691943194918322190) (lf 11208351879)) (node (lf 15369281669) (lf 918841539252813888) (lf 15369281669) (lf 15369281669)) (node (lf 4228309039) (lf 7822230229749414133804) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 138001863180320) (lf 6510338079) (lf 6510338079))) (node (node (lf 95668115988618) (lf 3490125) (lf 936849887629606934) (lf 95668115988618)) (node (lf 90673421238059478307651596) (lf 6346391613663047041048) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035945575462789314) (lf 963865986225324078) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274535) (lf 1130533261996294212) (lf 7047274535) (lf 7047274535))) (node (node (lf 84022336846697872777953286) (lf 711652308504789016) (lf 130855843250208) (lf 84022336846697872777953286)) (node (lf 16308953267) (lf 1134990677437808664) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 7896161332227578953792) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040935598) (lf 1062924286098145288) (lf 16040935598) (lf 16040935598))) (node (node (lf 1269907) (lf 954852741804097566) (lf 936857587298123844) (lf 1269907)) (node (lf 101717107974297) (lf 1134992876461064220) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553853078) (lf 1062934733606715404) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1040507) (lf 114358604791820) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1335431) (lf 1040481) (lf 8560181039900245147660) (lf 1335431)) (node (lf 86441664369572614550798350) (lf 963864889196724268) (lf 1108013065641574504) (lf 86441664369572614550798350)) (node (lf 516139) (lf 7822230222052832739358) (lf 516139) (lf 516139)) (node (lf 1007711) (lf 1130534357884059662) (lf 1007711) (lf 1007711))) (node (node (lf 900803497552822404) (lf 3506477) (lf 747678904554356756) (lf 900803497552822404)) (node (lf 12416508069) (lf 1135017068199903304) (lf 12416508069) (lf 12416508069)) (node (lf 106115691389105) (lf 7822338316140471222316) (lf 106115691389105) (lf 106115691389105)) (node (lf 827459) (lf 828753601303609382) (lf 827459) (lf 827459))) (node (node (lf 82814444134824463330082835) (lf 3490139) (lf 1071946878649925664) (lf 82814444134824463330082835)) (node (lf 25841409253391) (lf 7084333434206809341976) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614601) (lf 900818889976905780) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 1130534363923857512) (lf 15638257865) (lf 15638257865))) (node (node (lf 118209782145159) (lf 89620399243288) (lf 8707755005684329529380) (lf 118209782145159)) (node (lf 103915996881045) (lf 9297933718055750565916) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 8265096220299510841420) (lf 14295916691) (lf 14295916691)) (node (lf 16577880243) (lf 8560172030501967134728) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 6493929531958414721038) (lf 4630683653)) (node (lf 4362346527) (lf 95668451393582) (lf 4362346527) (lf 4362346527)) (node (lf 2056347) (lf 9298023791147809767454) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 1130534358286712852) (lf 1728667) (lf 1728667))) (node (node (lf 95118293049483) (lf 3277113) (lf 9076626827968315326484) (lf 95118293049483)) (node (lf 15637881009) (lf 963886874261880899) (lf 15637881009) (lf 15637881009)) (node (lf 1613893) (lf 8264952088618760306734) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1062946279485440048) (lf 1990851) (lf 1990851))) (node (node (lf 86321931657363) (lf 3482023) (lf 114361020842016) (lf 86321931657363)) (node (lf 7010555477762724118670) (lf 8264961083723387158552) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 9298023804341949300790) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 936825697433911304) (lf 8389501005) (lf 8389501005))) (node (node (lf 1677910025) (lf 918820090991370268) (lf 936849889374437424) (lf 1677910025)) (node (lf 65424633258023) (lf 7379517370382741323804) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330671253) (lf 1130480481410842632) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461493) (lf 5460875833932270125068) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4764803079) (lf 3277077) (lf 1071934784021987342) (lf 4764803079)) (node (lf 1400995) (lf 878307492667850806) (lf 1400995) (lf 1400995)) (node (lf 12685058221) (lf 9298122870339612098590) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 90170355646496) (lf 16980386013) (lf 16980386013))) (node (node (lf 3154239495) (lf 3260741) (lf 1098960780235374614) (lf 3154239495)) (node (lf 1417261) (lf 138546921832515) (lf 1417261) (lf 1417261)) (node (lf 7822338331541218279556) (lf 7822320302841473335342) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 1130534360702631992) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230220957885309074) (lf 3506557) (lf 1044942872669356064) (lf 7822230220957885309074)) (node (lf 11879702701) (lf 7896125281440327368728) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323589) (lf 1135007170112225334) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298226494919463764140) (lf 6789077433839769534472) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101715094446217) (lf 783715955963707422) (lf 8781695110963702595632) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 7896125283639350624284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038389123694614) (lf 1130537656016338952) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577896681) (lf 7305586270103599759372) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13356032135) (lf 3490079) (lf 8781532962685419290638) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 963875884313002048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341871) (lf 7084369473998944649260) (lf 8523341871) (lf 8523341871)) (node (lf 1040479) (lf 138004547862560) (lf 1040479) (lf 1040479))) (node (node (lf 2214715405) (lf 3457359) (lf 8560172038198548529174) (lf 2214715405)) (node (lf 130303739125901) (lf 7526983234382605828120) (lf 130303739125901) (lf 130303739125901)) (node (lf 1035945575395639430) (lf 7084369478396991160372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 138002669551686) (lf 6912794663) (lf 6912794663))) (node (node (lf 84023517546408279848181766) (lf 819744752580083736) (lf 1071984262045827104) (lf 84023517546408279848181766)) (node (lf 31339638579221) (lf 7084261378811794538524) (lf 31339638579221) (lf 31339638579221)) (node (lf 1504262754990112838) (lf 8265105220901695832128) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 909421) (lf 7231862342004387381256) (lf 909421) (lf 909421))) (node (node (lf 85835946946058649289785356) (lf 1008895937332641822) (lf 1044949475913433156) (lf 85835946946058649289785356)) (node (lf 12953526455) (lf 7527046288075924013086) (lf 12953526455) (lf 12953526455)) (node (lf 5839167513) (lf 1130538755796418572) (lf 5839167513) (lf 5839167513)) (node (lf 2056427) (lf 1098955282677235724) (lf 2056427) (lf 2056427)))))) (node (node (node (node (node (lf 155655) (lf 139104664527037) (lf 6789194529629104635916) (lf 155655)) (node (lf 103914386137229) (lf 89620801896478) (lf 1062963874557165638) (lf 103914386137229)) (node (lf 106115288703129) (lf 6641611579735509680158) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510256153) (lf 137998239006734) (lf 6510256153) (lf 6510256153))) (node (node (lf 1677795333) (lf 3309861) (lf 1062963870799069198) (lf 1677795333)) (node (lf 10847144912192639614982) (lf 1008911876090257472) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819292335) (lf 7379562415175108132908) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 135247849324571) (lf 14967038111) (lf 14967038111))) (node (node (lf 2214699017) (lf 3408215) (lf 1107999867609726998) (lf 2214699017)) (node (lf 103915460010125) (lf 6420241640352802766872) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047028807) (lf 7379562419573154644020) (lf 7047028807) (lf 7047028807)) (node (lf 16577847527) (lf 1130534361642156102) (lf 16577847527) (lf 16577847527))) (node (node (lf 100615985504407) (lf 900803493190197272) (lf 1108016358136594464) (lf 100615985504407)) (node (lf 64325255864341) (lf 8264852999531353325596) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556937) (lf 1135012667670364224) (lf 123709085556937) (lf 123709085556937)) (node (lf 893033) (lf 8560036922513145774088) (lf 893033) (lf 893033)))) (node (node (node (lf 1335443) (lf 8389402689) (lf 1062963870664851468) (lf 1335443)) (node (lf 855771350710796430) (lf 94568939765804) (lf 9076861061328427384936) (lf 855771350710796430)) (node (lf 1548467) (lf 7379517371482252951582) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 137998641659924) (lf 1827037) (lf 1827037))) (node (node (lf 13624254603) (lf 3506479) (lf 114359141662740) (lf 13624254603)) (node (lf 15637815463) (lf 109959619084355) (lf 15637815463) (lf 15637815463)) (node (lf 106115624304816) (lf 8265096202707324796972) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925349) (lf 1130531060959739942) (lf 1925349) (lf 1925349))) (node (node (lf 14161207443) (lf 3195235) (lf 882796790993436704) (lf 14161207443)) (node (lf 91277957943850287122169894) (lf 9297942723055982067736) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035209) (lf 9298113875234985246772) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 1130537662727225452) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551489900678) (lf 878288799225069596) (lf 1098992669294493732) (lf 7896026205551489900678)) (node (lf 9002857885867424759956) (lf 7895990175650529263644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 1135019264740130892) (lf 1744981) (lf 1744981)) (node (lf 13724904574675183108148) (lf 8707754990291166740488) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 8781325797102559870990) (lf 13221568645)) (node (lf 53328528777241) (lf 900818886352986164) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362575901) (lf 8265042151815214858270) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 1130500273559961622) (lf 6510321749) (lf 6510321749))) (node (node (lf 112711552835717) (lf 3473723) (lf 9076861015148939018260) (lf 112711552835717)) (node (lf 1044931881714614408) (lf 116559172321364) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 97926681079912863791333380) (lf 7527091332868290822190) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 1130537658700693552) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321931657349) (lf 3162487) (lf 1107982273275625504) (lf 86321931657349)) (node (lf 8781505959233624260750) (lf 7822284261949826400280) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124504285601153092) (lf 9298059833138968330294) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104127639757) (lf 7305550239107557474312) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 31337759285257) (lf 963877533110681628) (lf 8560172052492199690288) (lf 31337759285257)) (node (lf 93696104730989123407855638) (lf 7822284264148849655836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098995421161226388) (lf 1130500272620437512) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975031351) (lf 936826797213990924) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4764917767) (lf 3424537) (lf 6789149494732342476814) (lf 4764917767)) (node (lf 10773348923200854310916) (lf 1135007169977540662) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16980091037) (lf 7084333445201925619756) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 96765278027808) (lf 16980353229) (lf 16980353229))) (node (node (lf 25840603750407) (lf 3260743) (lf 7231871356900223533078) (lf 25840603750407)) (node (lf 26941055082509) (lf 6715317487938654404632) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839069255) (lf 8265060175009817395246) (lf 5839069255) (lf 5839069255)) (node (lf 16443547845) (lf 891820488761327684) (lf 16443547845) (lf 16443547845))) (node (node (lf 47830433718291) (lf 3441023) (lf 1044943972181000224) (lf 47830433718291)) (node (lf 1466419) (lf 9298113859841822457880) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 9298059838636526469184) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735087) (lf 738665108095631368) (lf 8523735087) (lf 8523735087))) (node (node (lf 101165338624136) (lf 864777994370547742) (lf 8560172056890246201400) (lf 101165338624136)) (node (lf 35737953558553) (lf 8265096193911231774748) (lf 35737953558553) (lf 35737953558553)) (node (lf 122609976533143) (lf 1130494775330652172) (lf 122609976533143) (lf 122609976533143)) (node (lf 135256306679992) (lf 9076473701182937939980) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 1106053) (lf 1139548160517701820) (lf 8707691942095406694412) (lf 1106053)) (node (lf 990895282651873420) (lf 810742501865848876) (lf 8781695123058330501190) (lf 990895282651873420)) (node (lf 12416622745) (lf 7822203200455068467230) (lf 12416622745) (lf 12416622745)) (node (lf 1549285556453179416) (lf 828740405016592398) (lf 1549285556453179416) (lf 1549285556453179416))) (node (node (lf 10268778631) (lf 3260711) (lf 8781713106670514438158) (lf 10268778631)) (node (lf 15503646887) (lf 1135014321366990912) (lf 15503646887) (lf 15503646887)) (node (lf 1581121) (lf 8265006130714777223212) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 747687708499165220) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 10035244966473235529736) (lf 3277145) (lf 792723697592205344) (lf 10035244966473235529736)) (node (lf 8707655931444491223180) (lf 7379472332187444281368) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4899512329) (lf 8265006135112823734324) (lf 4899512329) (lf 4899512329)) (node (lf 16577781927) (lf 129756331991148) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782161559) (lf 954846689523949592) (lf 936845490522554404) (lf 118209782161559)) (node (lf 93091568025198314593337364) (lf 6715389547731715719196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329734856) (lf 9298113886230101524552) (lf 123159329734856) (lf 123159329734856)) (node (lf 1657385143260479536) (lf 936845488643506184) (lf 1657385143260479536) (lf 1657385143260479536)))) (node (node (node (lf 872488965) (lf 3195139) (lf 9076861010750892507148) (lf 872488965)) (node (lf 8191210140077751713934) (lf 878307492130979886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564843) (lf 9297978755151535980574) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 1130500273425743892) (lf 1810587) (lf 1810587))) (node (node (lf 1155085) (lf 3424565) (lf 1098959680723746836) (lf 1155085)) (node (lf 12416589989) (lf 963882476215304259) (lf 12416589989) (lf 12416589989)) (node (lf 581699) (lf 9298167914032467279916) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 1130537658029604902) (lf 1925351) (lf 1925351))) (node (node (lf 46731190542357) (lf 3211625) (lf 1062940778772611104) (lf 46731190542357)) (node (lf 131403519221931) (lf 7527082313574408159256) (lf 131403519221931) (lf 131403519221931)) (node (lf 1044949476249747592) (lf 9298167918430513791028) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943819) (lf 1130538762238869612) (lf 16040943819) (lf 16040943819))) (node (node (lf 13745439023113) (lf 819744752848519196) (lf 9076680881059448520742) (lf 13745439023113)) (node (lf 1499191) (lf 7084360458003596869660) (lf 1499191) (lf 1499191)) (node (lf 5704818709) (lf 1135023662786642004) (lf 5704818709) (lf 5704818709)) (node (lf 16443662517) (lf 1044949471886901256) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074183301) (lf 3408145) (lf 792711602964267022) (lf 11074183301)) (node (lf 4362346521) (lf 963869287243235380) (lf 4362346521) (lf 4362346521)) (node (lf 4094009373) (lf 8265060166213724373022) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 1130512368188047382) (lf 8389369941) (lf 8389369941))) (node (node (lf 918828891447050372) (lf 3375425) (lf 828744798566613014) (lf 918828891447050372)) (node (lf 1400875) (lf 117658683949142) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 819750798149206062) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 1130512370469748792) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108257235077) (lf 3449251) (lf 1044936275599491104) (lf 117108257235077)) (node (lf 3288719405) (lf 864774699795087384) (lf 3288719405) (lf 3288719405)) (node (lf 12249124504285601103884) (lf 918834387998048310) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104127590573) (lf 5534689829625983565832) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2214797321) (lf 1134996726765027356) (lf 8707755012281399296048) (lf 2214797321)) (node (lf 135801968418967) (lf 864776898818342940) (lf 135801968418967) (lf 135801968418967)) (node (lf 7986667591) (lf 891797947497889800) (lf 7986667591) (lf 7986667591)) (node (lf 13798732086115580952630) (lf 5534689831825006821388) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 11208302727) (lf 3473693) (lf 8707655914397899292686) (lf 11208302727)) (node (lf 15369347237) (lf 900827140743299136) (lf 15369347237) (lf 15369347237)) (node (lf 4362592303) (lf 8264925065921484406828) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 101163324604448) (lf 6510338135) (lf 6510338135))) (node (node (lf 783713206178758790) (lf 3391821) (lf 936845489583030294) (lf 783713206178758790)) (node (lf 90671650296583557193433100) (lf 8264843990133075312664) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 118210990497927) (lf 9298113871936450363438) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 1044942876092203076) (lf 7449944167) (lf 7449944167))) (node (node (lf 47830836371475) (lf 734172511369134104) (lf 1107994367903711264) (lf 47830836371475)) (node (lf 12148170899) (lf 963853891597418520) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 8265060184905422045248) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040935654) (lf 891787497707929608) (lf 16040935654) (lf 16040935654))) (node (node (lf 221195) (lf 900827138461597726) (lf 1062963873617641528) (lf 221195)) (node (lf 1405158271937314840) (lf 963856090620674076) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 999917328870719638) (lf 1130512367516958732) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16376463544) (lf 828739301008474124) (lf 16376463544) (lf 16376463544))))) (node (node (node (node (lf 1597573) (lf 1040509) (lf 8560172032700990390284) (lf 1597573)) (node (lf 86440483642843358226989070) (lf 900827139401121836) (lf 1062977069367787624) (lf 86440483642843358226989070)) (node (lf 1515673) (lf 783713205037154334) (lf 1515673) (lf 1515673)) (node (lf 761931) (lf 1062934733740933134) (lf 761931) (lf 761931))) (node (node (lf 110511187370117) (lf 3391789) (lf 6789077440436839301140) (lf 110511187370117)) (node (lf 127005875298439) (lf 918844280247222339) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362543137) (lf 8265042159511796252716) (lf 4362543137) (lf 4362543137)) (node (lf 15101296848) (lf 1062939682415673380) (lf 15101296848) (lf 15101296848))) (node (node (lf 1225005489071423496) (lf 3391835) (lf 114360215437344) (lf 1225005489071423496)) (node (lf 1433647) (lf 9297933715856727310360) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 7896107282434980642868) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621353597059760200) (lf 138005085552756) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 100615985488007) (lf 1134996726496591896) (lf 8560172045895129923620) (lf 100615985488007)) (node (lf 101716973625493) (lf 7822194192156302082076) (lf 101716973625493) (lf 101716973625493)) (node (lf 7718232147) (lf 9298167929425630068808) (lf 7718232147) (lf 7718232147)) (node (lf 16443662547) (lf 7305739390291907379208) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 8707529813608332689422) (lf 2483134469)) (node (lf 2214846489) (lf 1008901984982138926) (lf 2214846489) (lf 2214846489)) (node (lf 2056371) (lf 7822284265248361283614) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 138002669142036) (lf 1826971) (lf 1826971))) (node (node (lf 5167620109) (lf 3424567) (lf 6789194534027151147028) (lf 5167620109)) (node (lf 15637880997) (lf 112161125810252) (lf 15637880997) (lf 15637880997)) (node (lf 1630403) (lf 7084360467899201519662) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1130512369932877872) (lf 1990891) (lf 1990891))) (node (node (lf 83418980840616371656237074) (lf 3285391) (lf 828759092217905184) (lf 83418980840616371656237074)) (node (lf 131403519221903) (lf 7084369463003828371480) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772262603) (lf 7527136373262611120182) (lf 15772262603) (lf 15772262603)) (node (lf 7315742765) (lf 630578716770140168) (lf 7315742765) (lf 7315742765))) (node (node (lf 31338296188951) (lf 878307490923020316) (lf 9076861025044543668262) (lf 31338296188951)) (node (lf 65424767508519) (lf 8264952078723155656732) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 1135030259856408672) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443547861) (lf 8707908112678497615880) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1006706695) (lf 3424531) (lf 114358739009550) (lf 1006706695)) (node (lf 319523) (lf 98966986276916) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 8265096195010743402526) (lf 12953559213) (lf 12953559213)) (node (lf 8389369885) (lf 1130534358420930582) (lf 8389369885) (lf 8389369885))) (node (node (lf 2080497675) (lf 3547567) (lf 1044917583901622294) (lf 2080497675)) (node (lf 11745452171) (lf 123156242088032) (lf 11745452171) (lf 11745452171)) (node (lf 117111747289221) (lf 8265006131814288850990) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 1130531062167699512) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136348821) (lf 3391869) (lf 1107986671322202144) (lf 117110136348821)) (node (lf 4362477613) (lf 9298059816646293913624) (lf 4362477613) (lf 4362477613)) (node (lf 112713566560397) (lf 963870384271835190) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598572) (lf 936830095480487944) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84122774184073) (lf 85770363232284) (lf 1062963873080770608) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 9298059818845317169180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 1062934733338279944) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577781943) (lf 8781316788803793485836) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 8781478919489890746382) (lf 13355835527)) (node (lf 99517413499013) (lf 954868685058244672) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309023) (lf 8264952087519248678956) (lf 4228309023) (lf 4228309023)) (node (lf 778327) (lf 138001997414432) (lf 778327) (lf 778327))) (node (node (lf 95668115988614) (lf 3539277) (lf 8707691947592964833302) (lf 95668115988614)) (node (lf 90673421238059478307602444) (lf 6420178589958019465240) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 963880284776317062) (lf 9298167915131978907694) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927719) (lf 1130534361507938372) (lf 7449927719) (lf 7449927719))) (node (node (lf 84023517438318590189256710) (lf 774708756306296856) (lf 134154378182688) (lf 84023517438318590189256710)) (node (lf 8929043885775664726162) (lf 6346391615862070296604) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898083468) (lf 8265096213702441074752) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040902830) (lf 1071931485487104008) (lf 16040902830) (lf 16040902830))) (node (node (lf 1269899) (lf 954849988058832926) (lf 8560181070686570725444) (lf 1269899)) (node (lf 12416639157) (lf 6420241643651337650206) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 1130533258238197772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007731) (lf 1044912086343483404) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1597575) (lf 1040449) (lf 8707754992490189996044) (lf 1597575)) (node (lf 86441664369572064459407374) (lf 963877534184423468) (lf 1071986467645800556) (lf 86441664369572064459407374)) (node (lf 1007679) (lf 8264952079822667284510) (lf 1007679) (lf 1007679)) (node (lf 778267) (lf 1130538755930636302) (lf 778267) (lf 778267))) (node (node (lf 1138699) (lf 3522861) (lf 792714901499150356) (lf 1138699)) (node (lf 11208532105) (lf 1135017065582231619) (lf 11208532105) (lf 11208532105)) (node (lf 106115557171377) (lf 7896125292435443646508) (lf 106115557171377) (lf 106115557171377)) (node (lf 827427) (lf 1130504672680280102) (lf 827427) (lf 827427))) (node (node (lf 10134659219) (lf 3539291) (lf 1098968476816801824) (lf 10134659219)) (node (lf 61026049810471) (lf 7379481339386699038744) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147913) (lf 7822338320538517733428) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241481) (lf 1130537662458789992) (lf 15638241481) (lf 15638241481))) (node (node (lf 6715326495144419672198) (lf 83571339976728) (lf 9076689887159191650340) (lf 6715326495144419672198)) (node (lf 134702859460757) (lf 774704906270769180) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309215443) (lf 954875279644983372) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 8707745983091911983112) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 6789077437138304417806) (lf 4630814725)) (node (lf 6509830175) (lf 107214061682734) (lf 6509830175) (lf 6509830175)) (node (lf 9224227824150015983770) (lf 864777998329970718) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 1130538756333289492) (lf 2056395) (lf 2056395))) (node (node (lf 112710479093899) (lf 3309881) (lf 7305793440084505690132) (lf 112710479093899)) (node (lf 15637815433) (lf 963886881576763476) (lf 15637815433) (lf 15637815433)) (node (lf 46734412161093) (lf 9297969756748374245422) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 1130533260654116912) (lf 1990819) (lf 1990819))) (node (node (lf 99516071190675) (lf 3424627) (lf 1044931877552914464) (lf 99516071190675)) (node (lf 8781505959783715651750) (lf 9297978751853001097240) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551710789) (lf 864791192469504054) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389500973) (lf 8707493781512778776584) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825410071) (lf 954852741669879836) (lf 8560118009296671146032) (lf 3825410071)) (node (lf 65424633258007) (lf 8264961085922410414108) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470204565) (lf 1130481580922486792) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664330421) (lf 5534662810227242549260) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1543626759) (lf 3162391) (lf 1098956382188863502) (lf 1543626759)) (node (lf 1466531) (lf 900819985864613942) (lf 1466531) (lf 1466531)) (node (lf 12685058205) (lf 963857190132301854) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 137999715434528) (lf 15101304989) (lf 15101304989))) (node (node (lf 3154370575) (lf 3293509) (lf 1107967979624333334) (lf 3154370575)) (node (lf 26941055131685) (lf 138551552360572) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412634141899923931268) (lf 7896107279136445759534) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 1098979474550980664) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822230218758660702340) (lf 3539325) (lf 1062957271447273504) (lf 7822230218758660702340)) (node (lf 106114751783085) (lf 8265060162915189489688) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724033677) (lf 7527172407557188288576) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413527748780) (lf 7305586267904576503816) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 828746454143238280) (lf 878297595452440606) (lf 8781713125362212110384) (lf 828746454143238280)) (node (lf 9076653868811560468630) (lf 8265060165114212745244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 1130538755527983112) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577896633) (lf 936831195260567564) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 7305658333200028598407) (lf 3522847) (lf 8560181040999756775438) (lf 7305658333200028598407)) (node (lf 1368103) (lf 963875879145463872) (lf 1368103) (lf 1368103)) (node (lf 8523341855) (lf 7379517379178834346028) (lf 8523341855) (lf 8523341855)) (node (lf 778271) (lf 130852286480416) (lf 778271) (lf 778271))) (node (node (lf 3288457229) (lf 3490127) (lf 936857584211116054) (lf 3288457229)) (node (lf 97318390243469) (lf 7895918115857467949080) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646665) (lf 7379517383576880857140) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 1044943975603830854) (lf 16040927463) (lf 16040927463))) (node (node (lf 87421443301523) (lf 864780748853870616) (lf 1108013059601661984) (lf 87421443301523)) (node (lf 29140480991253) (lf 7379409283991684235292) (lf 29140480991253) (lf 29140480991253)) (node (lf 1504253957554880526) (lf 9298122889031309770816) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 7449976881) (lf 7305649318299359805448) (lf 7449976881) (lf 7449976881))) (node (node (lf 85837127537679366701088780) (lf 1008913529518686238) (lf 8707908145663846449220) (lf 85837127537679366701088780)) (node (lf 12416639129) (lf 7822194193255813709854) (lf 12416639129) (lf 12416639129)) (node (lf 6510272585) (lf 698139315632504846) (lf 6510272585) (lf 6510272585)) (node (lf 2072701) (lf 1107962482066194444) (lf 2072701) (lf 2072701)))))))
set_option maxRecDepth 524288 in
private def p38339 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc438880f709fa4ab43438489045516ee25b8109020e016c02b80550b764aa489e905722564c3c38892b925594aa62dd8109020e020c042805b00ae0154954930f259a44c438492cf25b2145489352cd80aa1c4415392ad259a0f4c82c905d20c21bc496c87730a2a1ca482992e120b54c3e987904d066e44c2987c33306624172954d04f2246450c94fc33b259916ee3828109020e020c042805b00ae015400480010b7644f482b912b06620a9c956917107960a6c377914d222e44b636588338e2e24bc49888311066220c45e826707da0b7424783648b77041c02d805700aa16ec94f912d25520a9c9669058a25b4bac89652a986620a9c82c529f8b7612dc38281070106021402d805700aa4aa494f904d259e03dc893851509ee066c0c48b38a53f0154388929f259b4ab438884b7257303dc0cd84fca55316ec08481070106021402d8057259a0cc43888055253f4b6428a905325520a6c82545bb896e04240838083010a016c02e805522461c4497584fd25b244fc2e585150dde44e495492e3253e443c2d385ad213e451408f804f0742057c987818f257116de2db85bb0c854c862d384e0905b22e445e882d1066251c498931f8f9a1a6c38b52e380160004971531d86ea10fa98dc7bb0fd54c661b683d6a62f01440af531580a216fc0af5313a5e222ea988c02103414c1e4a8892ca5db20cc487860e90b7001c000885b07d54b760f892dca58f047c0d24e61926e22f2382c109020e016402d805700aa0ebc3828e612076432c866833125591c161d78109020e021402d805d00ae0154004800122ca415489d91290662096c14c86a50d5e1bb43858705053645ac8b391150d964aa438b92c7125e20c4441826705ba0bb498391689cc304240838083010a016c02b8055096e4c448958e61209a448c731931301ee03cc111801101564b3c893851525b213dc35285e109be156c32152cf80aa4bac89684b7259e44c438484fd0bd64bb43789134a6274c4402d810700aa44ac02b904d25d644b408491230106021419b9131259b4b3c966851525fe1dec89752cf80aa4bac89686ef096e4bb427e86a50d5e1c3489a92cf0a7a1514954912f221a0c043ac52ed80aa4bac89686c90b9617ac9769134a6230ebc084810700ae01549569311227a0cc482b531180aa0ebc95687110212041c02d805726224b3428a92d8a6230ebc02a92ad020e021402b930f06660cc4153829b20ba4164954904aa61f1c4425b8109020e020c042805700aa413c19d92eb09fa450c89f85cb0bd61b24377914725db4b3c29e92ed0e2d4c3630886890b154c2e25a825900a600aa984c5990c854c1e2ae875890b704e442d88baa60b169c30753038a2e4ba2980c6e30ace138a97fc55d0b114bf697c871690b7254c42d52fb8bc2190a97cd2f1125d4bde375805309bd4bd649088dea53f16bc0038001253d4bce48692f192a6220a977c5cb0c1d4bb649888330b16243c3448610a5d7146c974c70325b14b9e090843ea5cb013c1d0815ea5531bbc364800900024aa438b80b9111324d41338837906e2222056c1f701594b8e36487172526132294fc60f253e24344a980b710b604d294ec60f253a1322970c545252d4b7e49b890ea5bb190c2158210a5b712dc27b52d9896e13e2964c4b725914b5e136802aa5ab10a41a152d38afe4b4641d887aa59f1bc494b52cda0a644e41989126a59723e44aa52c98e2213e2963d159255a449a962c25b05314b0e08f819ea583161c34752398cbe48e295fc46304194af60aa92bb828a00aa0a7c141029e00aa95cd13b255a448a106c66504194ade33085c2a56b1c34959c4b709f94ac625b871109f94abe0f892a4a55b096c3888298a557116c25352a98dde4a5a951c1f1254523e64b188f890bb24dc42e52a78cb615ba484c7f9101d23f64a988da907720ec47e489792b2225a41cc83912114a3e0f8928ea54b19a4951c459041d4a8646f8921110d4a7e0058001098a183c94ec8db12a6243291dc66924754a6e457894f10d94a3e335928ea533104c39187eca52f002c00086c9098e4a5638b929391b6254c497529183e607dc078528f88ce083a946c2d3067d4a2e169875104de0c32944c6b10d6e1dba943c6a50d4e1dba4aec87112b94a1623f8c26927720ec49d52838466312a940c457094149fe20884a0a4fb097412f843ea4f70b4c188527981aa0d1a93bc7f908ca1d4c408527590762144089486b91a2214e4ac886a907b20f4429527384d611741855271824e08aa937c8d1115b2564456526d897212ec321526b86d20e3a934c07b09f1499e39f82f4a4cb0db4931c2d308ba10fa930c1e90cae080292fc45f029248c292ec24f04922baa92dc20f0416117c0af525983e6061c11552578dce138292ac8810eef254444547758eea1abc3bb48a98ed2417207ac0f5003203da41fc83f1151249641689250d45494e047925183160792927c32912d2229649e88a49143258c450524d823e00aa925c1f3045949262cc85c492af25644ab524780d603c2922c8cf10eb258c43a524392d621f6491887c92c3258c4b05241884e0f5a91fc405247b1154250523b83e2032491cc463041d21c641e8870a46f07a405a8203246b044c919c86b12b2213a106c1f102960832918c1f1041948be0f5867508e2086a916c09b03cd) (ReplayFast.packedGroup 6 0x4e743b48b24a73b093c6be85fd1aed4e6e05180f2a717028c077537985f2149425a80930132026c9bc86e30ad6138c06780d30cca008c05184b527164e5c1159392a72b028c067539383e6089c116868724fa12d4918811f0056069405f80a508024e8421f83cf0fd54de625a84a7101e4e5c4ca81f126f24e46113822d0c4e1a1c918811f0056069405f840127421fba9bcc4b5094e203c9cb89950456028c06784ab26ef4ddc954422b83e218b431a9231045608b408f80a300554dde1298251267320745a745bb81964b3401081f70b75168e58a823718010be62d1836308ae0be4992c485271549c60f992710c8542e60a2939a85f34de42d1845706c6026404d92cd05f248ec0f884b50412083c2de930109c61bac18a42f98132168c22b809b26f24b3491d93a105f2149404990b9017a4c941b1809326724ddc077532588ae0d8c99284130fd612841628481271f096c9c3c70f05314de62918694a6ef120c38282a9067d4c962419324a577476408290888b47148c34a85190a4a12d404980990136203c9cb81f12476118c2d18627271e4c0427186eb25760c4c9c8842f04594aee04c84b50136203c91d80930a4a14642d1938f09c61bac980862708c607c49cb80bd25760c3421782d327294aee25a809b132a024c04c880f017a00ac29285190b4648ec9c784e30d4a1aa43138463274207c49cb835d01e608b4114848903264aea2d1c80f08c648ec9d081f1132a4e5c25a820f246202f401585a3028a047c09184e30d4a4de411585ef26ed4de64078463246226540f8820f017a00ac08f939726f210bc16993a6a6f3203c9cb8687132a4de49bbc48925771f6c3f242f98a4612d4049809901360be435d86a726ee4e1c40781f12476118c2718665041e48c405e92baa70f12d4895868f270e18dc91d8463247202f491892bb09c544ae25a912aa6ef0be4394873106c6115c18682b5095144ae32c865b09c542e605e939c85f3148c049809901364e7c17c869786c60eae20984a885f31a5425a880f272e26540f8923b08c64e849d48435085e0b549bb82d30d2e4e74313938f0cd608b411593012722047c17c83ab275a42e4127912aa1732d2c6878cd71aee4e4c85c53ad84a609449d5c82316994ea6231923b0e0e12d49d4938f2602138c375830d06ba1dc29d4c707096a4de42458778932b2654129825112fd2656542824f13291a5e217842908720b549bb82d30d2e203c9cb9231023e4e9e0798226a73f148c34a85250132026c94c880f2476118c9d087e4a6f307c4231820f017a48c40159379023e10fc31a822aa59b4b349cf4697885210bc1b184a68d2b1a5c313869492db25b4465c42311ae232a9d2c5a10d0e17b29d1c3c712ce22de4a788b6a1730d4c09890b88b4712d435485a309c619940a285c4a74312d437384e30cca16fc918539fa73e2bbc1198b00a73f08dc1218b86a73b1bac25a923b09c64e649cdc66524614e6625a86eb261605142715397a72e4e64129823f15f14e669cb8b01047a2d2a9cbc23704a2093c61d539581e608b29c9c251049e35dc68787a31b054e463178627062610bc9bb93390456047c104538f8cca1964407538d83e2083a9c5c41309414e262418770a70f2df49c1880f901e094c9c2c25104962ba29c1c6850d1d2df65be824f047a09245704b7d96fa2ba41198af896fb08dc1218b7ca703041407e900aa6ff028c066537d83ee07c4066494392a6250a9bdc0a301e14de605e9231024200aa9bbc25d05aa00aa9bac3b7050d4dce24184a0a6e30c5c3b9536f803a1b029b6c4af00d213aa4a2c885126e25129b5c36d087d4da612d870b0d814d9e3bb8840a6cb0ad4185536391064d864a98842a6bf1ddc496535d91c62544420535b803600840784905929e24129acc04709c14d5e36087fb0f36190a9aac05109c14d4e006888112a220aa9a8c4ad098d4d3e4a888e2a69b0954133534b821640929a4c06d01394d1e083810d201507060e081b5039a425a9a2c7fb0f2e190a9a1c3830d9600ec13453418d92143438b533f84ae01941da8285267b0fac99dc88b12a222e299cc2d3015203ba99bcff501fe415a3dfc7bf10194cd608f815aa66714cc3248548a6630624343822e81a3034400880d2a65f08fc089525989124962996c661099a15ba995c1eb08ee05a410d532983d611ec074821ca64f07cc115532585a60d7c1a1454b8a96185c2a753238ff2198c3d98810a61f1214970c81718c54b3e128824b10462bc2966c251049608fc57052b996e2205c5b952a9a502361494ec8171b054a0640f912d904a36da895cb71104a2d2a407c80f15de09245a5480f8486093c5e544ab8cce203a0b1c7f9101a203c3ca86e10d8105760ae801302c512a625584250951219e2d08029003617c42f7870d09f120c6421882f801a20c4417472f8e5e14ea2a9c0a70aa6033a042c07b01091c161af92808b770694051822681ef253c433400b8016000494e4085896e17ac38684fc81071b7426d400980b2016c02e8057010a020c08381090e0a03dc82a90d3227644a419885bb0dda0022419c6cb04cd002615391670012000414d82a3222a44b48a545bb80aa0a9c8b3825b00120004151829922960a6c1e9911522de1b2c378883281ef0424083805900b6015c02a84b70b76390481d90cb219a)) (q (ReplayFast.packedGroup 6 0x210c4248953119a236c48992ee8df312bc9e785cf0df2239447489531242249c448894b0f92204c8d286ff054e462c12b82850d460c5c3928770a837016c9bac2a723154d5612b9374a5df4bbc9d99354a7df0edc1da93ef23514f4ea0293bf282e1c8c9cd836127a55066109937aa82f400c0839116a82b1c0c25b803527d1504e2d085f0a823095c423892111220a14a07c31701e54c4698880f0a81b12bc1e1939328174f7c9e5d3cb11d1502625b86d9009a145ca03c56b09bd50168c7810d222d0bee0e793d081530cb417d80a905b5500e40e87c8a803155432153ff80ba4f3a9fec5cb09f94fee466894ca7f3254c49386a2a6b324844a5494792a2251a9aac6dd23294bbe38192ef0a2e4654256803526b14bbe25b84fb26aa4bba9ead3d50c214d562d39354a7ef0fb424b9116a7eb095c02d93758df64dd29f9c7290eb14fc6256803509914b1e0ec92c6a7bb4f741f653ef8bd6438a9aac5ad0b6246549aa90b4a7db214c43b53eb85b210fa9f4d1950a2e13e29b0d36111b51f3e10381608f971f3c35087caa7cf00d49d953e5a0c64f8e10a9116a7c346942bd9062a7bf095c37e8286a7bb124c88b53db839a445a9ecc31905094f5e18b80f8a7ab1a2c88b53d3a22e1a5434584971ac94f463458610a79f12bc37c85cf09d5402e12b900aa79b24cc38b52098736057a0dbc257036e0ed40ba9209050d4f2e4908890a7931e1c8d153c7860a033c29e856b232a00d426353c3801e006436293c2a78b4f0438b93c3a3461b2418291950ad6033a9e0c6c50e2d4efe8318101222d4ef638387db0d6e1de29ddd34f12594ee61e691a88607073c88b4221806242d408f8035232a12d49d0802d1d2a3a4c0868101231e418c051802b04be0974181843f04420cd49c543038606081c17c53b786360a129dac2570dea1a8a9d9c4ad0da64d662d684c88beb12dc28c93588be717cc31885f4a76301f496453af8b3217c29d6c7950dce1b029d4c5af0991495e25a9256a74f01640bd800301194d2e1e1934aa74300cc0179002a73f12bc2758177240e239a9cec1bd0ba22d4a9c9c6f90bb613aa9c8c73100ba4e06499808d26f3248442343dd8e1a01c427d43db87b610b41ee537780824e529b3c05f042a05da9a1c25526854d2e12b9220a61f0c5c3ba52cf8026003c0cf52bb801e0682952c257050a4d9c04652218dea0194143521b896e13d20d8c257023606c41da828702f648264479207926e21821d6c07709f10ea61d68427075147c632c91ed8d061a3a8dac1890d0e17c28d8c14b0cca17120d3c1d3039242820d1c1a70036068a882cf511ef20e247b35087a10e42840df9092a10f072c0d990ce8ebf047c0ac475b8cb21a3a353c75f0d4e1d6a4cac95b113724f444d40d38136148c0698695132a116c22c9086913f235c44f5087a59e4ae4121901b97e6205c5f84995901e119c9bb47318de61c5a2ddc2d1065115a6375827c8a9f16e432144cf8e521dc217cc0a3019508ae244848b0531034e291869501a5089624383d4841f047c0d040d385f214642928523096a024c04c809b0102089415d82b1054a083c11580d30196203c96684cf0aae15ac01181f7014602941b08485044e08b431a8687087e16ec3ba83cf06ea1ccc38986c08457083c25a84ff03e2153c398836109162654115939103e212d4051832d019e00ac21f8569024248c2398c20f27361cc2805c88b01c60a12802c3e316952bd6477895911f51cc60f88365090a08b431386352725153e1a484bd272e0d84398854f272e10cc2b584ab15ea4ae4768c23f16bf20745824af5846e09449878c608e634e2c25e854f0ad21cc4918454f9da202bc805854f047e037c2d18b5f02221d0442a854b11ae23da2a7d00b15fa2c0457a86490e8240142a7500b846e094462785a30e82152c802c8ef12b2213c07181109da33b4411b825118253b46592823f15ed384e071876921111cc60f884b50ad602fc768877503a21cc470990050ef615ec90250058af6481a709d1b5241248648d28f150dea01a4365927d0e2e00ac4968119023e2544882885f0ba20ed40bd4731a10e4214709877b24fa4224398802a9da33b448f691ef24fa1dec01591f10e63048421f873105b5083e27f9005259a07c4107500589fe07cc107880f1fbf1214252488981722f7a441c8cd1269083e25a8209041e1994335866926024e8427186c31106486c81291a123da485c13393131111220e8058717125a254444588e31106400c80d900d200a09542578069050e13ac1d783b50b964b1c7ef4883926224dc45e8883244222248f7500b8de61bd48d84883925e24c44a98937110622f413391911112469a133c255006e0bb4133488983a2402c05c8b5f16c222245ad500b962a2c4458b888984a61e8c1f742258a32149429184b50132026c27f8225201607cc952820f0cca19a444452a5a64a203a8ebc11f02bd402e25a9397259a07c4952820f0cca222698084e30d861bac95d900b23ae47548e5918f0de61c5c12a82ed006e222295dc10b26961e24813506da7023f1c085906c844b0be429180930132026c9bc83ab101e08943359376844b203c2199231044a02fc9d0880d26ed08969cb848b132a10cc21884b5019e00ac26685570246190c34382250eea4aec9ce825304a22c743b68b4ea73b) (q (ReplayFast.packedGroup 6 0x3a4c2d3885b070e16dc8d353e1a68a190c09385a48d3b0bec38a869d05910ee62e983b8a78f4e84441918f1f02445c0809063275b0cc49cd469d8d3a4ac603e92b08b7b048c321454f8b7a153a990c2fb0e2e4f0436391a3234e4eb4432c72927c11a767c0919103a60bec38a91990a5e017434e90e3264246a4432918b286608860469117044204040399062a643017417d86f303a64f3c2e788e911c62a6c49089511266210448587172682023430786c3232a00b49904865a332220ca18918e8d3b3e048cc805d05f61c5429781d31106463ca0c85d1231650d49e38cde87730ee40dd8865119a1a72432c6f110c950f612b8323050950ee25684c8a8731c249f0543784ae0a1a3e4c2570dea1f22054c72d015150d618b82fb0de612bc7c0805d09d6238c4a8884111ca254c46d808d005a000c9d0939f0d9b4f0c10980df0d9950ce12b82fb0de6212442388cd124224d44488285062e4f048d18769234a1c1c2675431a78e4f229f0c78123494f2603c825b07a64e1a9e3c33106664f829e1c883231e3e0417d801927864f1c9e4531f8dea095c1438893119a219649a894d263d1a764248865274d05ee02c942f0d3a05ea98ad3410e2e465436391a707364c52a17c031285b0724046542b8ba213aa9dbc257276d50a637a93d8a4d3029c32151a180ee4aca460c6c70e61220e3c682fa8bd34a4c39844f59106212217dc5e905f613fc8d08703096e49a427a91a10fc6469c3f091a90f22230437d825700ca174c1e187cd129224dc447828682f7046c0d9817aa84f224c35188cd1255509627f92d8a4d349a48715423896e01ec2f584fa918346842f48703096e0bec27f88c12315508603281b0a6774cec1f653e38e06177e25b85de89eb17a48d0870305f613fc25b84f50bbf01c427c44f5a7c6462c8c885e91f02508403d90e3076a06ec27a85df23514fde2df84e08bbf016c9aa888b12a222e49fb44f5a84200740078f81234217a438184b705f613fc74a8e930a1e465436e84e109be198427a85df0bca1f4432185370d8113d62f484b723420bec27f84f49297016c37d894aa84317a417d84ff25d246829f1d1a10bd21c0c25b82fb09fe230603e84f8917f248445f45e9a34223047c085e9058246422f4c8c11f0246842f482bf231d23068cc850905f517a62f4806f231601b487188c123314f760e38387277d17a68cc82fb234217a428482c11f0117a68cc82fb234214247c082bf23421c6c8c782fb0a02465425a91a10dba13fc2848f81008e13848c882ad231601a437e85e92352173c1db93551126222c4668951129a22e43e68791234e16fc85a849503960fb22f4d19123420bec28091950dba13fc25a85091f02011c26f84e1231e0ab48c588c121c619843ee93dd0b7214247c08501232a075c08f918f092a3a5474993e3075e06942f486430a6e15543b791a30efe46929f1c06927be222c4a888b927aa0fb29eed18f232212548d390b50b8a0ea41c386310d1a445c254868b1a1d4efe1db933d26a94bbe01080f8918301a41da81bf2812222c4a888b927b921864b188c108451a76430893710890bee34e82fb00e23e0403b93be89eb1c0c27a42fb8d3a01548d0919927c60bec036806f21c6462c37e87e10fc646a48d385d1279e1e441e192ee85f7468434e93e323323e043f091a927fe173c471895112160bec88b541d839216c430753d984ae4f629f1d199095e01548c8941d00da01bc03590e32316418c1da86fd037e174427588e7126e21849f1817ca83b46448cc80551f0250748c5941921c6507e03993bea8331744a0c541d9f0201d49df541b8db24fcaa0cc4af0dfa4f4ca04c3b527bd1a768d0869d1f024feca04541780860272a04c69d1f0246841609409057e463ca0894158e460272a08c0412817400c0859116a813466404d9408a7a312bc9e884eaa813502487181d723220ab48c5900b281646a20bad41902e94fee25b87030a3e13e24a5d3550f221f349fd88928b931f641ed45c78b8e18a42e449118b5e00f4307890d1222254c49088db1296132434d87cca01701a4805540ba22e42d48c887dd0d2a469c1d4868b070e34629e8c8e312a2242c9e847258e4a13aaa04c2ad23164644a03c3b50dfa019c25785d1281613aaa02d0b5038a445a9f4c1b9222d4ee62e585cf277206929edc4b509c14f560e89116a7a74f2c27546f98cca082a366d38b20c51a7e214833c8d3b468437c869d096e1c0c34f93db23221f8c8d386d327d11a7e34e86f90d3e1f8c8d386cd0da6468c8ca94092006042415e918e8d3f464488b869d282a1c0c25b86f90d3e1a64086918f28360a9c8c5808d108e24844489355050e46a49f787dd09f6469c28b86d32329249e34f86990f930ed4143469d8606466402e869d0fc21f248d4469da3321a7480193a127a51a768c8919900ba1be434e90e3222e043411089268d3b1b0c34e86990ba24d6427591a911c61f744a891a712161b34369860f234646542d384b5009a15ac27153d38212249e493918ea6eb12d40269406a6b31a7434d86990bb64e4c1dc92ef91d24d643e649278df21a644939374a0174f3c9e59354924f0174046884112a2402c83194110146505a3e4d3cf0b9e1c96471895112164f5237cd40528364f4c8c887e10fc646a48d387910df246641819415011a) (ReplayFast.packedGroup 6 0xf748d453598f020bea990d3fd0c1d4c5601e83b8a60f0564980c0210195499603891a38e124b627c0c0712591240e3948754836306c4a0280051f02438c17d81b103563a4c021811f12061b0c36386c50d92469c8d191950b7e12d40ad84e3260215ac92d49039f02438c08f800500da0bec8cc8507120606c40d588838de6220c98387309f034fa40d84e958dc64dd24a6c48724c9242e49188c89207462ca1581b111c74f548c848658e161dba423c37902bd1c964668892836300140d88725222e46640eb90e30ba20bec28386f327a11c9617d91990a0e1bcc257884721c617443924847908e0bec8cc8507000a06c437984af00da047c9dc8724908f211c17d91990a0e1bcc257919110ca438c2e893d30f9121968cc82fb0a0e211c00281b100861bcc749806d023e240c8c7888312a224b49a0873111824f048ca86c3234e468c25a88650b7e4c0492d93349107095c257888b11c6220c143490385f6211c13f871506920b12441c4eb10bf0ebc2e581a4908f00148c582a9000a46640d89191108e438c44182fb0de612bc28385d109d623a4490893304b6217c3c193410e6200a48d2919526b21c2c99091a8908f00148cc811f108e23a4490893310be220e152918e90bf0bec28386f326821cc446093c10f06465436191a72346469425a85bf0e524c5c3d79368908f001403782fb0a0e1bcc25784eb279e172c8d483d30349131e01c80b9098d06c60d886cd800a220c15d918e836306c48cc44e1891e0fba0d8c1b1222e0bec8c88507216a48b427091a711820e1c2d88931126e22f448783ef04a6184a270d117000a0bec37990b50a0e1f2c8ca8047096a1b9c27085a7108e4dd48d186cd2781211e88b90b51d26400c37c81fb0d2a1a2c5ea46cd85f6141c4988937121e217a0d8d191216a0bec379829923161b3487185d103611b3617d86f3216a141c8c8829923161f2c8ca900b2352445c4238951121624b438b86c30d9a169c42fc68b0c251b360028047096a1b342704847800a01b412b82fb0de612bc44588e3050e0a1427583af062e172c0d28021108e03cc83148478af64ef48d247cb807a4d0494983b88d9b445c069800485330a64002469d8f1a463a308d35506074d7c38b4299854a220c8c7422185124e6a0bdc8cd0eca25343e540059f020bec289800482ef256448140059f024c548c5805b05f64c548c586f5053212dc34e8f810c2242d400290e30bc2179c0bb91951d2a24cc4908847060608820bbc2fb06064e02002cf8102f64c548c582fb0dea220c8c781bd27024654002871727821b0c36391a3234e21949d093870119001630890b505f63e0434e931523161bd40de9381232a014412b85cb125e24b4499895312a2248446d885f1116211c142808d062e001400193a10d9a05da308cf810d3a0a6498a918b05f61bd42e581c9285e21244668913126a253430887170d364e7487185eb280646a29cecf810d3a05ec98a918b05f650bc42488cd0b96244ca0e91a7270f211c490889126961f7c8d45315a85605ea1dcc4ad0d924ea214cc69d0b963e0417d8715233214bc25786f300ba13ac47488e3124225444998841118250bc8d390b50e624d043619195096a01449fb417b8d3a220c8c78f8123224c540bd805500b6016402b918b21c6418c12d871106620a640cd80092716400a0bdd191262a12dc7c081d305f61a740bd83b90bc217ac2f391a90de24e048ca8e951266248442382209d2b014417d8e951d261c5c9e086c30d8e468c8d385bf09c64c04a0043b9a3224c5417d8715077201f416443b985f6464498a8f8121c60ee48d493870e1a12dc0e98883231e4e749e186ef0dea46948c583330ee94f0e17d9381264246529cec2fb1f02438c0e9892d12662544490888b108e1f2404693c723154e1e17d8715263f096c164417ba3224c547c081d305f61a742e590b5285e21244668913126a2534308817b0bd646a437887170d36500a0bdc69d0b963e048c881d305f642d4a17884112a2217c423892111224c54441918f21c60ee43e4817b023646a48c583af02ee096c03e938706624f9298acf8103a60bec34e85cb0e2a466429784af0de60174275938111d2238c8ca892112a224cc42087172782023436191a326ea4e8234ec883231e3e0417d869d263e4e748d486f12786076408f941f00f60a8c963918b075e095c02d82871126233449a9314a83f4f0c17d939d23521bc498f869d1f021c548cc852f00ba4f3c2e788e9153624842008933258e4d0438b88c1001e465436193f7234d4f0e98f8f81273a46a485a93c3233201ec25b93c585f650e427e486585f60c142b588650eb14f0e02e93cf26ba50ba9ced31f0d3a3e041e6939d216a507c963539d8d3a220c8c78f8105f61f7c15191a723161b1c37a84f580b61c5c27a942ea63f3e0417d90e300b250c48c5939d2352174c1e1931ea73b438c9ce8f81037a1a7402c9431231650cc04693a1005a001417d86f527024654441918f0e1a4f14497895311b64f0c17d90e3273a1c34a18918b0dea3e0402c81bd2702465425a84fca78b12d417d93c500464c829cec69d1f020bec38a91990a5e105c9ce543385f61bd44248847119a248449a88910e2e4d2c36391a90fbe469aa18c69d2857220c151918ea83312bca155381806a4e049a0485b9d2a)))) (q (q (ReplayFast.packedGroup 6 0x400e2e890c89d2716fc92b496380e24b6a4acc071124514e629c80ac92a720b44484557814e155c397495180c250a24a7c6f50509252e9e5880c9293490425147958fde1e543f649418dc6137a49fc6f309f924f6342924a926f197c10549358c621712495c8eb0e4a0a12494c23317a9249e38884fa92471c0c27d431580be0c52490d26d27c1247e033939e836f1bd40db491b80b64a9248cc50b2721245e0f8925a922b113c91b44c7895a131a308c6f50c21244602d93be921f014c9cc490d88a2499a069c4b501a523fe28388c091eb0edc4a548f380b64f72477c05b27b123a6032892691c701a4a0648df895e4e4a46dc069281120ce12a88328f7f1fe43df420183d2080210bc1eb042d08760f5821c900b1fcc402426584aa0992134c25504d1080e0f48202840b07a410241fd83d207f20ffc1e903fd130e25684c2898b12b426244cb895a132a10fc1eb043d086e0f5821a843307ac10c428184ae0a02275c4af09d50a1612b82848507095c14148158fea205246bc35d251523362869314823b235c08e487f91ae21fa439c8d710e5215646b88549193248c47f48c7924623d2424c8cd109120b6490882c918b248447440a1927a0282461c93d11e5214649e88509127253c449482b929e20aa457c94f115d21664ac8858906b256441a48bf92b223ba42dc96310b522ce4b188b2917b24dc4a4400d92a200323c9c9410f25224e49f87928d4724ac3514625923e1892445c9190c49218e48d862490b724543124859922e1892211c8c90845215e46284229097231c21148359186108a08ec859023920ae42b811c8143212c050400d90560032416c83500191be60f886f890231c2490d480d80d24f7a1eec4b707b9202e28493fe875b12dc1d6456984b215a2133c6d104cd20260f993308e5f12e439744ab8ff212aa3e5c67f26511c162418704810712d404147c583e248e2094c1f502511e7e3fd879e85b7097416d453b897214ea120c241245d08260f88208841707c4105421183e2084213ec25904f9137625a84dc89c712d427147338ffa1cca3b1c7f910191a763fc880a8bcf1fe440444fb896e13ea1bbc25f06ed169625d85a4845307cc114422f83e608ba113c1f3044d13e63fc881089bf12d426f44db896a136a17dc70d284502a612e80a8853301f495641b1896a4bda0bdc66724ed034e2af84de801710d421783d6800b034c002800b233206c4034918b054a463c0bd829900da504404e40d38016001417d87150a52034c88b44f78b3217b20bdc005053201b400591990362018c831806923160bec0eb90b50de6141c3e59195008e0a948c784b504b6502c0bd80a3099305fc015417b800a0a6400591990362018c831806d26f6502a005c00b000a05ec15488e284570de43af417b85f600140bd8519232a13fc8c586f504ae002c0d5829900da1f2c9a090b5125e24b44a9895111b6222c11591910992000414283170576463c18c9063200603ca115d3d5001505ee00584b7000a0a6403684f90e1246949ea84f72321002e0058005053201b4964800b096e001414c806d09f21c240bd9191000a08ac8d244f7800a08ae17d82bb0f06463a0bdc2990016001403682fb23161bd434e817b2316002c25b8005053201b427b93ef05f608ac14c800503ae42d400584b700da13dc0c184f90d4a1ad42f380470bea137c015853910b505ee8c5800b096e001414c806d09ee4fbc27c8709234a172c04291a926aa05ec449469d813a011c0219195216a13f628687ca84574654286869c8017001414c800b23160aa48c8876303ae047c021871104560bec28c91950d9213fc25b806d010a13f48d485cb0de21c5c416893107d624dc1bc890f260a057a3b1c0050016462c38882fb0a32465427f84b7053201b485a85af262a236c4a9890d26410a1e3ca87da80170bec37a822b000a14648ca86c909fe0a6434e808523520a1c021811f0ec61f142e5800b0b4e16b40af91a706f20e6c8c8882d07d51f1614c811f000a010c11582fb0a32465436484ff00da069438b92e31262169c49b815f117a0de41f983eb23211d8e17d860f8d9208b2264c299023e001402182fb0d9212b42644287853202148d482fb0dea08ac0028519232a12b427f84b700da42d448885cb278908b637a825706060a1a115c2fb000a14648ca84ff096e0a640368e93075e183c8c5825b0e224ab404d8099010a13f48d485e70de21f2c85a811f258600ac11580eb04591b3608f92088c1f13fc0028519232a0bec14c808523521a741db91910dea0ebc364806d0d9a42d4021811f258e172c38b8931126e243c30785a70b5a24d2366c299010a46a427f80050a32465417d86c9095a12dc03685af262a237c46d892112a624a4486860f0b961f1427e93b50e121d8c8d2469d85f61bd414c800503ae1f2c85a429985f6001414c82a50d390c5610a849302fa0fb445f8862861f0c3c214831485331b3414c5003800a010c17d86c9095a008405190030072132626493b30b4e24d690491a6923b01c4959490b8c4a108c485891c877314341dc4913896e172c27b4299a1c6462c032829909fe462c0028065036201c49ac91a323490a6687181b1096e001417d9191037e0a648c582570dea0ed49108893119a244c49a93410e2e465436185190bea169c30785cb0ba6) (ReplayFast.packedGroup 6 0x27413481d70076431a976c03f2876169c2d790c703ae057a933c06d0a4a027416081d7123f47cc1c190c68f9346ac03686f30a0e1b2c3e4926723e61c5c49788fd25e24d0c86381d7023e0274423891f24051f2600691e1005a011c02180412406431c81785af05ce1f22933c1db0d9601b404e82a9236e01a428386f300da247c4419203023e4e4a8d3c175242a017c15c9227234e0a7c8db51a7808a141c0368069234e431c0eb811f013a220c48f86c92405469e02286f3001a478427e92030dd6247c7c0d1852446358e069810b205d247e29192228f9314349c3417580be4e04036800d23c205d40db9226862b0e0c9a181dda6260fba0bac06d25d1017e3e4921500e2017c37692d90f924e7202fc7c9242a017c2e5938112c5017e3e4921500e2442c0ba909100be4bb48178041001a478448f91b706320a144479207270202740d59267035600348f081dd23e646141da8314923f1f2490a93810f923e0490a47c9a21605d4848805f25da40bc2e887c9123e46dc1569227053e1bcc28391ab09d61b2c8d3491f8ba2017c020800d23c20c6437e891f244e358c475872527b1499e8c29267218d358e2e884eb0a0224ae91192030dba034a48fc6fd0a0e24ac27547c989fe442c2e8909100be088491386f309d6231449992230a464d0490142218a4e488a0bad2ed205e442c0ba91ab044213fc3e491b7055a489c3659381242a019c2e886f3234e13aa3e4c4ff273a0194051806b0ba21bf427588eb0e4a4d62110d10b25da40bc0358041001a478404e81ab044247cc15482c1082207748db9227230a431c37a811b036e48542f985070ba2358c11e891e836f1e0c0db422180d6442c0ba80a30f9222e43bb92f90442489c15691b700ca503c140422187c201ac00691e10e2a0b141109330a5f301ac00691e1075e0ed48db82ad258a4be491347c98f920ebc9da83b5244e0ab48db53b587c201ac00691e10e2a0b14998d2c525f11f26006933123c105d6051806b056a0a7c15c91f3236e489c0df80650dea1f241da888f0eee481c496934124064c2c08c8174a6634cc42499184a70f1b5c9a692a128754be63c19228a5db00348f0810b230904d616091f2801b003409a4063a642174497688e6801b003403190c7057e0aec158922723e646ac37a934325f24e1a9ccc6f525fb4d0c36592fc842b034c817400d89fe0034848806100c6431c15f92270a0e1bd490a807105760ac48f991ab268622043bb8285064606de8d1922880c7010c0069091036e442c03681d7023e085490a8063013a13fc15f82a50562489c8db91ab0d96220a10ac06d04294c369788268842b4e0404e41b7a30a4ee40db92150ba205942f99223001a424410a81b90a0e1bcc990891f11ca239c00188fd25be4e6429192030d924d4429e930ca7333114113848b01c6337a0dbd223001a424410a805f0086147415f82a505760ac491391b723e646ac3e483b5036e1b2c4468003045a4bc4286826924060e14749922aa5f701c49fd400d857e489c97d92030a1a4ed497d9203056246ac15f9227273240bc01b86cb057647cc00680432446431c9a1888725ea4d449dfc53d0b114ed697d920309fe026400652fb856246ac15f92270d964ed415d91f3054a46dc03592fb09fe026c28c9215270e01a4116892d076a4d9c885802111054bee02382b123560afc9139399205e00dc36582bb23e60a948db806b013a4bec8638e9303ae48ac885838500ca09a492a87c8a5f70aec8f982bf244e01ac15291b7008e02740d582b123564ed47978f2b07064d0c44292f11cc224bc1f59387076a141c8859223242a16242c692db0ab6154434192fa801b00349dcc2bf244d4ed637a8135854a46da006c00d273240bc01c93b9035604649da90c7119a16bc46e885d026a07ec8c253b5a77207748f982a5276a46da9dcc06b013a0afc1529227236e003437a8021270e24b49b3939da7024852006d223273240bc15282bb056246ac01b86cb236e47cc03593b90a3a026c90a8069273a0034441910aa7731b2c37a809d276a431c97e9342a76b075c885806527530ed430753a18292117c9cfc66924614e7636491a4a73301ac05193910f0248a29c9c4fd218d4e4619b80f2a70f0ac48d586cb0e2d4e0628e9222a6eb0cdc9cd4847807e50ec13485a7108d22d6421884125e21ddc134934d050a50dc224837f05a211d441a88b5078d15de02d942e8ae315c43158576a3331ddc9b3880d00424662006c6fd00d2095c2578777269e4d9c40684eb013e05c400644c5807a13129b3c6fd00d21ddc9acd40f05094b1619d870b258943962e890e4a66306fc1f6532180ce506298ac7ab0d814c1617e80a58e5a029297bc48109454b2644d884aa55b0db41d152a585b21b02870c5bf09c50b6e3578754814b029416d50b5a16a4382945c7bb0b8149de37f84cea4cf046c9b344c58b5e131292dd2890fb5490632e85e6a47301943e4523789061292917c7092565488632c85c2a4131b2438b51a9875e08b28d3d34f234b24b4398519f91fa24bc9a05199875e06928cac6c70e2d1b4e369943a9a87465462281691a8546560b6816b184d46460b684eaa31f011c36e84dea317122c113511788b248c2872c5cf21c9400e8019114a1c719a410550c98c661a3a85ac5d10ba6467a831c6850451)) (q (ReplayFast.packedGroup 6 0x46dc911c6fd05093e0639181b691cf0f240068fbb26b20232392c33b0ee90f2691481b7212200347dd805d242a468c28d9222836f4244914800d1f7606dc02a805900b6017488591b7253e48520dbc725242a489c9148709212201dca12800d1f76239c86383c923c206dca1f43c9879246ac3929215244e48a4384909100ee50940068fbb11ce431c0188f8126f224cc8d1829b236e1bd438b86c9280a480a7c0c00d270e3eea473c725242a48a4384909100ee50941e491ab001a3eec7c0902f005e239c9bc9387a70e02349f091e091cf489c9ef92030d921c9490a92290e12424403b94251266239a9efc725242a48a4848940523453e069139229212201dc9ba91e11f0206dc9014f81879246ac0278259096e424403b80a30056047c8859229244e1c24a12800d1f7600d43648f8128894e1e0068fbb270e0424817530d82420dda7c0d3791266489c9148709212201dca1288e78e2e1bd48db833b27f91c961e491ab244e00347dd84e51f0200b401a8031005e480c863902f0dd61c949f293db2802157c2974725a44e1bcc0068fbb0a163e04017902f0e4a0c5c84880a3126603cc039942922151c96848800d1f763e04017902f014600d490184b50062431c01692270a161bcc1e491ab04b248a498684eb11ce23ac90387251092253c8db8075053a4b1401591f3075e047c88581bb274d4c36848800d1f763e04017902f01460f248d58035240612d401890c7005a09649ef802b023e4c329efd09100e64c362e8910aa58b01d49624f81a44e00347dd850b079246ac7c088410eee4c348db93df129d50fe1dc9202a5df01cc97781a8a7bf0c5c9fe530d879246ac14d9185a3c200348c28fba9f0300347dd808d27c24f7a1e4d227212203549148761001a3eec7948f2d04c200cc1e4921500ba142c9868075236e0b1c1a4943f1f020232a1fc6cb0066210c42092f10eee20cc134894f08920b44a1f4f81a12201cc7c0910aa61b511c986902ea88f003413090912452028c9ba82c7067603ca1e4c261212248a4006870900ee4acc986902f01464dd416682c7258a0ceca2383c901f21a1c9935387a122028c03b92290e124acc0068fbb288a442c9c3805b236e511e962833b033603e29c3c00d270e3eeaa22c00d1f7601640b3544380120232986c00d261a3eeaa1fc6f500b6253ca1f9436a883228c194543f86d211d4a19c329114a212aa17c049019d4d86224836908ea0b4441a88a3069e0ca28d1c07723450ee6018942f26c20ee2369c1af286516ce2d986d2a87300d448c54359076218aa19c08d28632104a15d34f264150a64629320a84722ac1c7541fa6f224cca0ec6f50e2d50669878284a8231bd49a0540f8b96486aa06c861112a0bd2a05c0310a1e247a8d3c511241109961c18264a123469c8484d638dd6358a8d3c00d234e3eea9b1d36304d1211e36b8846a8131a1c92547998f320dda3e7c0490f9d06de0db94058a2a488aa01c6cb0f915006375805309c51cbe053872ea7ff00d404653fd8eea48a29fdc50b0e614fde08f839702bd358e02993da82cf358c04640b1895e095402c802f125e24b449992f1269e4de441984eb011a059c058882ea79b4de49e653ef8646253a9f4c51501a54e060d7808ca45348a49c08781244d4f962df88ff24554f86157935923e54e060068fbb27024f7e8f09185821a46129eec6dd0a42034a749c0511d25034e02680d2a7ab15349e9c8c310c5499e36e9266a7a3172c95953b78dee4eda9e5c00d1f7600cc15b91aaa78f01f498153b5870a4ed29e2c07b25d14e060068fbb27024c3481753c38dae4d4297cc70325f14ee624b9184a76b1b541345387a70e02329cec5370e654c4e98983eaa7271bdc1425387839e46129c0c2bd23e64d6491482a7236e1bdc0068fbb00b60acc8d582bd23e64e1c142868f062e0c8c885938121214e1e0068fbb006622449bc808d09fe24ac9c39214925700347dd892b0a0a01349015387801a3eec38183ad234e42429c0c07327354d6600681d31f754cc636a87e324554c360839184a5f3146c1d652ed801a14247dd52678a2e137a8d3c101230924ae0068fbb09fe14144954f81801a3eec6b1c1b52309217e03580a326cd1f2601b82e726991a6601e838304d11a3e03283b5286d05d601f850302ea09a2110d30d125d08561b6848707b1077631385f083b74f649af934082eb4bc44978730826b18c4347405f807e1b5c48f838311c220dc134400d801a47840ba9215234e46ac02f802d008e010c0209203218e40bc28085af05ce4e1a02fc05f02ea48548d387c9244e00348f0813509fe140491192030dba358c8c2413580be05d490a91a70f92489c8d5806d001a478409a86990d861b5c36a9203245614949338e93013a0ab49ed90c7035646dc2d3803b230a01a40ed8265110222143bb885d27b204ec84881fb26ce028c81741db85ce085209ac7c9244e46ac0ed8f8110be480c08f803f218e247c470883704d20e0c09a41db8f92489c8d5800d23c20de411081ab03ae076c86391f3230a00ec24981dd04d1247e2d7943a844301b4110809c90bf01b497c888d11ca3e04901803f25da238441b8269123e0ab48db80690dfa203442f84ea923f075c0ed891e9f0300348f085250dba3e0210ac21524454be603688fd25e24bb4901852524ce) (q (ReplayFast.packedGroup 6 0x229443e8969043e20540b287c30d2218a42f84b9384662e4c22c865f193614d4a148c7f090631a406f876724863d6c64a52438d0211fc3e39242a8f7115420384a4924f0bec49383d6a5db0524104523da47a366c4118d98907f0ca441f8582a5bf1154252524382e62054921821e961f310411b8b0e96a751e41944b1f88121292587d2df18824a7c9768459236e2ce423b8b0f0cbe3d6c5a9867b02e6104c254834906c22c7c5ac80df05a21d9ca3d8328a5bf4b7c620547f8ed20ca296fc23725bd51f63fa87f31b3551ee10f947990fa229aa3bc459236d51d622a8534a8b719647ad4c4198825166a2c8c4898834a7c5fd8c41089e2dfc2248c1b0cd6516c619845b205d51ae37486e509f131066208c4aa357105491b4c4788261292620cc41103a311a620cc4128b630cc22d84ab0cce1d8c39a929f17f6312ca3a8c0d23560b443b691b71eb61ed46138c45183619e43e3896d28d607a44b28b7f112e4abc057946ca8eb30cca39c45b28bf120c1b084a698833104a2f932f188d51ae60691ab0eda2052a2fd45f0cd6092c5bf545fa53e2feca2d8c3308b6192462587f5236e309c23c825115f610542528483181a0b44a3589090ec61cd43da945f1836225444e836910c251c646386230a9951be331845b1f7551b6168834f05e951ae05780bb251e2dfaa2fc4a9094a0d24241945f05e951a63a286531009519e2338908a8cb119c10654638dd21faaa30c5330a99517e1688c0ca8bb1b849f9545b903e312a998c29304494a7e94f8c4b103e4a7c9988b7f28b6092c623545ba53e312c9988b7f1866115ca2d8c490cba3e044848c0d23561d9c3a98c410caa19743b187a10fea07a43da91b71eb61ecc60d8c27188a310c22586790b261f1c099881512ca214c0bb8859040a15042da545ba53e516640b8c4aa6634a7c619929f27be2bec1289331188d515e22b942526b14f8613583a2a53f08f494f93e0a8a7514c6b3545588ca514632e8762a7c34f842319450a7c3512ca2993e11acd514e40b8d68a8a308cc5e1415182a21712a26c65f2899513e39e8546a89b1f149188049017a04f4015544b847e3592a24c8b710f1511e32f9230a88b1674094522b8cfe48aaa1fc411011e0792a16c457285310542524929847e24a2a12d28f0cd60c14484523d903a48f2a02c149074d4ff613583a49f03115c1af8f80a7cb16642f7529fa7be4a7a9f0c65d12121d4c99753df882a4f2e1b184a8a77319747ad53878a66160a9aec151074d4d6620a84a8a66348ec997c5890d294a7e22b8237075608cc11f8aeb16aa1b4c32f830516b2242494f52ed847e2d5296fc23315d54a7e40b8b56a4b7197c32e881717ad48f640b8d96a45703a410f5229a5a2160a913c70724b54856240920387fa12828f9c68524b125b63fa87c706d225b28dbc481236d4786240845b236f0ff425251ab88fa11fc60651858e1a486a2ebc0e90cfe1fd43b6858311f6240441d885910fe25a410f85d71029445e33f817309ce4b4c10f510b825a0802874c4a1085e0c32863c61b0a9942460ab9230a05f1ed43b14fbb8f661d8a4b6c96d10293e0624184a69ebf197c88b4f5b8d061a42797d3d30a8d3cb64a085489e5304cc10249598cb21a4241fc83f12012506461886e8bbf1c342ef453b8a76190a495c0511281239e24083f1247923761fe84a8916b0a2419e484b8a1e3d32392c83b0afd1b4e32f92a28c27197c9c6455780f64b6a29ac48107f612921e4c0b901be0d3410e932f0783214443d433b86760f0403480671eb50f0619d8f8500ca3d7a19dc05900b6017487442e580b6142437e808d26ba13aa16fc6d70f9109562d7861325be00f446e891e836f075c10741718a3e25620b3d3b5070a4c4a006d229212206dc7c091a3242a003437e91b7054e0aac8f0833b0e4900368c292ed235624ac91490911f02468c90a83c9036e03540068fbb1e523cb42ab910b0da647840848725055646dc0b380a184aa12bc421884125e21ddc9a7934d101a13ac17282df07820eec0b8884b105e14d40504725a12200348d5910b0da60984914872505851b4e91490911f02468c90a81b7054e0af445a91b723e621043bb88da8aaf46148d5892b245242447c091a3242a0f240db80d50ec23ca4796807311ce210c42092f10eee4d34134833b0892478415382bd26ea46dc8f9902f101a0a141bd82e1076650ca19dd22921223e048d1921511ce21043bb833b10864bc447e86d3218e047c03992ed235609840db800d1f763cbc7958349021240bc051804901f2088c2ab9203108e07640c392c50585155e02486dd0aae489a8c2c6d3218e46ac7c086d70daa480c749922a91cf461445ad2ed125606dc15e88e723e51b4e8d5892b245242447c091a3242a0f240db800d1f763ca479692ed253e47cc15591b70dfa1b4c99888b528594cc694f91f323564cc40db46d3a45242447c091a3242a06dc94f91f3055646dc37e92ed12560f2400686d31f754a7e97691ab12560f240068fbb0706071c046929f10894bb691490911f02468c9769214a53f39849dc83eea35706dc8d582b3230924ae91490911f02468c90a81b7001a3eec0168033006a00c401793cb2356480c863902f23e6096415084b5014624ac8db940722164936039924ca44f153c9ed433b8792424491483170676) (ReplayFast.packedGroup 6 0xd1a115c7070ee502c6a738f0f157e375c28e8f030a4e3c640588ef304563a5c36b84ff0bd2539c7878abf1bae147478185271e3202c4779822b1d2e1b5c01f84ff03ea07c4a1d891f0b4e38ec021816106f205d255fcabf1e0601740588ef304563a5c01f94e709fe37d472981bd011a539c0408abf016214b47818ef309fe210c42088fd269e4f9c40594fa9beb37d470b8073252137d60808e7a957f02c4779822b1d2e00fca7384ff157e37d404681cf1cf537d66fa8e3b04563a5c78794e70a363c6404080b11de61b5c01f84ff03e2210c9bc88fd25e224cc9f3943b04d2533479285a706f23cac0ae80850fbe07926facf0f29ce146c78c80b11de613fc1dc8abf80aa015ca61422b845601146eb804b29fa37d2115c0b11de6539c27f8f0f04563c64293851b1bae3c0c01a805d056e3b6415982a103a6023475e8ea9108253fc3bb93d6845709640588ef329ce3c3c0fa86370c5e18f40fb822b1bae1474781930b1e4a17042d6937d29b602440eb802b1ca652cc55f537d9e1e539c1158dd701623bcc28e8f030de64df2985d4e71e1e08ac6eb851d1e061bcc0588ef326164df627e8e3aa61707d40f883a101360562115c0b11de61b2412c94e709fe07d40f881f7006a08ac78184b70056015403d83b91ca638ec0de808d108623f4a1d93e70b4e5364792422b8162020438a94e709ca14b2058cf0f01624df46fa40b19e1e539c2918dd7045638ec0e480b11d2e07dc0fa930b005e1454781805d0a423c6437984ff03e602344208777269e537499085cb1ca601cc03c8e171d5225444068ebd075e0abc0f381a2845702c474b80531e1e539c2918dd7005e1454781805d0a423c6427f81f503e208ac0469379126623fc79295018b7e5362115c0531e1e539c2918dd703ea07c40d581d302b20e5c76c40b19e1e539c2918dd7005e540471d80511e1e539c2918dd7005e540471d85211e321b2c28a8f030de613fc0f895031e4a23fc49780b112324bc472981ab045609a2a81d5011c763c3ca7385231bae148478c86cb0a2a3c0c0fa81f10b7e056c0d58918aa033c3ca7385231bae148478c86cb0a2a3c0c0e48918a9cf539c78754ffa9de394c03981031c2d495692a934ca6fb01342af937ca9fb041c73d54fb9e4a1f7479554f9866e03d2a7bc681043953d638484cea9e71424a0354ef837a174417242df807e1b5ca7782de9ddf4a447014ee79dce1434a794ee79dce141c77754f38a023bfaa78c49514dd532e37180470a46532a55fc5d1157d53be9509350a9db063c3ec83d8a9d714648d154e98f561d8aa73c6370c5e1a442c654a7809e529aa72c7090edd538e2e594dca8ff51fc47d54e1a6f224cc90454df80a21d7aa6ec05d09d5536e0fa81f1009e056aa6cc3a102c1535e3949368a9ab096412d82c4a9a725dc05a896ea9a31b8ca6554cf8d5e1d62a66c6f10e2d532e2ae84dea9930174a63c1d301195316357875ca97b52f413354c3a522385a9ebc1f703e61bf447793d6a983495413354bf8a8a14449a854bd910e4de4a2154bb8d6a1aec3b753d7850a4f5c70b54b982d608621dec2d10fea0bd4a06889512c2228440a83bd064d1efe33184610f7d52de05d8202a96b0a241ff82caa96712ec25b85eea94b192405d820312825292a58c6870fb2066c2f854af84ba096c19e54ad8cca02ac051864308564e32a55c64b221552a69478049249d06660c981990055529e1d09282a94b1924a3054a389121a1c0cd9326a94314c429587032565527e325824b289552762448187044d5266343818904510bde3438189264d0bce17b841b05e5512e22780b50405325e33287b32931310632f8690877f0efc6208c97047a512aa33c66b28cd493e335924ea93719aca4cc4670ec5524e0a483a8a5071ba413e43458cd64a0a1a0c345085e0d02a29c14b0df14bb622f92ec992f0efc620949328a6325c34a5497902e359aa4ac28907b5524e11e8c40a92320946cd548f8296170aa45c65f1eb551fe3268858a53f197c92f52838292493e23392309b2f207c6a44c97992e4cbc68cc467251e15942554cff8eda0ca2670c8c310f5325e119823d17852c3e32e890892531db49278814877f2c3c620929f077e24a422c9283047e325c6cb835919fe19ac91881491a3211248d58ce11b3211ec16880df0ece0ca4451889728da1cd4a425283882a24a422c823f192e33fc941923719c14a0e1ac84510e7e362623d82d101be51b444a88a128fd33fe05780b9255e36225c9c65b0b110efe94f8c41161e2e4c1df928317b2116432f86d328521a5499784830aca1dd407a8ce5290a037c3b48d9b0e7e423a1dfcc41161e0efc40b948d19fe522aa46c45b0a69522e1198bd699ff120492d43bf988211fc94f8b0f17260efc1198359177a116432f86d3246202bc0a48cff0892205c6a394850e6a50a42418cc505a21d9c66fc0df28da0ca44508894877f1d9462083bf01c2337aa44c483290f116ca14548588b62422a41c34926b1337e1198cdea903120c92dc4592851337e66f868324b61a4266fd24319be2f4c64ac45928bd0efe620868108fe1fd494f8b0f172607ac1a782d1192a520492183291146229c452823310fa25a45e9821f102a116432f9231077e052441a84491a2d520606f8c40992b0b441a780df0d061a0423f8329114e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d3c34e55ef8952579c22e84a5085a11743da94ff06020e92af6c0b703fd57ae22994d8abcf579c95455e988a64982af3c40927951e7e2cf87d10f5e1e7aaf2c70f0fd9578ea9c887b10a2038408a55e192be2012aefc0e320c1448e891904f0646450aaeed39b044d576e036819eabb3010404e55d78efa2012aeac7c30fd1574e40b8cf8aba3205c6ad4393872610fa12ac6d704a9573e39182c8ab9b022c6b255cb8f862052195c0df2a861d9c195887aab9313fc38b55c78ff61b02ae2c2cd058a01bc9c755c38ece36daae0c0c306150f663ec819b07b156ce0b483c6929b1a04995427986da09e44a687fb2b6556feaa18c60ab6f04acadb55bd86de047c1d14b538ece2d4aaddc461205d56e6600951118ad56de05781fcab6b1c3436055b386da253424387fd052956c60c481e29b5702d40f495b105de09841d183a906ce1eec4308dab10d25442ad8c1e9112a2274430887106ce54441d387bb1b5544b640f912cab2f1c1c3ed54938f861d8440a512da25a524c1a287b519622fcc05a846129fe1d8c39a86450cce565c6d295afaaa621baa49d12d08c21ed420795af029219aca498211061213e2ad7d12d17e61ed40bd8da5088e536443788c3016e103c3df94ff1b5a1cd42a584bf026e3662ad6c35d24e556ae39a82f4ab5354e40709274a9fb1934a7e43bb90ea037c1dd861d0439569e9f694d8ab4b49b40b155a3a7da54e2ad0c2610749567e2c5914cab2f199c3319596ab3b02dc91a559b81c23f02accc2892a0d565e2238d9d29b254446505595888e5362ac9c6290bdd5646035807303c104ee14483d6826f1c8c3f740038276000c09b46398c5218e42ba558f89162022ac6c25f2aad47962a291e4ab1710b41d1427988ba09e43dc83a4877707ac43a88a107762182aa1c6812a855626658952517e513260c284c8865722941955587970e037c5d45275a4ea21eaac2c1132b0720f444e557b90f621e441d88392af5560639a8804aaf755ec27386210bb955fe6009525170d55f66379525175155ee273857eaaf303d4827526383ea0dbc93155778e2a1e3aaaec0ed2ab955d613b814d075155ce162806f059954c606f847b2a6155c644d886eaadf2ea4a6c8ce6aadb4e2c0079394aad7492c051953eaad3050c0a9802aaacf19fc99555658ca61d14a9b5563804a03c2ab0c46f08e2304aa6dc3a7074a536c21f4439886a10a421c92a4aabf10d421483a4aabb03ac015479f86e21e7aaadca2114461b02aacc73f1941555e1b7802aaaab1f2c23d8b52918f0d3416884510ca61d1405c9535113a231ca3043bb864a0eec10b555391865182aa8c8bf109d50be918942f27194a9693e92a5087d553e238954d81c2543aaa5c47108da30b2aa4c35106aa31baaa3c0770a5955169c6923100924e5299bd3372279550e06f821c9b3b2f9ca6c8d9caa83038c0708c12aa7f4c9c925807301e54916922849aaa7b0134271553b8aca162a48ec531123a14a2a9cc0e10cfe0872a9bc0b928c154d63a29522aa6702e408955318cf60872a97c46301920c42a96c0df02d2085a46fc45f11bd54ae0b995298cf6086aa93c5c91b65549632b944a852b1b043e9829507ad1f4e3e987d70d81548e05c82f4a99b020408b54c988be48c288bc477222d0f2623d83c883b71bd40ed53e38a064f8aa56c1f12959529622794a4a98f016ca6354bd8a125322a5cc03729790ee628683b882eb1b5c0ba460f8a1a183a0abc66502ad52ae36394cca887091ca5554258cf652e2a02c45f28094ff62329424a217112c88553ef805e510a9ecc45d27f915de289857684cb00ec132491f80b64fba01ec03d123d224e03093d8823b07b408e482b83da20aa3fbc7f711251e4e3fb8792aa0b113ca5b54ff88c25412a34c45329fd4eb603a93aca78700fc9e1522380d2488a9f3c50f27cd16ce01e85b2836f01b40db509188a251a246fc6652121019e03388dea6fb121449e518f88b208322b3c6e50acd0e561ca937ca1c31b9c8704b0f88b62c3a292c525231d15a60298568aa43121417b54b78caa52daa8fc6850d2154760d88e950615546e9c694a9019d5466327812f08a60802a8bc2890449545609581fcaa2711141aa849aaa231944a2554d98caa53620abc1570f761712a26c4632899543e10e83c10229543633d816b0435542e1ac8914a50b11e494248b5890e22d2a84c5330c9a18920a8c6270c621eec0a85507830e12241ea55058f6a1a72a81c45b090a50a2a7fc657040553f6089884d109e21d445f90c7043953ee334938ca9cf1d4c25554d9816e080aa68c46d06960b4424d842329870ec4192456780960c2413e45558aaa159c32153e3806a1b2448c86f30d921cc401a892f125a23f49a7943b0bfa53729ebc0330d9624629bec1210f31253e02d894e908f23f49788846a1c30144870536f8a4a4f8a985c03f0dae50ea96cc06d023e075c0d252a18e525392948c00f25b13cae1da822c9e4b15743aa4ebd8dae3af278cc00f25d13af601f8ebc9e1f344c781c8171a213bce01f86d726993b6600f936e9d7b4d44950934c9d531484a6846998dae1a6274bc6c926a123be37e88ee9cf71a949f94e538a2a38ee2ae81b09c2f0fdc20781a28e170c142b280d0899f1c2c19984ce9beb07c40f98dd713d209244d34dd7846608f44db4abf8ede) (ReplayFast.packedGroup 6 0x59ae1b084a8acd311fca9c5667a7da53dab32c7c31b6219e440a51c186220b3c41a506baa8203d483551bfa3821e1c8df56638f6e1fbab30c44b0ca204cc100565f80860562a95c4772a55512638087daa4df05cc33d83c72892086a1c6c49b24de0e32b2ec06b01e5578605b95e0acb7205c69856598f6e1b02af0c65708a65784a3456478a3a17ba1b7c023002a0332043c0872c8e4a3c1b795bb0cce2224b2bc58b1fe9595664780b51795594e40f8d5aaca3207c5b9564fab5e5412b26cc3b169605a469d564bac62592661d96191a75591e0439011010e0dbcab980d0ac8b120c3d247a98efa3fea3d2c461163d1a6e3d4869b0f4956e6b0c95b9170d56662059598ac87003c0ad5641874e013c1d2563f8032003c067563d8ca22452b1dc025002e032ab1cc68108fe086aa7bc47f29ed021e2068087255158de9619230810f021c22a9236ac6b0b5c05f8538ac6711b424d563186b60d64647562f8e7e2652b16c4cd256d472e27391ca84f71b843ab415382a609ec1d4562b81e252bab14c06b26f5589e3728756ac470a341a056218f8e20523dcc36d0f721ebc14a53eb8ffa4faab0ec5990cc213342e0561981c249d4b054197832e0644015559986da5662b05c4772a71570e024804b075155ce33395baa61319849845549801e03ca043c40d010d22264448b9b016e3282896d12d2935222605a8888aa5b21d44508217064a059413f83d4a9b702e4a7e43d989120f62a61cc1319f22c944a68ccaa80b32bc1a68cf68f1f0e8c37483a6810f021c808878ea6a711f4071876d0cfa14cc41f499588a20bd44ca8804939b2734aa1478f8f1e4aa2970d5492c3a335a95ccdb7212236923c7c0870f1e40463da949a9cf70b44aaa4dab8256493a5a9c0df16a52f9e329873d10091e3e043845f1fbe1e3c577d2e118c11e3e577836f010e117cb0095cb0f1e12925a9cb532a851e3e06f8fdf2b7e0b441a684810f1e21ec45283292b863f7cadf84810f1e037c168834d03d606ac3f984512ba205a4a619051219e01cc9c592c304112bbe25492b9010e117c0a4947b085a0e8c15881e6939b21f421149c9815e4aba4b3c87901ee075249cc96b102920aea02842d28f51e3eaa1952d1ab518861689090814b029421f40dd8782043a043c36f2ae636ac230960b010e2ea45cd834d0ec6199c0688bdf0172589206cc04302b5021eb058dab2ae611843b1866717be0dbc5cd80b901a2191434e87350f7e2f9c5d4834d0ff22fcc23e87672c422e1c242950315de536c1b3808720221ca473d8770810f0dbc5cd80b9069a1efc5f3847d0ece27344e483792c32213444a88ed1272044c08b82f30a9a152c3c780dd01b2021c0dd81c70c4213044b3882b26a558661b78b9b05a20d34b0c547185ea5034a38889ca9b70e94a6d82730e5a1d62b0ec351069a323ab05d61d2c4636ac230957306de1efc34e87630e6a199c068960b191e3284aa480b72c4b0d947f6562386de58741a98dab08c255cc3df869d0ec61cd432286672c16328465880b706de1efc653847d0ece58846009503162a04bcaf6886910de2584461893b0f1d588606f94fcac3f03447fc561d86de31bc05a8dab08c255cc3df869d0ec633b439a86450cce5444ad78ce6ac17113c05a834d05a2582cb0dd57105e9406eb038bf09b57406c9408daaac332284b0a560587ce126a6d5c36f1b565862af3c073033d39be73788609b57572c22a957306de0d4c6d5836d074a0e9c130812b2c0e32bcac4844f2bcd568616882ee9b57572c1a984552ae6586c16896051ab211d46d587f51b6d36ae05a844f03d236ac09581fd10d221bc430889b06ce5684177561b86de572cb038caeabcf0b44af381fcac33360c66b9605191d55ce3da9572ab9b57345a55617a716003c17c5573aae64aa2b0ac47d01c633fab09c47d19fd5846242924aac0b02d416883532c094d4e9a98268a123114484889952a69066e343819b045d55ce3da9572ac1f11d423e8d5aaaab1da4aaa560d876221821ddc8750776550c6ad560b889e54446ce5609aa82044aab9c4551fbe55caabec87112d555ce3d0836f2ae655f2b01c84d022520c6418808caae70dbc1a995bf2ae6580cb03d60106a6581c40b8bf2ac0f0b4405a9605aa4a21bc44d890cac073184ac480df0225580665795f5902e32c2af3d57105dd530e43b887b106a2294a61557d99ee2ea4637957d0cae114c39f95e190e65782ae5d5d319ed56fe23d847d18c5562665780b517e155fe5f980b5196155ce42688752ae656fc6db5573909e214c42688752afe550cac4555f90de226c179436fabce0dbcafa949aa7b302f41829573005544b61cd924e86df579c3df95e72abe1d243a795f5225a103413593d90752097c1b8836f2b96056c36080430e360b2438787e6aabf579cafa912d08ba13e4331840d04d611749ec83a92abe0dbc189804902b557fe43788512bf3038c08955ef85a60d74186512dabde44b45e5840b04d6579c3da817b075235bc0958655016e57b443788c32bf21cd4a3055fb969657ec5e555fda466045aafbc6512bed57ee0978d76abf353fcaf355f7825e0802afac7b52bcd4cc60c59330abdf1024af755f389c65004026830aabe31acc35c876eab97005c014815a8f1f1ed4a7f87350f1e153438a861b2b961f9a3dec45d0f7a)) (q (ReplayFast.packedGroup 6 0x4acadc9511082e572aa8ac0872c32307aa88c0b5089e0f8ca8988cf11a221d4429960b03fa04b45805493ab5230b28bbc37f06ce0bbc3e7848b069202d4227808710d60bdc20b91771ab634c46c2846d07c6544c8a688d10b1a214ca8a922ca2ef105c04395cd284a1eccaea8137056616348a69177070a0012435c0b5089e021ca498d5b1a6236145b983e308da04b4a89886b03f9524e40f80872b9a34ec5a584790cfa1d9409681fd10d221bc4b08851102a044c3e380d5281235f22aac6670ff21ecc2cc85e70aaa1702733c6671ccd509640f8d3b1afa35dc23c87c70cf21d94a88957d10290bbe177931581a202d4b2b42ef8f9e0d9c17780871bd202d420080872c6244dc7f695f5213e0e1c1c19145262a443a179c2c52cea0b2a177c0b50f9e021c1a4957105de343ca498c1e85df0bccab8837f0f9e0bbc1b3501bab52542c089841d0c2e213442788f9112e160c3be82f49b67038461d449181c25092177c349016a113c200901b2c2e124443b8853112e54440fe812b0706572c1778c57083a56a2248cd8515b22b5c63184912b5605940c7821b0cf636cab0bcd8507d22dca80dc4010692021c7f7901b2bea428409995cb18ae524c6bb56098f661fa2afad63b0802199c02480cb0042008c0b087b32baa179c39087e90e8e1f4a80dc08720350bce3e780872b9a1f3cab8837f06ce0a24333834908020bcc05a844f2bea207c61d8a89150a11fc34095ab02ca086c43b88532a2207f46bb838707061eccaea82b3223d57d620080b5089e3fbcb1d881f18762a1423f86812b56059410d887710a654440fe8d770256572eaea82bf03cd56ae20095ab2a2d0bce05a80872b96207c17955cb903e572aab8c37f016a1f3c1b380872ae234c42008d8515b22b5cafa8b7307d2406aafac401051257d280dd01b16e555c61bf87cf06ce021cab895cd903e343aab8c401069255843338289016a582440f8a852bea0bce05a844f169604b40fe886f10da214444d88af022e59cc04095cd0e460b24130839105e61e84ab85609880255841448087103e2a14ae595f5830e541cad5d495084e561e3eb83d8aac3207c54453158dd2012c13e52e1912e56aa964c65528c11f3e1b3947306ff0d9c1bf8c6f0f9e300406f835325c22e6c96483652af14b860438c771736112c4448ca1246a5362964c45b010e31dc33387630f9621dc42996610f66329a673c45b0ec50dfe1bf8ce70f9e304c66b8471175202d497095a89ccf1d343d885e686ff339c3e792e106ca0dfcac3957887b3199c25587630e8e1d3498a437fa5c2399c73282d1010e02d47f69617209e037c60f8c3b2ac20dfc468951307b24b226c1cc63103e30ea673c7cf06b257d43e7808719ce307c65e82d11a622d4e23d8b5299cf360c3e780b5089e0d9c22d9677083a339c17a889d107a5822b3bcc132ccb02d4ad4565188fe56a2a20c7030d81360e3e795412b7e1da4a2047cf8f9e360cb0acc8f103e32c2b07c417226d57563d987eea8971ecc2f3544185a2512ca2055cb9696406e096901aaae31cd42f3544b816a214c1bf861928954b2605a844f03d2512c0fe861925911f3e6c180870f9e37a6687881f1a611f3e6c192e106ce1f3cac48de9016a1124ae581fd025a105cab855cbac060b441f0886910a6228446895132c2a36120cdc48903351f3e3e7958997e638b640f8bca8f9f1f3c6f4ccd7103e33e23e7c0b503d20d9497082d12c06583c33395cb1c5a1f3c6f483d9200d38b6b0182d1016a07a42249511289607f430a861906fe259446895891c5a4b261c1837d25920bba716d6032a2636143b388150f6657523e7c0b503d21124043886f10a6226c46882f505de1cd42f387b30f9e38b409983832a2635da716d0b71c5a0f623e7c04926021f3ab07d60305a202d40f4844901a237a480383d929b235bc40f8da487b311241ec560388de11f46c255cb85a202d422492e10cce12ac3b1873505ea227443895110f6656266d6881f1aed55c6b288b4a96cb04b40998b649b07104c6c154b7a8da55c4a5b4d83890a360c1b34857915e215a5efc7350e8212ac5ef5405ac1e332c23c8cf899cf1cd43a084ab19cd360e22d84a486ff113c0f48853112e20d40fe837f05dd0d9eae58caf06ce3184ac48359280a360ca49c4712b515016ae5836718c256246db8caf06b2580c67b94052c3235624a9c06912a6488aa02c47f0d020d84241828907f2501443e896b0946109c21483d729260cfab01c35901be580c43a94f71b6d581e39182caa80b0fe41b0847f0d0253dc10d80d502ca501445a55f5970e2ea4ac38e7aab97581c954966d2b95501621a9516a60f0f941f48d3aa0373fbc8508049260d39be1b9951686cf4aa480d8bf12b120d9c6ac84131cde59ac67b4e6f995e021c697844b03d20b4473795211b6236dc23ac4750ece19e44b64e6f88ea32bc1688d2f06d2112c0f48b7107ca04b40fe8e6f10d10d9e5f89589082632bcb358cf7280a0d9a1ecc86910de218444d967286cf0b446db80871a5e112c0f484850ece0d9c434960303fa0354096949d16e10d9e23e87f512c22284430832706ce09fc1ec966507ad406e209966b2bea406ab3ac045250559ce210837b05dd57d6afa952510de226c05a95cb069a59c6168890cacdf55dc3f7501ba0362ea2b36c3610755) (q (ReplayFast.packedGroup 6 0x335c3b383531512519ca4d86e10e922a14335929b0d82119c7dd8d0f1a760da45a58b65237e35f43ea93fd115613b4384858d23b122ae9d2832fa49e52a40af41ef83b6200c052812528ce526c370866b0e922a14544929b080207b63e983f90d8106161658301059104960ed8803014a2a145448d8528ce526c370951115de122c3b28125249e52a409e955d29d2089cb1a8185005504960ed80a5150a1fe40f8946729361b842338fbb0eca19f42458317010e343c69d836908f235dc64784492c621fd45448a8715061cd43d08b4b16ca04c48df838f29d235f445588b107b21a1c47c889b051a1c6c3ea8125087e0b3c197886105ea188c0f681ef1d3202cc4a9857c824b1e640929412865f0b3c19788611e261c4c276858c95df021c6878d3b06d2361423c8c8f089258c43fa873519ae0d94168928f1cca2bbaa88c0a51b0a2a14a33949b0dc21d9454494e729d31d642c5872922e9539e200942588ce0f64ac383f98e361fb2147c4010e360a3c16582c5008a09f2052d4672936119c3fc81f1090a3f7c947924f094e0fe41ca836106c60292401c1db284a200c9544aef815e5032401c4132796076c22c945f15de58044018db719ee50561688b529007076c22c945f2c020d6404387f32ba6596c22882d12b7e539ca0a881728ee4ae46d295d1100602e41b49470a9cf076c22c945f2ba656fcb0082d108a2021cb2d87f306b22bbc0f5873f28ee57441b489c92819524e9438902a84b4aa4623c459090a311aa0ac73d2ab14e8e2c5913ca62b569ca9c529b88ca53a28e0c3e3248946f6011801d2c5544163b092a0a00b119421f4e2d85120ffca834de986161ca437287549b3b008c00e80ee907f008400d80f28f3b020408a43c78fda0afc0f2438787ca0f1a1bbc329107e228c30f883485df4a6c88541db85de0e1c0ed91bd255236140438d3117e60ddc43488750f3a356c1bf83e31bd11e766c2835d15ae2b641698289116a10043ce80d518c611c46ce437788ca021c698844b2cc253646d683771b4937a60438d310896214c468835b09351e760f984650ff20b4c245843f06ba22d43ce8373061609b4aae4d9d843a085c33d81652a4d0dde3a9932283b70bbc1c391bd06ee076a5b2d30720090dd61ba83d683b7021c8e08417255211947dd815d29ce0d746f495611b3a4c540818e2d16ca3d4415a841716ca3d44160846506ba0b4caf7830b0e921d3c1b795f3220a2d9484e90a9214601840ed5105851a0aa436087ab22094c56043815d103e57ec84f52f79876490c6be51c186ba0b4c04392a91bd21194a738fbb1b3a035445a91c12b3e0f8c6d94d9d903e2f2c61d96671b394a861ae8289090e4a3293fc51d013946fe23c906b0f8e05b49d142878fda0a1c3f7437785de46f41bb84652551360ea0a82c290d7122c0f993eb2b8e10fa1bbc387237a0ddc177479d83e6122c3fc927d05a610fc1ae8289080222d41b9928d1b0609b402082c286ef38b4435848b03e60d74169808725521fe47dd94e7087e49f41bb91bf24f60c2c6f491c11b3a21a44b0879ca37f4aa4a738fbb10d6021c6f48d9d10de230c8df43778d7a00a41bb479d84da1d3c3a4847909160d74169879d251a0cf43b092a10ede55748358707024a17cc40f8d7c8f3b0a34150829d0d821eac3ce51bf83e6122c16987f9087e539c05791bf0e6a49fc1bb929d8042004c066527f8f561d8c3229261903e51846b751c1903e34ea8dfd4e72bde1a7413687990fcf0084066479d8f3a1f9a435c48b03e60d741698289080222d494680eb25521fe4a73843f24fa0dcc435826d1b0757c4aae486b8616401c161438b87ca0e2a1c3c86b05de021c1c38d8317e633e46988c630896037c8e58da5016e5364437885122ed46f634b82eea2ef0d4c0894d8385de360c34b8e2c9b070bbc1c3886b010e360c60f8cbd08f6550c43b8853010e1194a738d2129b2106c5a9c35316a5360e177838710d6360c609847f2b46112c232956f2cc21d4c9918cec9b071194adf8d832a8621dc42994e71f7636726c1c6971b05367622596611b3941ae33c9620870f4a0443582ef22ee36146db8bf319f2318cadf83532b460d8c0438d310fe6104c22b8cf92b7e318ca9c8877070e41aa8bbc2ef0d2e4a721c3c9570896195c93091bd070e56020bec767248505e6200845706c64bda003c17d000e05e21c6c36907c60e32435c86b05de45dc8e08bf319f2472c8df8da4a3971194a7351bf9b0a0d4422391bea38321ac8e0881f19ad4706177917708ca539c4358353103e021c5e58d0f1ade112c8dfc0b72bfe53628dec1e9089a214ca349261015e0df48e0517790d64aa27ddc6631f75031e13680c7061d401e02080cc90d7155417747cf890a49fa2aac363090a115c25342ef85de1f3cb0a437f88da11cc6ad42ef8f9e5624177931486cf142437e891a85df0bbc3e7917706ce02d4b18837f2a96524ca8a83e32c1e54421bfc0b52c950d9e8bb836705de1f3c1bf855510d6105cb1880b5010e594c80395cd07c644da803cd3107c6401c8de858d0aca1c8c8df4555891621ac6c2963103e6472c34388090aaa0354b1e8d76a39758c420b8d7d284a1ecc3f481370b1a46148e58d6490d758c4245886aa2ef0d9c17787cf22ee02d422783492c92552ca49951507c6544c468885303fa) (ReplayFast.packedGroup 6 0xedc1c74b019902332c6808c2d0ece0b442248cde9113021c19485a3160252245c3845b16622cf429a8bbf08f21fd45d4876706a60b446278bb7080e51ec2168b31167a2f7c3da8763074a04dc33382730b1e222406887590e5240a2627c2d106d21124a1980fd28192e1e0f481eb170d2f7e59884ab29fe22240688bb71be6318259ec73517be1d042558233189d2cc65cd823318012c0619495030b47021c194841308b61fd425484a5069211ac242848109063a649668b3d2936519c9fe924f251e1e8439a85a3025602bc58087b516612c06168836908925034a3681eb11322c044578c76995f198c2e04c6188920da4a06432986524aa260fc6e10f81304e33481471cd52fc60c08e6e96e32dc4124823d170d2dc65e5823318752c9666b824f16490ca6043832917e2205c2aa841516e12fc69e58328878f1eec9ae4329997a10546978cbd010e12a41a48817195e3184119847f0d022fc422c84a5090633dc3b382d101be0ca445388a510fa25a410f881502ca1f0c1e34bbf977e08cc6164bb7983e08cc5db4ba9982608cc5d44d2f997a10547898cbd090a51eca9084a50952110422c8817195e34bc5f88d591b6207a493c836119ed49e616884749e2732f41fd81870a6a12a42139507054a079265ec087197a205c5b84b31983e08dc5984b7196e208dc6304e99982608dc5924b3d985a08dc59e4dab880a4b7a65ecc47010e205c5b8824317e131be0c6806b03c92c5623f95430843037c2104967816e57f4a6c479da7fa1e7244fc47920d5200e06f950e88430f048bb438d88fa550a1bfd2d1270d0a3e057928e83db259c10d41db8fb20682090c45b2429021e090848f03b6021c65e8d3115b22b5c1bf83e12c2e0f8c6ad92812936519c3d887ab051e1d240f6428f88ce526c3d8835b15ae2b642478087071a0d9414783d927450e3665884671f7636b4a33873529361ec41ad8ad715b207c4144848706561d646d2872905b24fac05c834706e603546768c6308e253f21bfc121197a0d6c0438d3108862b5c56c81db1006119ca4d94670f421ec43d58421162a33e444f82d30e921b0438d828d1d320dfc6ad849b071a234c130885106160b1c05794cc913f119ca33949b0f420d6c0438d3108862b5c56c889f0f561ec43fc8dab051e0f6258ac42128ce526c3d587b10f420d6c0438d3108862b5c56c848f2c06126c4688897115a31bc3a486c11d322c546ad4e998e3610043e987ec98df519c39a949b0f621e84233866b15ae2b646988cb128da02bc05c82111b4a04ac1ec838f051e0da46ad4421a9361e841ad80871a62110c210889f86fe31bc6ad4421810e0d6c210835d1962519c39a8d3108862b5c56c8f13083a3a64a7388f71b4a227ca914f13810e0d6c2108d310886126c46888bf1d330d7465884671f7636b4a33873515ae2b64a738da50c9a54da210c48f08412c561b48b149cd703141054e6586e622c26d5c4870512100414782f30872506c19f4ceda952557265ec81f0241329e12b942705053286182836498df0da424d88d1115a2c566d5838e8b3f1f442cf85ec950f1c349ab4a8385a20d349a949ff88ee11fc6ad49fd85a2112441a479d88b24c921ddc36907ca56ca0c2c76d270d049622688048243076c4018125077630ec5428a891b0a519ca4d86e1010e1eac0908417030a1e743a4835d0d821c6c14682c50ace4a3a3cecd85187611fc090946729361b843d581850f3a323cb1889fd1ade02e4b2449fd882e2a145449467010e4a3c92794a90ace04f44a94857a94e0b223cec41708ce3eec6bb949b18762a1454494670dc20a24243832b0f3a1d24169835d0fa622d4a4a807326f64a3a3cecd6f0e6a323cb18875929b61ca416c92788657105ca124185882e11fc5428a8919ae0d4c06f8b532a860cac168887b04fe323c42887490f3a1b0438d81848243119c7dd80871a1e526c5a5928f249e0cbc057801b023e048442b88b12c9a4c1c86787e321ae1e34b2448b18802545a42bd28f1876335c9c5835301be413c210d3fd06c90eee0ed869707750bd6ac182f48777519c39a949b08ce021ca2f84131f762a1ca028857251e12a40578349084232c46988cf918c61124168946d07762252210d28f015e50145418421116256a4609495388ce02fc58a48b195061fd4927813d29524a3c2338fbb28ce1cd4a4d86e10ece27f43ac89532ada1ca482e80df116127f604394670ace526c3d586e108ce1d1c05f89fd16a60cac168827f14462884aad802b0e36023c16449fd93fa27fc58ac3d900560a4638d808f05220b2242bd4050f42021c42b8cb11a6233e46318d5b16e636b41ac844905a20da41f281310776508a42bc7a11506108442b8ccb18de33b459294c3089204c41f28877115a0e3a42bca8308421fd4a0284130f422c546008c57160230b422482d102620f941c78e6b10ad2c565a9954308360b4443b8ca7162a3204456813118ef0f941c74aef802200840af442188420da46168b5319952a1e23391b69507021c63b8c1f282a32f2458cc011162315a4a9cca1282a313a458c44905a2193405c947083df1dd4389412583b6200c043812503de22aea338749014a2a14544949b0dc2119c33587f903e24a6c360871b116222ac24582d3087e0e5491848b1882e4a3c92794a90ace04f49ec48ab9b0a)))) (q (q (ReplayFast.packedGroup 6 0x22cc4308217063a0f1242bc76920e120ae22c92028f7b41643cec78120b90c9e6ce83270d81002e2008289001622d234ec0730341187e90f8781242d18762b4827d0dca15b22edc03306cd168e19595e68ab342343c3908e89e709b4ae042098186051c10443dfa68e3cf40858f8e871f0044aa443398022003c078432b8042006c07743279db200940774297804603c20c3c74f0f621a72088c47724dd021e043811115b22b5c193832b08ce19aca4d94672952493c94787a10dc21cd409580af030e472c3a480bd1b4a0ce45b98345041a04f46988dad005619341c78d850886518424b88f1052e22bc9358d5a871f0cac19380870222061c19c945716e50ce612782371b0a1e746314187864e021c195924f2952526c23381f10ff2044456b8ad906722dcc09e83df1b0a08f4631818719620d146988449251e02bca33873519f251b444c88af1b0a32c41a28d310892493c09e949b294e04ac3d0928f29522b5c56c8497082e254c1c7939506d252746ad43df822232c4193832b010e0d6419c8b73068a34c4224928f015e493c09594670e6a526c3d084670a6a02946ad8c6306d207ac4ff91ab19f20b44a3680df281a225444c861d10ea2284457821f064a0ed41c74339849e08dc6c280a518c50cae1938111010e2fcc11982430492318c5b995031b090c9e954832727be0caa193c327022236dc65883590e7e0cac8c78dad0c9e0ce41ef82d1290233e219cc41506710f7e6db92b91392265219cd18f1b5a1e843d1882b1a610cae088808716e608dc6318c47064f04440438bf30466090c6318b73090a50b4088808717e6090c5b98db7196255fc1ac832706531054b35432799621cfc32b845319f251b4168889d132a21c43d08205025610540f384a9057e1fba0c2c67d01c60612088c81f0221061e1de848b19da0e54113843f05ae1322088c18706520444a33928f05fa07c423287f92936493c1958395087e168c69d80bd150a2a24a548327027a00ac3a486e10cd64a6c36083df09161d946d992f7031a0ce21efc5a30652061c088946729364a3c17e81f108ca1fe4927832b072a10fc19383451156123219cc4f30faa17ca195c18702220ca494780bd0b462a1454494a9249e0c9c09e802b28ce1d24a4d86e10cd60a5e0c5840325361f4c360829707b50c9e2d18087272e061c194811128ce4a3c17e846529360c9c3da88aa864f07c43fc8489087e0dcc1b681919f760cba088c5a30652061c8e58d6f08ca1fd4043880f16e22f2c0f480b70caa064469d84790222122c17b867d0eca14cc6be906b12ca22fc42c854d0b261cd49918d768223168c0438329030e203c5b88bcb19ae0d4c3b38465239635bc05b8655032234ec23c8a8515123eec6bb811105b2343c3de840f0f6a53fc3b187350e9218a4313832720d635f40c4879f0bde56d42f8432792d224ecb3742d988962882088c47910d221bc4b0885120d635f40c4949901aa0444040841703c90646a4e925901aa189c33689090e6a1d94a308af5270d061e2d18329191e061c2338889010e4a3c0579631249e04ac0c88d3b065604f4a4d832719ae0e54a5394670dc252a45428a89082e254c9ca87590d5e0b64394886b0eca36cc30f432b810e0ca42d19631191e061ca4d84671112493c095928f015e064469d8327072a519c370866b03e21fe49cb8b4b164a122c9f587650eb23eec3da8559065e343c9388b6506d21a1c8df8d7c864f11e43d083270f6a343a0c8c329030e4a3c05785a3191e119c44494a903220d14687844906722a14544848728ce526c370832b05124e543ac82d90e520d1a1ded24f027a33b4a4e4339991e58c466b83652c060b44a3685db112a30ec45080df19fd06461948087030e168c5428a89272e1224947949b0cd6119c0f887f91f761ed41978021003606441b9951b2bba089c21f958706720f7a0c3c5a3191e58c41948087101e2dc45e5965503d2113c1de848b05ee19f43b28d7d030e34ec23c906b12ca25a442988ad1276215c2308d0f12da0da45108d77082e24a4abb95d4944319447944929889e1cd43a082e31ade199c2f387a10f660e440998d7690af168c0438b71101e0ef424582f71afa0ca4b2a8765030e34ec23c906b12ca22fc4298c8f1796113c4448fbb1aee194410292610266199c8178d0e830f061c2138e2c830f49643138a8515121d8c42b818707fe566414494950fba0bca42bd49d030e0cc41ff8bf107b655743ee809510ae077a1dec5a3191e2f2c22781e92caa021c5b8880f2c620ca466b83652c060b442ed8d3b077a222421282f71afa118493c8d0e877b0b443b383bd28da19e444a8d7d1142526406a8cfe91131cd43a084ab1add176e66b87672c06061ca4e94a324b203546be866d19fe1dd445390f1125223242ed85848b47168c9ef83290b4652242d18415010e0ca422d85a30a6a22241a294670e6a4a3c05780a5280a12a41a48b01249e04f409594a929364a0c3d08a3714420c9c1688a5314a2254c9a98d2094431d9c927813d29520d14a4d928328ce1b849478a23144230044a980df272a1d64394861e946f0ca4444949b0b460d14a33928f014a493c09e94a925061b8451c8a3712a64e543ac87290eca550430fc58b21110c9e22483690fea1d9c168946d189e225444c861f12c222844578815064e) (q (ReplayFast.packedGroup 6 0x141c2868ee8918b13fc022843b085618b431d86a50a0e14343eb8ee91dfa4b646b194cb01a6171418887bb04f91a3e3c68eb4898708ac15882b909863c0434786a51d7613fc2808f0d1de2034c664468f917a140477844c385620ae475d829f1d4e08ac27f82b509861a3c18d83191e3a468c70a468f9d4e3b5c72883b5086e10cc1ea84ff087623148d1833f0d1d23167538ed71ca20ed421b843307aa10ec19e868f9d763b5c21584330d1d130e26182b9053e3a9c15a8ed7045613fc17d8f21076e10dc21983d705623aec21d842b118a0cfc347c4a11cf2124c66144c385620ae475d829f1d4e0c6c4628f1c84570ae4261822b24c23c02115c4c3057208ac3bb82b51dae0a7c75382b11d761a3c728934f00d21bf4911880d0f4e4edc4498317075e329c2e593bd1e39498615c829f05620ad42618ebb096e08ac3bb8ed71d4e1a3c72887fd0c7e10f431a862d04b2231478e86f706360a0c93083b7150e3c82930cf1d1d761b943bf8f1a918b0214462468f8ffa019434783b5276e1bb41409259a6e23c7266ec70d0bd61f6a653c3af04561ddc9db934f056a329c7728edd118a4f3c7674ca784561ddc9db934f056a0ac42158635086618b49aa8e1f1e6623142508e8d1e16124c3d385cb25b24bbc71f9231194e026c5e1956b03f637f2653d34f0f4e172c67648cd9cee01a473148c5856a12dc15c87fd0ff6096438494630d81130e14f82b5056208ac3c68777086610dc74d8eb30dea48e472384c3125e23f446283d71d920edc9aa880d0506018475b8e0b119a3ad428c94eb1a921db476248cd8002011427e92e3276638bc2d38ec70742075c8eb48c58eee3acc261892f11fa48e4723934f118a3adc17d851d1d71231675992391c8e10ac219862d244620343d38317075e172c9de92d91d8a38bc3b688cd1d723ad429184a1246239a46b4824917b108ae158829f057224b41158ebb1d36130e37a871727821b2475f8eb529963ae2115c8d9056a0a7c15c878d1dae3a9c2618f0120160ae414f82b1056a1e3475388d909863c0437e80691e4208ac1428891118a1e9c2e58cdd0e0e329a66ec43b08660cfc78e857b1c2a01ac07980a3199337c40858e78994f22e43fd87db075e3b5c24a83ed03a239e2115c2b91e420a7c75387fd062e0c6c1158f1c917b1ff43fd8259096a1bac36044c385720a7c75382b505621ff421d863f087a18d4219862d0c76096425b92591de222f47908a870d861ba413785c11e3e16b49d984c3007214f46f88f0d26ee147419e8e150632337245ec2b9053e0ac415a92591de212b425b8ea71dae1ff43fd8433086e09643e186fb076e0f5c66486c10d861b943748f1b1e3e1e446538f1d26e23a9c1db86fb00e20a0c44788bd27a21f32653c31b0e4e329a664cea7076e10ec2198709067e3c7418d8cc509da026c6648b1b0ba6072c72892d91c71496625b8ea71dae1ff421d863f0ff610f431a84330c5a10dc12c86eb0a322a1c3608f2107ae1c241db833f1e3a0c6c662521f8f063bda90bc6f30dea3a8a901c7831e0d47be7808ef10a0a37528f2c6c90d8e3be28dfcd630b0e50028ccc2e9269943c60ad947b02c143a636485030e61423e12494d89cf703a473d502f88c2197481749438d0a121499348e9806a1b3ca1d46a1876a0fac45c86a10eee23a2350c8bb1172250c3bb86a08bcb17948c2506da67a2032835c03302cd2006035809c8f4f1bf49b6469b90021a6a350c7a70d421a3a34dc03f0b5a0e1434d93b49f1f4cbc2c74f8983723d727c2c77d1f413e0e32d8f5a9eff3e542808f969efb3e142808f829e533df42808f7e9e2746dc3ed4ed98d064f9274cc4551876128a737c6610b8139ae00d96429be7115c8744db788aa30ec25249458cb236da34dc9450d3536de2e08db38c621a426d6c65924913696af493ed043536161b683f526b935f6381921a9adf03a49144d5b81d25552100c44b0401356623f821e9a771954af64d31882e04da697d06d266d3486332948e9a1f00cca5e4ccb8472332a0c3c465030d225623b889497e30ffc5f84d0188b23f7a67fc6592a3d33e62259442814301a40504cf7914e5342441c069110533b603991988baf11fc2eb492780f6249a66fc46b087d19be33986750cde317a66bc6e709c5332e238950c891b123421f4cbd80f613ea658c019001e032a647c7110d81320602684de939315ac4e44c63869a324a630c35106aa31ca627cd690c0a35ea61dc42d084a0e92616c0210026033a600c5451fe9048e091815a977f09645df4bf38cd613e25efd5c326fd2f2e22a9372977f09741864bb78c92191c6b54ba9ab864e525c3c6dd27b52dc65e780b71ae52d965f5860715e5254e79e8fb10a8a3e6a1efc3df12a644f25a5c45f2b1a0e9c1d282592ad12cf612c931e944709645114b31816e2dda592c4df002a1b02580c35506a22832529c6a5298928e6008800f01dd28de8f291ee9447096c1614a21a2220bb48a849ff8dc6136a4e4c6e32a7925b605c80b5170125960328f2a92a73fd40848f70927706242f7492988be07c493e9557087d23c67c481c9216d22ae1689470913b59849f6952a9133006c0078160863b11ec0f5831c912b19ec0b9821e8f5b1eb4b2c46638cc6512a444c0bb0e82557ca82486b81761d04a5b4861a9365174a33431d90ea) (ReplayFast.packedGroup 6 0x124c38d8ed689270fac76688bd0456372474f805b0e2a142c16586ed0bea3b6c3bd8edd278224b43bb941887d708ac1f582cb1dae17d43c38eda87d708ac6e483eb1d9e141474f843b0866096415986df1d66124c38e86ff067e3b7418d87278eca3392249ceb31d3e1ff421d87fb08661b04af8833f1dba0c6c3b28a3e87d71ff43fd8259096e0fac76b86df28810fae74f8259000e08ac6e4805b07d63b9425b87150596124c38485f79dba1dec2fa8eda89271b2437d822b1b9212b402d82570ffa1fec12c86c10dca1ba476d8ee1234e1e44497892d27f21ddc393828526e23b721f5c4b70ffa18fc3fd843d0c6a18b417d85eb0e1a2a1c27f87db0d861c841d7822d1dad001e11584930566001c6e48e9f1dae392c02d86f507d63b942fb88e31d9a48244999379037a2a6a471c22b1b920acc76b85f70dea1ff431f843d0c6a18b412c84b50dd62a1c7678a610c6a096425a862d0ffa18fc21e86eb150e3b3c1158dc905663b5c2fb86f511fe3b84471830127823b6a471c63504b212d431687fd0c7e10f43758a871d9e529c719888f806253ba2fbc5110a163b34767870d11790fae11580071b923a7c02d8e4b09260acc76b934b11221ddc9bc892d07d6144ca558ee1294e38cc018938087d7124c15980071dae08ac6e483011db617dc28583eb1d9d17de3e185f707d7238c3bd8edc867700bc36294be805b15149a8400789260acc11587fd0ff6096419d87c307d600b47538e5100b60edc37d93f50376223c448920726f2329c7788035011a13fc8f784b712220de448988f504de001c36048f5a50609f478f86a5281e23d2489c00f009e38e44899420994f0acc75393f511224de4447920703760edc3e188bd000e15a41bc8910800f0acc17f835d1be24fbc27f80fb1c2a07bc07a807704264b6c2e58006805b124c19d802d0bea329c3bd8eaa994f17d41f5805b27ea22449bc877b1caa06ec4888379194e2a6c77a4ca78bea15a417f8df7020e39f2033cea51d423a8c7298eaa805b0cec24983eb0de217d40168eab1c8a3ab43628cc30e2e24b49a78067194d330e2858ca791c63a8a016c5f50de2016c9aa8777125a00b472b8e552782142c4718e4e8beb1ff43fc85f4805b016c9aa8777125a22449bc86f1037624441bc85130c2202349f793c10d8600b413e830105fe37da471c7fd29c90fae159822b1baa37146e183eb18fa376c3848dd10a0e238a63ec7fd0ff21dec6ec85f58602589a1f5d34b0eee24b411587fd0ff6096445e8dcd21d2374425b86c10dca37643bd876f1bb50cee24982b304560cec1f58dd51b8a370c6ef86f524721c343bb88bd125a4d046e643eb896e1ff431f843d0c6a18b412c83eb1d4e3914758805903761c3454388bd0dd23a847578c7d15350fae02d83eb0dda1c347908e5b247206ec448877726f224b428985f4953714449ff43eb80b612dc3fe87fb04b222f436086c30dd20fac65386f500b63cac38b8e4d1cb22a6c4974ca787d639447788f1f037600d40468c7d90862a6e47e93e687d7144c2878ef08677124c159843708660f5411583eb117a130c19d8ca7153637546e293a91b992a6e6538c7d1535329e3fd8e511cb6393c72692170fb6172c27593bb21d131f61da81bb18fa236c91c8f0098fb1fec4478891240e4de49d3808d0b9600d43ed8efa95373a9c7228ea31d4206ec364943887d708ac19d849305661bb41f58ea71b8a3914751850b286206ec28593ef011a379c01882ff1c56529c757919514c350ac49643eb8dda08ac19d849305660fac3838f211bbe396c785850b247206ec448877726f224b42fad3ef011a46546fe80311e6a0bfca538e3e87d708ac19d8493056610dc21983d507d60ed453043eb8dda50dc3bb892d111e398435282b304561ff43fc8ca714c217d418b835d0eae0fac63e8dd51bb61dec6ec43eb8dda08ac1f58dd5278237621f5c6a50dda06ec48d8a9b07d5329e78087811e0d17d63769437111e3984159822b0bea298263ec22b0376142c1f591ef06f215a254dc379005a09f2530ce510f02395a2fac5f509fe501a2fac7f90bea29846ed8f1d0376142c1f68d4710363522530c7f90ece35743c088251baa06ec1f645f58ff2333440b8cce892708ac165871b04b210dc21983d504560b2c36f84930ffa1fec45e85f50d8117de74f8e4b1d9e238c77245f5896e130c39186350c7612dc2fb843708660f545308a9b15521f1c7728eb1076a396a261c4c31b9a142477444c38a02143c6e844938ffa1fec31a87010fb652cc360422b853e0ac415a822b09fe130c24985f50bbe10dc21983d50ff618d431d85ef0fb61c1c28392031d6d17d624984c304560ad414f82b90bea485c27f8ca70a0e358c7678ea31c9e3c2c2e994211c6a16fc3f545f5892608ac27f86350c7617c44b144a18f023b12249c4a1045613fc24982fb096e130c15a82b105721ff43fd82590fd61ba436087090a1a487c75a44a188760ac424988bd0e1208ac27f80450dd617d415a82fb09860ae42158c7d2996034c18884a098fb3ae4462c7831e29128698d827c89270ac414f82b50456130c2498ca7117a18d431d87d50bd9124e462843708660f5c27f843b0856329c37585071d9e3adc7518f0b076e3bf4a6580d3094239dc78283111bde124c1758c7c918b329c46288bc994f))) (q (ReplayFast.packedGroup 6 0xe641358f271bf615ac3ae427384ea019a138c0670dea254402d93b704e224b4084827304eb4c3c4a74273a69e1bac70e8df927d2028c7839367264201cc72b427180b64edc45e86eb096a019c00382b70ffa18fc21e86350c5a09641388707150e3c1c47f87df1e6109c63c4805b276e22f4139870904e109ce45e87131ca63c8a138c8bd129e0c5c0f7426f872e15a2033c007056e08ac1578dd500a73aec0868e78800f08ac2198437000e0fac033849304e20b2c753827307ae3c8413a8f0104de014c19d859709c238e219dc2ff067637c2137c4b704e63c841db87fd0c7e1fec31682591de217ac137830105fe0d743608f1b0aea37c43848545198e3c743b38d4e8bd700d479093f511224de402d85971c72071c287808c8b2f529c3f544e1838e23cc4888f1f06f24a0a13ac3eb00ce09c47538493000e08ac16582731e424fd4448937900b6139413a8ef123de00d4270427584e2019c249800707d608ac1658ea704e6139445e871304ea0d743ba42759e4215a41bc8275122109ce2fa82731de222f4383877d1e3913160f38cec84e709cc11584bd006a17dc2cb94c7108623f42628f1b0d9e17aca0594a71c7113163fe87f906021d74a53853d098a38e22cbc22b097a17dc2cb45f58bea3c6a2fbc4ff05f647ba2cbcf1f006a4f9c02d85968bd700d402d82ff1be215149a8859791c22124270c08d04eb073473c427380b608ac3fd86a50dca1ba413a86eb04e63c6c78f8ef1006a165c78091ef0dfa1384a1b83af0fb6172c0e982e48b2f3bc478f805b0ffa1fec17d85eb09fe1f6c1d784e1286e0a0437b925889c300d4446889111fa4de42d988e9011a38e42d381ab23ad0cee0838e7884e31c6c12c86df04e20acc24983eb04561ff43fd88bd0d821384261833b1d6d138627085050ff21c8c5508817155113ae4a587a689c33ad421584330e46128c26194f08927019c1f5822b04b2375415986df0e3622f413887fd0ff61b042618dc7067710ac2198723094653c2138c7fd0ff612dca20406787d6001c11587150596019c1388dc51b9a1b2419d8dd1092600040308dbf010a377c1db84e1283a13fc63e91a31bb513861158ddf0d921bd43fd87f9125e24b447e894709c2172c3e687910a1a13f46ee943b1b821ba447144e180f608ac37f92b2892708ac19d8dd10dea1feca08892d0eee4d54a1b8ddf075e337219dc22b21d21b2428180690c22377c25686f504ae36e40b287f1125e24b449988fd0eee4d3c142943709d60c5c1d783b10b9619dc9de8ddb0af615e43b58dbf27f201cc9cd93670b2e36f404f8039105a50ec9a8864d2a12222c08e85b30fed09c6033822b0e2a0b2c1f5800704e24f8c28586f31d420cec77d84930a160174379892d12661ddc9a79379050a50dc2758317075e172c9de8ef70af63844039939b1bda39d40e693ee86774fd49af84e084e3019c115871505960fac003825904e23a8402d833b27ea1ddc496851309c31bd4249d3c10bea3bd219dcee90ff63bec27085eb0e1a0bec36187db09fe46a2138c3eb000e1b2428882710bee0cec47e892f0e2e507490b80851d610cee1f582710a221b2424993791266507419d4493806a0fac1388493067517de28886c90de21c5c497892d11fa1ddc9fa833ba7ce3aba138c5110d9200d43fe87fb0ff21ba42fb86f10e2e24bc496893311fa1ddc9bc93f126a24fd42d3853d0f8209c413583a10eba38ac75581c7067602346f38057272a38222fbc6e90a221b243fe863f0ff610f431a862d0ff2096442284b70d822a1c3768717125e24cc47e937927e217dc471c5a707421f02422c5110d9200d4751941d12664de424945f79d6238fc02d81c7153513863fe863f087a18d43168efb1dd212dc543406787d608ac38a82cb00ce17dc42284e111c61b1436385f51e4d238e01781d31231211647185bf108913861f5822b0e2a0b2c2fb88f503a6138247ac8bd0ff21b143638dfb1e4e0bfc2b58a5289c30fac11587150596019c2fb88e311ea142c02e84e5117a1bb40038611283a24b43bb8285062e038c489870709c20c0417f8df70ef637e2270d41d126239842b4837909c1244e3898dfd1c3e01cc9ba48f5917a23d40178de705fe15a4a538eaf11fe24b49a7880b1d621c1c756857b1c123a942af8ba891eb074c47a891906021b1ca538eae91c7238c71580310bea23d2471c1d30a1622f437688e3122600c471b48e383a6142c45e86ed00a6246c01888e305fe157c80593951c7e3804383857b1c79246e28589139232246c3628769062e1dd42fa8f22908b142c02e84e5117a1bb437580530e2a08ac3fd87f909c6358c3e0852f06f209ac1d0855f0aba238c47a81d3011a246c42283171cc21386270836491eb3aac0e986c51231238e01780311bc117de033822b0e2a0b2c1f58dc5045622f4283900b1bbe1c1c2fb471d80a65402033c8bd04561c5416580671ba21bfe38485f798fa376a033c3eb04561c5416588bd0bea019c7518f0500b61b143bd8f070e0e17dc7854067917a1bac25a87fd0c7e10f431a862d04b22a1c38480671e661dec0064067917a1c240338f231d5a1b1402d85f78a261842033c6eb097a1dec0338f1127ea4fa44488df726f200bc249c513298d0fae11583eb1d9a22f42498ecf0e061c2416585f71dad124e1f58ecd117a) (q (ReplayFast.packedGroup 6 0x5c7798437276a09a416e90c324220de431d901d04ce483413d928f0b5a058231dc2730d56005c35e80250c7509ce25b82730dca1404286920484e7125408684b70dfe140416082bf04e6459237fc4b5021a0b0415f849522b609ce34a84a904e51266160810c892b043425b849505760b0437f85010a1a473424c91668dff12dc25a86ff0a0e470c24c91588dff471c24c915c8dd71a1462046e9896a12ec9104495821a12dc24a8497057e1ba48dd849922951ba624b82bf096a14048dc84992291125e25a84970a02141c8f34497896e12d48f5850d23c5125624a84970dd21bac25b86ff0a1a459a37fc4b7096a4562375c4b50a02141c8ae46e9896a0afc374850122711ba625b913a8dcb12dc25a91f50a0e47f236fc8810eee0d4c14246c585d23bca361c5651f1d1a6e25f8a7a8d1f189c918463f89fe3e3a31dd63b019e052c2b294670f81184640e89a08bef201c3ab45f58a12144c28791f68bd714042838f9c8b5b1ecc2d645e98b622b5440b8ad88b6320744118ade8b5b12d425d8cae83872b0440e8aca821b13fc086858d0385130e414881d152909ce3458a88821b12d408685090a02070c7b684ff04e63e2c3c5810b1f3e3ce42b2932e84e716c408685010a1212d42838f9d09fe12dc26181c31eda0af47ca84972be23e843be8f9f265e16b432d835d1eb6139c13945b1821a140428484b509fe12dc26181c3082612a41b183610b5a3e7c35c86b3096a1dcc7c245ad896a372c7b6932f0b6215947a280fd1e710ede2868fa4821b12d425b84c3021a0edc7c684b70d721acc3b787851f510ede25b81c31ede12d47cc850d1f4a16b415382b31efa3ca425b8f6f057a3e5c0e886b90d560edc7d385e91e8e17d43ac85650bd517d625b83050bd703f479d45e9896e373c00f80250b620d7407945b3816e2aea2d8c6b90d56007c25c84bb004a1d5c32e86430d0a03c21dbc4b5096e3e6400f80250d363eac3ee8fad0df60edc1f688b90eee0a0c9aa831700c203cc7a345ad896e12d47cc850d1f4a125c24c8f7f057a3e32086c1c30a1e12d425b9159003e00942d691f9020204343be907923864e448fd45ad896a12dc8ac84b7002e12d40128107021a404c8e185ab8aca0c1406745978cba1d520e1c1c3096e12d47cd85011f45070e28781c28a9b0db422e93e08a8b122c993450b816e3cb2270c4b7096a1c8c04d852c894304acaf441fb90e654220e1c4b7096a14248fa400383f6070c00141bb8d4a533a02cc0590375124e3bb934f232250da0ddc0330376023221ec9c921c2084221bc383007609a434c86d123ee532c90643eb8aca4832016c6cf00590e661cc90d30ba645ba1ccc5d10b9e437a19dc33b214616b4857433b8b6216bc8b042758da24662138d1710a0e4592115c65d19cd07be28c8962838f0c5c4a741b5a33e4eca016c0390059018e0df806280bb0ebc2e592d880a7017401881c70119001e00382a1036a014c780829b1d6e07bc90140538456001c14d82a104b21c4413886e500a60cec3fe827486773afc3fe877b0ede3b1213ac7890f061dbc79142718ffa1fec25b8c8e845706d4003829b054208ac3fe87fb04b237546e38dd1096e1c4413886c0836b08ac0da80070542375414d8dc70ffa1e0c4328dda84e736043b68cd484e31b943c48dd8836b06d4003829b0542014a0f7c7fd10c906d6003829b0ffa1fec379850b036a12d4375936903de1ff43fc93c104e21e0c78a8f251e4509c63fe87f91d7e3c9475c41ef800e06d445e870f053624b49a7833b125a4d3c405810d1d1906d69f181b51df21ba4003829b1d6a1fec3c48ef50f063bdc0e6d5f129ad06d6003829b036a3ad40868e74836b001c14e81b50a161bcc02e829b006a09bc74b85ab118224b4499934f26f2537454d81cd1d66043473841cd800e0a6c0e68e69039a04246dd85330cee19343f8885b11da1e242a641b58d8e142c2f44067809e4fda003c067000e0abc74d822b1b8a04347314067836a08ac00382af1b8e1e3403341b580ce001c15781b5111a23f4138839900ce09c48f28067036a1ddc49693fb03dd09c603381ef0a1606d43bb892d11224de400382af04e609c44608ec684e3001c1578067036a22449bc8777125a07bc13981090f1223fc6fd82750ace3c9a0f7c1b50eee24b44489379111a23f40338007055e07bc1f58271117907be0f783eb87324794289941c87331fec3fc83990dd21f042d3868f04df1b2428893f083df09bc13981ee84df09bc139c78d07d509be37a843704de09cc28a8eb6886f572471d427384de14543c48f0484df1bac21d842b0c5a18ec6b180d30b8a0c4413742719d723bf438488c4836b019c28981b483df1b143638f271e2e394c78441b580ce001c15781ef0f1a1bd402d8eb5006a1b241388ec70e2e1b24497893311fa4de49f885b31536169c71781ab009e0e5c0af811f1c8e06d473442718d921fec3fc83990dd21f042d3943b252650720f7c067000e0adc15788bd04e207bc38484a083df09cc45e894f062e3adc4608ec70fbe07ba1f5c6eb0ff61fe41cc87c10b7e15dc7174273917a24b49a782731d8a1c243838eb70677202c7644273923e382c75c892d0dea09cc6f581071cd109ce9a786eb27d2028c75b932126ce01cc723427180b64edc13882731e2909d637587fd0ff2) (ReplayFast.packedGroup 6 0x21c40e80648c3f1c8c35c86ab0eb257c430f87230f0e57c43be921891731fe42f4c0170bd1211621d88448423057c108488ba48a332a435c7552bdd21968ad8c0122e52116003830c905b50749af8282901704bc69d4803889e21aa3fec6730cea282a3fbd27504391fc63a094a480cb01945544571847e282a2b7c6b90d5612e425a963b0ade15c433387568f9b092c11f89a68323119c0c8479d88ca24223c8c64b049624523b7c1f10cd249b2014c08700521ace40e8a3e805300a40529467251e159435986b90ee2007c01280ef1c251dae23d88028053519c35c86ab0eb24ff49ac80288dff562c2514029a8ce1ae4355875927fa119c01484a9225a0642374c2890dcb100416245cd88aa1732361c46704211af63da83a788c20e9a34dc48528f518ee343893a8baf12041ea45cd890a2c7a2d6c017010d165e9c388f910d1099631b8690802f099439180168203165c7a081011f99165e08380fd1e99158e3a08ff88ac31d9425dc0e120b9099634a82650cba01942c491cb142e0d642ac84bb15511566a8f83be8977007c012881f14de116ca2f80f314624df473d89ee84ab42f412a91e8892f14cc2eb449581fa040479f43eb9e96041c7e542738f163fb2132c01700ca09943918aa884cb005c03288170e462a8200bc06504ca005c1398a6e802f099425b84b50a5a14a42c384950d721aac3aa80810d66007c01280170cbe1a443b786350cda1a1407883eb102e125a00bc6b90d561d5400b8025019a12ec53a8a8f136e1cf405b8ff90486026c4c144bb904a2ad44e98249016e3fe43c38ff6892b1ae425a84b70a521acc3b7865d0ff214b4040858704ca007c01286910cda1a0c34280f107d61fd440f876514ea2a044f4853303d603842d69081270e29ec2e6947e87d72a541f58a0b06b6553a1f5ca95097212ec6fa823d0c861a145054273903e2aa2132c4130d561af41328685090a1a44252865d0cb2115425f426584e6007c00b8025092a197432f80cd01e209945028ab513a602dc07082331f8109962ac8273092a197c34a8265002e0094066881713b20fac55d4559892a197c40b89d90466282a25fc7c10fdd125634884130d061acc35e849508b612fa24ac0250d22007c209827301e257c434186b90d561d5424b84950d661af43f787ed0f423c4c22c88171576282c4ec82332bc1125635986bd092a115c25fcf130fd9125e56f8a050eca03842ac42738d2a196c2c3869104e61a1425f44958e7a1cfc50c427380ca4df44f783bf04e50fae05b873d1ff109ce07090592be21e72086c6830bdd019600f801709fe043404e83eb021a019415f935880cb09cc25a84b71dce019428085071de20fac8ae801f004a10449ef84a906c21254341952124da03bc32f907b2c7603f480b449580ca140425a8507021a09cc1f5841109520ac48cb849727be1acc35e84950bf6173c2e8920121fa075c37490c107063c4c22a8a4c892b12d403285010a0e0fac35986bd143e1fb478984592c76271c05a901684e709cc27f858c87db1214a0443eb892a18ec24a83eb0cba2a3c40b8a9487d7125403286910d06139c54042658d721aac2b0859680cb09cc24a810d07d60afc13283ed0ac6019231dc4c3151101961f686ab04ca019424a86b90eaa29d42d6869a8ac71ae435984b70aca1dbc54a876523a24084085916a87db0fac27f810d057e007c00b863a84cb09941f64499a39e4634176900887db0fac24c810d0d660afc24a86b9096e12a45098359152a1dbc3b291d084cb0fac24c810d057e09946f9810d07d61acc15f8265055a007c24a86b9004a0fb4517877301e61da41a983ef81c641c21f6d5ef084a57c4946426587d60ae4086406584e60fac24c84b7096a478c08682bf2386125427f801f002e027415682b90356464c03290fb03ae42fc1c183ef11764bc413282e905ce47e4361901280cb12dc25a91ad076a01941f688b90eee4edcaf891fa87d7125408684ff096e007c00b84b507d647dc04e81ab0ac60aec15882a5092e464c8d68315217e075c87d9239076a4cea2b1c4b5096e0fac2b191c28c774d6404e4563896a12dc1f5878d23ed10de2038bca87d7043427f801f002e027425b850d07d6466c2868495021a1aac25b8017053e0ac421b827d0ac6284c31d93a12c7626dc05a901c8c77284c25b8017004a29d406780b92039158e25b91cd236611543e791ab096e007c01280ef20fe0c6407089de886f12dc28691cd236610dc22b87cf097e41fc0829166897f007cab14437896e143421b863b203910de24a84b70a1a105c8f5810d096a12ec21b80c9097e430c95b85af14f512fe4db84b703ae459c8808dd704960ed44f48a8923e6297221bc495002e12d425d802514ea033425f8d2114f50fae25b850d082e47ac78084b51dce09cc24a810d002e009436b803f086e46cc15291cd0dfe1b9480e83eb05ba3bcc44392f522ce158c53a80cd097e4afc53d45638a7a03242b184cb1bae49b430289e90d0a2a221f5c4b7002e00941f58a128dff12dc286810d082e47ac21b86ff23650fae17483eb019d1bfe15284a88dcb12dc15291cd0c77042c8b34437807e1b5c24a810d096e10dc44288871cc24bd431d84cb0a7a18fc139463b835614342d783ed21860ed40eb9100886f00fc36b84b70a1a09cc08686b90052)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x283427f86bb0d6a096c12c83af0e46289c3b8876723024474898917d0da21bd40008716852f0f841b0872329a9059e50880b3903e289a002c3e104b6097c1d780b302ce0f5c1ea829704b2131c00280b5015e005412e801d04be0b8421f837d06ce027417d84b50b660bb47b38743011613823a1c73f132d16ce12d8259223644bc7ba880d11224de4687436784ba0b8412f8259098e0d9c21f44c79cba0bb4058436789fe02d405c80af04b6007412c802306fa0d9c403845f08b216cc2668085096a20d4176910d2096444c9b389270e8623642634927932e29541f48a8a906b096c00e82590046446c82d912f22be4d9c46c93c2900f273c39f91730b0e208c4e545b3802a009c334891686cf26ec4c4845f08b229241f48a70852f02cc1f08167075e001405a86bb0d5a0074170875706fa3bbc93e4005816a03ec14b80ff0d761ab412e825f05c210fc1be875704b6005400e825906ce0bb4887910d1ece0014030809d057e148c88c860f22250df6230846708b626b4a6983e913650d9e12d8015003a3dd48a0912f22e6027415f80610a4645ec307915e85c31aec35682590ff2397c3ab82ed1cf90a5e0f981f101c2268a0b3c0af04b6005400e8259090212242438d9d06ca0b0ca6a8d2f0a4e0272077c365209d02ce05a83e104b6097ca838167134602cc077822513aa50544d540ef84b6097c12c80ef07460e940eb8a2305920a5c3ee83d6852f120413dc48706c903be05a846108aa273c4d9881b13a902ce0b380b507c2096c12f9507134609644d680b301de05940eb818f138619ec13d83d70f860b844ea89a303d6096c12e87f508fe086c43b887d12d620543b089fd13560a5c1a342e186fa0dec84d427b81de059422489a303d611ac243821b13aa36744d588770fea037c168883506fa40ca077c44913460f8412d825f04b208946ce89ab13aa037c168904b06f60192059c3e103ca02cc0b380b5135a03bc12d83e10892097ca8389a30d7600540138165031e270c33d836705da0b841bd83830b663de47ba8f5104f61ecc0b045b3934603ec10c8877134607ac35d86ad052e381c7028e0320be416c41a875708d6201c93e4297803a0a5a1b3c01d04b2008c4ef40ef84b2096c1f082c904be541c0d5801d00460e148868f6701f6412c00280ef25f20c5c1b3911482cf02e41f080af0d5a096c00a825f04b24bb4a29928f138e059c5588a550cd2274c1c2938d1ece0b24212872329da0f5454e93db124e16ca0b3c0af28a64bb41f0825b04be541c0d580b30172007412c8023075e059c4ec89d313bf3d9c07d80f12095276652487a31555274e12d825f0cd2438c9c681d7139b10941ea49c7815e4bb435686bf251e514c3e086bb04b2447c1768757230526de24089a788b249f24d0c0af29a64abc4c4438786d20e1a4c1c70323410d0e05c80b7173d07361a181cd0679252e2f58f98819b006400780cc928f25643e047538ea654ba49dc7f30c9e216249ac48b1279165e2cb94d8926319dc27385849257047c91848f5891623d2494c48306c248fa24bc1eb092d246e22c865f0c26246c918491f8b42064c2f8491b928623149be4919816a586ca4f49138b8a537c2e04911815e1f12000c92f125a4bc43bb934d000250da47ac685127a005c99348f39ade1f2a04bc03300b64954a1b4091812e024401548e38d92016ca0f8a9a918b028c02480169183492c212938c852b1abc1fb836d0d621a9414a48bd8cba1a1423392310c2652a449e93270146005a45dc4652536061c48487490d55058e38389090e52058a45cc2d3251a1094186484780ee4b6a422d3450b6e1f023d4c7a91ff113de34184f68ffb24d44ac44f9809a272427186e709f1005e00b924c8fa7005c59247cd802e2d2a3dcc01712511eb600b87ac832f005c0cb44c9802e13221ecc01707b10ef600b83bc8edf005c3dc4727802e557237fc017254910e600b843884f3005c13c46c1802e513214ac01705291ae600b87d28333005c0cc414f802e053a359c0172579058e00b81628d57005c360402b802e00aa110c6f500b61b2c01986ab286e1acc04683e504425072359c6cb27991aae37a86cb0605187e22a86fe8c230fdc98c45e98b663dbc2808f6c8b67143c28491588b6349745a18243178516b602384dc8b1b047c0eb8043108d15c62ae892a89c31cfc54e44c381c22fda25bc007087610ac1858e9510890c463b4876519e9070e3b487268383010c03681d7013906be00b8311061a028c96b41ad886a10a41d140298052433c7b581af214100a60e08f55035a3d72012c0132575007e65486071631005e2d684c3003e005c04381c30b61007e27085e9002e021c359801f002e021c3e68017010e1ff4012881d141500961a98017010e00a423d80df043a21ec42881130b62163440e91cb0b65007e270801f002e021c40e8570803f57c40148025003e03c400b84b72476162c82b91750af645921f8c3f126310c8e89a9187064641822f4cf810053005c04385e90052070ea3786110c0e070a2c6c81d13b115be22795f68adb11fca8644e1aa0617a225ccffb223a0bb48c044b59fe6445417691688053138401480170b1901960f587f508fe2732014c065117200a43b7856e8053019435c86ab097212d4313856d0eae15bc22d801728be00a2032c61f002e) (ReplayFast.packedGroup 6 0x25f44f189af148208c40968e24801310c40f98008821f0054013825f04b20e941d187bb02b5039e2c386948013096c00e802704be076a000c6bb0d5a096c00a801d04be096401183af0002100405987a1040e0a5c1ea8009074a1f341d4846108aa032c0eb8fe91fd6027436a84ff0eae3fe40b382e91fda0afc1b28ff7062e1bd4416400988020a5c13d820701020004507800903e6039c1be8a2b069a043c4278897141e28ac16880150046243452a87f905f649f4065845b2c490df6200827b052e097c12d8001040e020450780092a0e005400e809d06b20df4a6a852722790df61b083199486207c52b40e784b6097406a80e3145652ec1a3400993c2039c00480e101ba53dc52b40e793c2097c51580e705a211ec1a6810f2a5a213214bc27b040e020405987a10802000412c84810912121c61d8a4314ae27840738a2b141e0d5406e838c84f71004059829704f50bee0f887f908ce49f214bc7a1026d09ee103840104b6005400e825f00460274a8380f10802097c12d80b3040e005400e809d2a0e09ec12e825b090e0cf410382bf080202cc3d087ee84f709646ce827b01c603844ee427ba0a20e14825420781661004000825904b60b0c16487a1002a097c01183af0e46081c1b28317090e545c1eb82fb04f6032ca4d82970632452c2848f6a8633096418c8f6f222a074c83543198d5a17a428480d31ee109ee12d82591fd23fac7f78f371fe6074c2ed420784b6005412f825900460ebc24083d707aa0bec8db845901963fa47f58fef1e6e3fcc1c281d320d902ce200825b04b2081c240848704f6100405982070902121c12d837d07b61f7418c437d86fa005400e809d03560ebc0008401040e122424384250d6a097c12c81d7031e0e8c27d8241073e3fbc7e88ff31fd20e0c836439f802a008c065939f019d09066ce825b04b24494886904d048242721bec2070902121c200872306330d94a6a427b86ca0b0a120c38301cd081e05984010002096c00a825d04be008c1d783d707aa081c0658de51bc610fc7f782591fd200543ee8b3d1fee08b47e8839f03ae1d7a116c3832686072c989420784b6100412f83d507ae0004356801504ba007435f8023075e07c43ec87dd29aa2cf41a4822d0f7210fc23387c10cca081c10580cf04f60014120427b84b6096427f84cd063209ec892910d213a017c8934319a29e44648ae805f21510906040825b04be0f540b283d7002a007404e83dd2a0e0a5c138855f022e170c426863110ea1a4412089e52c722a42120c283140e090456b4297953a2a9440d8a6a84f71bd42d384ff099a09ec8a4911325fa428a103c5a704b6005400e820703ae16fc7f58ff7013a3fc437a84ff04f74b8c307422d84b6005400e8259004618b42158e5f1cc639e4918942f0d961bd40eb853d013a13fc1169297119a146473a40b38802000400a825d003a097c12c80231ffa3a0c8aa8e85223e032c00287cd04f64514059843f040e42bc1c18a0f06aa290a059c25b226612242438d9d0166417a13dc015004600047fe80cb1d0a0014741829708ce09ec93e429780460054200801d00023ff406587cd1d0a00148aa836504b2447c7428e830d761ab412e825f090e10fc3ab8207230642bc1c18a0f0e7e2952073c9e101be28aa059cb01063228b201bca0f12ee04b44d4400583e226da000c037000202d405c8005015e02cc1098d9d01ce109414b80df0802414214bca3329f626aa073c0370166084c6ce8001016a02e400280af002a00742009051229a03ec06f8f6b146626ac07389d30139039e05a80b9146626ac2c381f1015e4a3c1be82970c5a269a059c037000202d405c8005015e007401180b301e6039ca9f893d0c4e0df44d5840101c641421bec0af251e4a8c14bc29715222a1440c8a8a852f0a0c56d882715ad0a0e410881b15a5039e4d189f1140e4a3c9578a0110362792059c4250912268ca7d89f0806f121c35d86b504b6097400e8023006e03c455f4037890e000400281f3006e1aec35682590eae10045104037816a02bc3fc928f24fa275422d881f13650006200800080130d248de4001800a002450680010912276c6ce80df20a100060048a0d04b600148928259222239b473886bb0d5a097c1d783d707aa49f401b88810eee20348a582fb06a644dc1b2845b0eae000201bc037269a20cc36a914f0fba4552004c259000a444401b825b224a39b473886bb0d6a1ab435f825f075e0c5c24395170dfe0f5c004888d25e2099c9a691510daa17dc8aa4009901a0a0c140914b0dea002417d914f0a3e3daa002c0e7000a1aec35680b3142246dc22d875683b70f54077c1db07ad039e00283e104b6097c073950713b60a5c1eb8481090e28445068d9d1602037c077429787c2096c0738259052e0d9e04d95ce852f001412d87d9143a1ad400e8a1509f60a5c2739128852f0f8400280e704b6097ca8389db01c20f8412f8005075e096c0739507003a1ad43ec84fb052e545c0b28a1513b6287433d87c32af6086214bc9db04b228346ce80df20b6415482594c11019039e00283e104b6005400e8259075e25dc14b809d142a0b240458f751ece3da413388810eee20347b789232946039c17d82e1837e3d62073c9db04b63da41f0825f07ae3dec2439355141a36740738f42852f00140b382970003)) (q (ReplayFast.packedGroup 6 0x3e607c882503b50e7e119905c8003019400081db104a00021c4c471047a54e2002c6bb0d5a48ec2318755177d000603280f9082e019435a86ad0d7e4d649ef8005057e1fbc3f687c1231e33fca2d87db00020e2411989cf102e27521c4ca01102e281a14bc2970466280439f89da852f273c39f89a8800b105c35d86ad00ca4f7c3ab935906c21ad400a801d004e008c0f281e7052e547c3488f5b0ee203c431a81a9000a000406581010efa0e1e24a83ea852f005401386590cbe0582077c25b003a009c12f848101de0a5a004c00912f90c7e070811282231f1c088431984b6005400e82591b06535214bc25b04be175a141c7c7070d090639187ea83b7207c56d40f99516205c54840658cba0074011806508ce519c64b80f92a3e1a549c6856501e2546c9fe9359063e076c1208a7683b7119c32e8f5b04b6007401180f12a3652ec9fe834126b2076c120c25b29760d0411e8241103e28f2120c3512245076e53e8a9114e209ec51640f980ca325c013832e816707ac33f824080cb019400a80270166056414b80f903b60a0c4c6812d046209547e880b5016e286c8e58aaa8507112c14182550266084c3fc801d004608ccb30886910ea03c418c80e108ca534c7de4283846257dc2fe886910ea0a0a18cc25d04be0384a9c8dff19bd0a0e32e8f5b2cd22b3a07cc65d0f66171407c813483b702cc4b7865d03b626fc2fe8f5b138503e614180f8852f02cc32e8f5b0d22076c342897313ea17f44fc42838cc61ecc2ae85c684ab005401180cb23960dba07cc6bb0d5a3eec33184650eb102ce32e951f01661fe412e825f0d2218dc12a82830806523418c80f9090e0a5c21f8465000103e654886bb0d6a00740118a2d0ef203e43b680e920ed0c6612a823d04aa11c403284430cba547c05982830806523418c801d1eb61ad434892b30cda18dc3fc825d04be008c8a585d10b9e433c10d915710ea0f44467843f093603c42328349295e2c0218cc65d1eb60e22141c65d1eb6547c18c841505060e2653e881f159d0a0e32e8f5b2a3e0c6420a86b50d7e1f6c013801d0352095400e865d1eb61ad4959828307310df687290b484ab1974a8f868900ca02cc7ad8695003a1ad4959837d13f2268c0d58015004e09642128fbb121227d40b081330712100c0f181e7217642cc1e894cb0b9e139c12a4389882e0c62059c3e100ca096c00a80270166268c1be84251f7627d40b08133071227941f189e3090e043c4fc89dd140e1aec35a801d245a27ac27d877909ce1db486243898cba12047ad831886fb521c18fc9e5103e281a059c3e101660a5c32e87f904ba097c7ad86910c6e10fc232800106331ad400a801d004e1afc0d487db03c658240b04297a90e0a0a059c3e1002a007401384251f7605849dc869503c6079c0d483d1236e1fb4293932f239602cc141c23d046626ca059c4250cba1d8c3d080b284f7193424b410f831e1722032c06507c2197400a8f5b0d2a295c08786630f66251475487ee821f1974348868513c207ac3fa86950cda293c5258593021e119ca33938d0e6a02bc2b28a49048b1934120c53327a9043e1208015003a009c0b081e303525234087424193c2005400e802712f606840af832f210e08c44d6406580ca25ec9dc8a4f03b617f452541db8cba005401387b3192e05643fe41678cba547a032c65d00ca547c4f040658cba1ad400e80270d7e084c7ad8a4f00ca295c201841514821f6c0d48a430f8e05cc11e90de80cb01947dd8a4b03d6084c34a87f90d6a097400e825f0046293c2c9867b0bf629142c392b301e22924070864d0a66383c706907310b210fc2e8887708d6087a087c81f1485019622d8318801301940878009148626b44bd824502ce009c00a8159003a295c850812f1496421c0ed81a48013043c03289ad12f6059c013801502b2002412e801d04be090421f8485033e27840b48231219d09064bd86351c6604bc5258e71048e2564528406582ce0194120827b050626cc252801d004e12140cf89a302d2433a141c241050509ee120827b13660a0e40f89d484f7090403284a5090a08dc4d1424180ca090c032812d004e0054087815902ce4282032c0651339076e7dd945b05050196032881f12fd01964b7844b06d2059c013801d03b611ac2428483033e26744b9868112f2096c6ce823300ca4ca406f887d20ce40fc4b5831f078620520edc00924fa1fe41034167804e043c004801d03b6067c120848524fa1fe414b827b02cd0a5e013801502b20a5c4bd81d11c4d0a5e3fc827b87ca081a120c24107ca0f8c4bf424192f60f9c52141db804e005408781590012096c12e825f03b609ec21f824112f626b41f38a43090a27840b4823121250906013801502b20f941f1896f12fe12144b982410466424a120c3e507c625fc242897309060ed4119824084f738ac1da8e2283b7076c1f283e312de25fc099898d28de081e4ce8817132d076e0878167839625ea004c015003a009c0f981f1021e0564004819f02ce076c4bd89e1135a05a41188e4083b7009c00e81f30012067c31b863d04b6005412c81db1d3a3a447248e3107860e247718edf0fba2cf476986f5036613f44b98ecb02e626442f785190139076e12d825903b60e0c72183b51d1d076e71483b51c41059e01381f3001200540f8810f02b2) (q (ReplayFast.packedGroup 6 0x45e49ee80ff1ffd17662ec82bf1ef51766018857ba2f241849ee80fb1ffd15062bd9186806342c4018807300d601dc03a90df1ef645bc447913480634c0c018916e898b0acc8a340318a82448415c8f7b054244d485881c9006253bc172850921be172c02d808d10820adc2624541a162150489a82a7228e45e49ee8fff02120ab47bd454185be01748a382bf1ef600ec8bc93dd1ffe0724284805b011a52e4420800d26ce004475440a180ba451c15f8f7b006601cc03b90df29de45ba02ec05d22de02847bd807122f2125c8c392eb0f0645fa050c0a10a8245fa122c103048a4182050c05d22de1e240508783001a0c5ca7a91868bab14548bc45418a82150e08190608a83017416fd16f048b4be48bc40a1929e1ddc2ec405d80ba02842848f7a81430174050850122c502868bc80a10dfa01a4122405d81421bf403482df1ef645e402e9163048b532c9ee800d1ffe1b7c133405d81420b7c7bd84e5048a0174160915685bf45e416f849382123ffa16fc03301424f748b186d705be220446c810304ea4d349e19061001a0b7429e85da85bf1bf40348777276e0a149879186814345fc2ea82df1ef6042405042dfa2fe17543c18e871d1645e424994031102221c3c48777269e4bd400689510f4e532c33b916305be4c2c2a18541270e164ca1a45d58a0e45fa249d17f0a0e02867ff86cb0dfa01a47438e8b0baa3dec01985d90eee23bc4a79061062e028c079807321be124c050808c8bb300cc365888106b24d322eac6cb234a13ae3bb885f12a2418202ec05d00be42c202ec6fd00d2163444688e5286e01743d34245a2de0b0486f86d71d0e3a2c8ab88db076a223427588fd25e217542ec930b27861b143e482448bb74e5435394a901a1175e3bd91868b7f4c8486f45b38d920aec15882a522ae448489a896500be504486f90b10b1a24ba2a9c6330c624cb4adb962c8a3f1c84b3144fd8ca614cc31244e18e7a02ca263c46717e50696009800f034910c61fb8430897314242f544b5869e39ea1e4c6750791043e201810e87e31a1c48f42fb85f622f20ecc48107e1019e0ec8066893f111c847449d8d0235621d1c42f0745125e28e9264892b1fe4ad2443b91aa33da21cc44924f110c6243876e87d71144a9a427987ee09e21e4c23f07910f1e240882a8777103c1e343a988ee0eea1d1c43b08710e1e94f800086371fe4802425d800a03e412e8005090a120c18c8387063628021c3c817140e0c6e6ce80df20b90c6651d88171479097612a86bb0d6a4e2212ac00501f1076e23891c12a5505ee3da817a800b076c002831883b70974043400584ba076c17d808709060e8c1c3825d000a076c17d80870906367435d86b50ee24a3c057825b04aa002406f887b209a4174428831b02250e1e12e8005010e08fc12a41dbacda0974043800503b6095640e8a0683b700141d186bb0d6a1dc41c38d9d0012037c43b905d10a6076ca4f82551f8202dc40e8ab72396289a1d1c81d14790e1e125823f13450dbe1a680e30f210c66414881d15210c4e22594d884cb5674aca425da05e0002002c1f30ff20012103c00901be49d20edc9ab0ece27520e2c25d04be39fc740843e80cb18bc13240278cd61b0a00ec76d01d2490a004c675047e4ca2002c48508b649f2000c00107461ab435f806500121f0400e800512f6265c4c687a30c9e104c511834906c20d8c4bc897705a21d0c84889a11329007600a801d082604dc04e400580ca00041d180050d5a1afc00487c1002a009c0af841309521fbc15f80ef838a073c0e88f54806f104c09b40098746000435a86bf12b2516c342800908264a6407787da8013000401383a312b21a1431886950cb2001403286bb0d6a1ab400a86bf001205642e180d30fa6157401b40f1838a073c0dc8f4e806f005400e809d003a008c078841306320d8c14b83868013000400a801d013a00141d189590d0a0efca2d86b525661a5403286ad0da6034c2098207039e07447bf4005804e000400a83a3001211640ac800500ca1aec35686bf006e1a144a389590d22196c895875d0752076c4bd896f131a04cc1f541db8676292c4df812d07d500de1d18001006e0ff40774037800a005401183a30012116406580270002056400e8259033e00dc24f908712f6534c7f48fd107063fba01bc3ab074500261d18001002a097400e802704be46dc0ed8159006e18b4317843f090a067c2099087001100de00280150046076c06580270002056435d86ad00ca1d5c1d191b70d6a097400e86bf04be09647ad8691034a1f6c31a8637087e4acca5d848306de42b425c803683b70e8c34a91b7000a000435a801504ba007401386bf04be008c0f8865f0da6076c7ad942f0abe18d434287db034a039c21f92b329760274241836f0bd2436c6a18984800b0e8c000806504ba0074013825f08ae46dc18981f10cbe3d6c0ed81a50c6a10fc00e86b525661aec7c087790d7e1f6c91d825b000a4cbc24e84ff06de44c486d916b280e454a1b7c39906210c4e1d1845700ca097412c869506260d8c5df856506150c4e35d86ad04ba09641b7875506250fae85590af0f4627643a28a1a87871d9485643a980ca1ab400a86bf0f82138c19d8ac28747019407c41db8cbe3d6c0f88001002a009c35f89590d26057c48b85a5246210ac23185530c85) (ReplayFast.packedGroup 6 0x45fc01991350dea01748a3803122c624b401e84eb00723ffa019c02d002e45fc01986f322de14748bc403380ba451c0189163002e45fc364805f0f06461c8bc8497006600f60189163002e45fc364892f11fa50ec2d3892d269e00b428e916f036a00f499091892162437c0eb858d023e4b94890405f8062458c01f829f224100b602f9179002e45fc0189163005a3dec01a892f11fa4efc74b405f8062458c00b917f0d921cc438b916f002e45fc37a860e80b7016c2fb402d802e45fc031916f0de600b489a803122c60a7c154912122ae017c87490b1125e24b42c6934f0b7d018e307802d802e45fc016912105621e348a3405d8062458c00b85b322fd0166978883311fa1d0474b40538d6e1d62016c01722fe01748a380310b66458a00bc0171ef6014c0339134802f005c8ab802d056e4482016c053226a005c8ab805d057a451a00bc053226a00c48b1803500b2005c4489379298d005e02991350062458c01a801700c6238200bc01722de00b4890917905664be42a19146802f014c89a803122c600d400b88eb00c72124a63401780a644d440683b124460c5c46d802d22421e9c00b800d24ee1da48c3401780b600c48b1803504ae1b3c4749351002e210ca6340178cee437c12c803122c612b47438e8b098200f48588097009e20bc04f80e5002e4182016c053226a016c0189163006a3a1c74586d700b2018c421884111fa4bc43bb934f27864c2c7798269276a19341bd838122f200b497c916f244620343d382d10766164c33b8533121500b68c486db05ba00c48b193c30a7a4c2c9a7877700a644d436b8257095a3a1c7459061011a4fcc006802d05c61ce47ff963f25d645bc37e92230f4e2494190859311961e4a04bc595023a5422046d135230e0c8c9c9406380a644d4018916300b200d4a6340598062143c8b140538062458c1568f7b0a1e014c85882a122420ab47bd82ab22ae0a9c8a3825b02123ffc02c884325e2018c8bc4059820601642ea40638062458c1509121054e451c1568f7b011a45bc0848fff006a09d4779800d05ba1594a0d85db00c502361568f7b054e09148a340538062458c1568f7b0556455c15391470542448434c888726f2040c83082df0a0a014a031c54120c100c60188f7b00c645fc04682ad22690236031917f00623dec033c2bf0572451c02e912080c700c47bd84f50a4645e2019c73122dd00c6031917f00ce437c018916f00f64c0a018c03100c645fc0199121056e455c744805100ce437c1509135023e074c12c8e8d0a12025c8308073118a005c7ff80ab005e4fbc17288410b961ddc40683af0352088c2a7808d1ac5025e019912100c645fc08184c480cf018c8bf803322420adc8ab806722de53cc150913480cf00c4031917f0066448415b808102ca07948ab81d30dba014428b9303278e499c74993db003644d48c485a70d420de42b4923b02b100ce031917f006645bc28b93c7226a019c05092e880cf018c2bd917e806700cc89a803100c645fc155915700ce46240468e92806700c4031917f0a12088401986dd00a23a2474694ef0dfa437c8bc93dd0a423aa42a88fff27b600342a786d104ce0bb4a5c8881012e06ac3bb83af01f6488c83083170446168a110c03100c645fc36e805109be0236290917880cf1b540198d0f070a4d8a031c03109ea13fc03391350aee45bc379808d21c24624031912127ae23fc0e981bd125a455c86f934f00f20f2ca7192c6811b45e427a84ff0062157c2ae8fff001a018c89094b9035606f417f90de80c7019c031913480cf13d427f80310dea0884046884310824bc49a782af099a45e428a855f0aba45bc7ff800d2642099c86f806722410abe0469379126613d427f803121c24624363941c811b016c27a84ff00620abc89086cb006602340d591790a2a45bc0de90df023e0bfc870918911fe24b4441877700e6577c4a742ff823e0144266855f0ab6245c99a42af84420abc8a381091ffe00c411083970ace00341578789228d088627a84ff22ae124c1109147224217ac2eb8fff05fe15a48bc855f2802237c06845eb8dea13d427f803110824de43bb89332472465486f9189023e4384a53923b0e39175e01784ff298d124e24983490e2a020416545d5a1be2314830449380c60d2438a80810599018e2ea91470aee096c14e9157092645bc379808109ea13fc38a85d721be14bc2af80630b4e50022ebc031118a150a2eac57722de1b140e993d7053644822bbc5d509eb00c474987150fc900c62f591470aee455c31e803122fe17ac8a3857722ae1b0c2eb8f7b0a2642c436586df09ea44d236fc5eb228e15dc362c2a322ad1b0e37a85f7854644d22bbc5f722de00c48bf85d71ef6144c2f59147216215dc890822125fa08b489a86ef075e461c19982988aef00c48bf85d71ef617dc8b785130bd6451c858829b226a1bd42bb937912664f040068e5322f117de85885d71ef600c48bf85130bd6451c37985f722ae014c97e884122421ddc14d913524460c5c3b48775230d17de018917f2162175c7bd85eb228e17dc31ec2af224117de0e493d68baf17dc89085d70bd6451c018917f21620a9415d91352732455a307d3b12269175e018917f0a0e45bc8bc94cb092e175c00645f78bd60ac48a345eb806217663c6917e806317648a3803120c2)))) (q (q (ReplayFast.packedGroup 6 0x1a4432e89d0870f1d9433e87f5095e12c412a88fb0af9016e02d802b09ae170a13ac38704ea207c55c83b18cb6547a1c3c81f070e08f450443ada4364b6c352800f09bd0e9e1d386090c062af21d3c98f0bf6264a1cbc29514050e1e50484710529065e23187c5017a48c40618196870346d42f787d507590dee26d89ff0dce179a13ac81f04e90cce02382e580e2027213ac82515ba0b9413a865f192e2b242fd8f5b15a10c9e2588a65146a03a488b8f5b15790b9610f8aa684eb207c19389d6843f087c3428275055f1974348427584ea207c13a882515b9087e10f8a09103e09d214bc7650af909d613a869484f319743494275843e161c13a865d052e2c3c39a816713e628243fa867d04f207a41724279855e19f425684af09624a8c057876504f2152a157c21f2a3e269214bc21f095e12c45498a7313ce1fd433e87650afa23ec14b86550dd626d214bc8bf095a12c412a854903d202bc94789b484eb12b425784b104ea2a34549829714e509d625984af096209d44f98ab3157204743f9867d0eca26f42be81e90cae50d213ac4ad095e12c4157937d04ea035432a80b70a9223b447b88f910e615fc33b867d15a22b74a9095eb0486267a157c4ad095e12c45018a09052f194c39e87650cfa151c13ccaf50af909d608e82750eca275a13ac4ad095e12c408e937d13a20354329873d0b022bd42a3421f8d2a161c13a821f052e19740f584ad04f22a4c55c867f083e2c3c157873511f60b9445f89d70a9602bc9514327895a12c424f86550a150a5e238827984f20a5625784b10cfe0384969953884f3087c13c823d152509e613a865d043e19fc3ff80e70d222ae434182af11f6240411b823301c222fc43f8296843f0a54340847f04ea19743ff84af09621a542c380e10afe240443f94f7043e3d6c13c42958d021fd413a865d03d612bc25880e10afe23ec48088bf04aa21fc32a864d29ee08dc11e83271eb60a52193c98114f251944da4323a7a61522172c4b30962195405b93d484eb09d41724321896612bc3e385dc85cb0b9425784b10cfe03842bf890110fe53dc56e42e5846e0b9218cc81713ad0b96172827581ce19fc13a87f303d60c0e25684b30962194c42d88ed289d0bfe32d92c085cb266456e82e50d2a161c55986550c9a274456282eda31e207c54642e58fea19fc16f42a390c620ec15142e38c8a1a4216fc1eb096612c4431883b055f12bc25882a381c215fa150c72510c50a5e14a8acd13a2266444a84590a6a299a14ac4ad161e116c39a854b015e1b4c4e28971112a14d44d8427995662abc44a816b047a298c4c5948d14e509d640b8ab884bf1a1c9f2425d88aa4daa117c097045d096e05b8421265109661b683a684af15442de931684ab12c42598858848b1d1c01c415b979a205c5e7404980921f9c0ad422386ba22d2076c68501da4c9a110c55d13fd076e339867518b5071e05c82d1069a56141f541c588c64e320dac1b5038a2bac0998b50838b04b40988bd0836b2ec4596812f1a2900c61c1933e80030004018402d800200b20d7c00111890246000809082c700040b14199800222ea0cbc00111e9053e0008294823b000448d4109800206ba07cc0010f5903b6000819681cb000426440b180020f62050c0010779027e0008430812f0004393408d800209e2033c0010929018e00086b880bf00040cc405b8002053a02cc0010d65015e00086c080730004355402b800200aa002c1b3039643aa000c00501f2104c07c8001095100d63d9961c80470b44b0940158886076a000c00501f200d4002800115a6207456d4001806a001435d86ad002a0d8c3ab80230002121450082370466265c1c389ce804707cc01c4001800a00d41b0801515b628ec35d86b50d5a1afc3b3877100020c9c50080df046638744d389ce800317340004015806a001400a845906c22b6c35d86b514761dc43b3825d0389005601a80050d761ad435680150046273c1b083630eae289406580b50ee61ea201ac03504a901164118086806b00d422a88230002021a01cc1f1052e02c201ac0050d761ad435686bf04be096440b8823010e00d4252846b090212142418a69140e0c6419381eb01be00041d287a10f762b1c32783630fe61aec356825b0eae289c228873f05a2201483a90692c1a255201ac409000100ce245831a8063116c1ec402d81da03ac01581971cc9005e16580450589003600b917f0062458c2868033001a00c400b852d0059003601c91470062458c0198f7b006a005c8bf805b0dda1bd437786c3226a461c8ab833300fa133c0e9829925660a6c00694a3224253e4830805715360164421405b8062458c00b917f0d920c0c00b917f0062458c0198f7b006a06d48c48039228e017c830807700c6019c7ff93ef0356074c0de81c922ae437c858805b07360a8c08f9135129e50dc18b83af01e603d49638011044617840af94ad0ebd019e01c914700663dec00b917f275a4e6c0e3913480c700c48b1801729c245fa02fc01722fe00c48b180331ef600d40da91890d92017c13785a7279a00cc7bd801722fe00c48b18057077242c407d8a9b1ffe06ac0e981bd0092455c36690de80bf005c8bf803122c61b2494a405d985a0cba01ec68f264d00e600b85d88067005c8bf803122c600cc89a9411005a45e428e916f002e) (q (ReplayFast.packedGroup 6 0x4df406a84d39f02195c40b950b195912ce25984c509a60fb208ac08b0229134e121801101ea1dd418884af01c2134c1fe907709ae21dc42981cb2bd1135ea7b87cb19e9134e0d1904702d2205c6ab40118cb61a149be89430b9a01cc4ac869301e61dd4188815d0b0e0044856809d036a022c7bb44b3898a12cc268c8171b45133e096812f1a49132632787a30249131640b8bee898311dc0b4812f1b4912ee91a94688967090c32b95eb016e1cf4ad744938926125c1f686d3015e11642598483095e129c1a491b7046e205cb0c8d56896712bc11b80f50eea0c4425d43c786c60f1a258d27529ed12be40b8c5e895b14a4386891c892f205c6c0449581be044c426884f10ea22fc863932889271bac1f644318cae442a215c0972c69108640e8d80883f207465643ed877a021a1f5c81d16dd0f6640e8db4879708fc1288afe877b20744118db48773207462f43b3891624d4993817f012d0e9e92781af251d0a8e33f82a2872f1b4c171c30507550a8e3b480e906fe1f2a150c0130b490966278852c849b0b4c1ae8752848f0d7c2048bca84771344a5040a784b2207405382590476091c1268235152628244cf9503054108ee12c881d04b20a8417180a704b2192c22d946f054621bc4368873118624141cb8ac9074e2ae433395bb0ec629643d0823a874f0ecc0534397814e096432581e9096612c43fa86730c490a8e171946f04b20a8c17180a704b259841cb8a5929fe1024add87b50cce2ae4a828a29030e1d242fc87e906422b421cbc81d04b10b8e1cb82e304b10e5e414825886471f543f443218faa1f4401c430380ce190c16fc72b121108ee05384ad096604cc2da421f881e1fa2053c21f014e021a106c18b0189029e16f881d014e208c56e8ac90c0e18142fc899f154e2b4411d820c85db157c14a423b89de19c45648647043e12b425984b1249e4a3c09e80af018a0c0c14a858b11da3bb4775885a841b519c25684af251e27243459158818b02fc062802a814f208c0538c9715b9029e4118c97014e280c17689990476280c23f8396814f029c566860105da2662053c0a7153e182c4cc820d084a0bda12fc0a303c25644020802a814f1a1c46f85990cca07c412f92492462170c10587b7084a10ac2698845264e029c02f425f8d0e16640a28155064252b402f802b09de097a190c6870b3219940f882292496230402f843324d10c6634383ed090a4a3c92781af264d0c0e25693331571089e2458097044d0b8e40e8a9285bf20744eb42a3903a2b22150c82315b90a5e02c86f8852b119c33584f9004e014487084e30dc6131a12cc21f010d09561fb8258843f095414a821f052e095418c42978bf62a9a13acb930d21095614a8297054207a432882a30bf619e43fa8255120e09d414a821f13da250c0b283210bfa297c8f9898685470a5c33c87f5052a0a8432881e904aa21dc151886904ea087c109847f07720b7c1df89872a56598452f9475148d0b7e14b85fb05290a8614b83a7052e09d414a821f023a0ef4171865b05be0a5c14a821f03d617ec2ac82a085c70b7c14b8295043e0b8c19183030bf62a5a181c29704ea0a5410f830303d60e9c08e83bd8bf627b21d3c295043e17ec4dc4303852e19e43fa8302864709d425684b115662744369811d015e280c2a481eb054623b2171c2970cf21fd413a82950b4e087c25684b309621974587873513fe17ec2ac8a971ce63cba16fc297052a193c326821f0bf61a5454f89b91a322a5a14bc7f504ea0a541718297138a0c8c16f864d0c9e2abc56683279a321a5216fc2e304ea047416f89fa852f1fd414a84af096207a4328867d04aa23ec14b42a3896612c43fa867910b509d614a82e304ea29fc10f85fb14d90a561518275052a2a4a151c295064e0e9c4eb81e90cb212cc25784b112b251bca8f866d15ba28243f9865705450e9e14a8ac8864f0a541938ac9231e087c4cf8603154d0c9e14a831985c62b4214ac29504ea0c6453c89b504ea325c1de4319852a0c64342811d12b2270218cc3a7052a087c18c89ed13ee26948c783ea8633087c1e583190cbe11648c7925b236e0c9c54c4319852a2704a37831887970e9c14a8323043e11fc25784b10eca15f440b83cb131e51bc4cc43cb920221fca868603077d0e9e14a82e3138a2af464b881715990c8e17186790d02271408e89fa852b0e9c1e58323043e0f6454c89f7052a1974a43948d064f120c193429586460a521ecd46f052b0a5440b8a02852b11fc119829486471a143fa82e312b2547c55e865b0cf20c8c55643a787960b8c10f83d9074e2a621ecc2e3043e51bc4ac8685083e11fc11983d90cae0e5a1ecc1e905c6087c1ec841f93f627b41f5c60312e90f663fa84b309621a0442c88772cd10f2e13a8a7905c609d453f8679095e12c467f89e708fe205c54687b30eca15f4480883b10fe25a41dc889f102a260452d87c308061fa21dec81715190ee6118950c876712b425880b70caa1522150c4b3095e12c414a80e10cfe107c15043238caa0c8a18cc31913a10c8e25684b3096207a405b8322870f1e1c8b442e38d06310413a838715261a0c7c1838705c62ae44eb83b3055e2b721d9c1e9095a12cc25887f30e7a114c2a388ed1186516c42d895b159219fc5f38a090f46173452c43878d060b8c1c381e9102e) (ReplayFast.packedGroup 6 0xc2e169835d061517860718cda8727001c1c944d589aa2d041f18b34842318a42d082108bb71c6438f8038845f122c11744d587ce0fa468240f98b3203e419084d51cdd1766169835d09e5175e02180268bab057c01580bd004d16fe20082c28a7700842d0853a89e7118c27945b38c0a35a22a3c0bd0a8d0c6e1b9831a8b5301c493f41938d0e122c92593270326025a203c4070f4a1ed4a7f9359060230ea2d2c18d287d165e40e8b8a8b2b207461f458d903a15fe4118c648aef20744118b7487e30824a4c81890be60fc48da80770c5200ac05181c48ac701dc01544b3906e12ca2a1c81d179d12be1258251087b207457943cb830a3e0412c80110796155433783b92396125c12d84ae879706140088485087909661e58011030a526c3d5935927fa19ac951925f290a159c22d8535052206ec3ed8259098f1a54249d2990b11096612c8087092608fc1dc4291882a493c09e866b2546000414880c4892709640c283cb0022521c241808707724d641a4866b254602bc2b14053887e0e5498684c70d52014a1e5c011030a4044a37832f0cd652149518543185a15940578259192a124c1e58695010d0f2e1e583b90ac7081c2574543830a0044171c66b25460b8ca42450b851a0b1a277c01b001e057a275c81d1b5112be40e8cf4887b0d8c9554259802202940c2c1850a8609642578bc9046630e212cc1850a86096411e84ee84b3096400881850a86158c61c8237169251946ba928f015e52a4233865d29361ec4a338d81064e1cd49f9843d272a1fd46b6864d01c21d9405985a920f909660c28011251e493c2a18563247602f4275823d049e096457f44eb830a004494780bd2476158c9278543187208dc5a48259a8ca015c09e82950cba066499780910e32096226bd029102640aa1ecc0e10fed0a3e33196090e8e018a0c2c28f030a00441ec8543239613ac1ad850b09ae02d440f95a918bd150e00881670ac5135e40f8cac87b315dc147cd81051e2f240c285630022472c1ec8c8d016a059cb288c38851f06142b180111b021bac8e58c3907b211fc14741858022158c0c2857f09ae150c0b384ea8a8740bc2a1881f17de4c540b38c5e8aff06142bbc0110ac61bac275835b103e317c147c28f2b510e7e2328fba85f7122c17d41859ada061461c8d8106ff038433f96690eca0dfa0c2c1851ada158c008848b05f62f2432a80b70cba40bc686831310de230ca3087350e8224242328c8c830b33541cf8d6d0ac636043b3867d1506038c0c29353191a240420d88550b2e57e44888bc88ac704540434547818600aa2a1c44708862ed2285c81f17dd135e40f8da289a31da42dd44c58f36049c2d2421587ee085224bc81d1b4510863a78749007104564148420817f1da49c34011817e004408a43d986b20f62008c0bf069200449ac8496895f092411e8b84892f02fc1ad849689270d4c1ac8c6c807b05fc09e803c87b30d6c646439f86a60d6c66a40bf873e02fc2498cab00220f645f684af1afe36d4262832919e5131622781e905a2131462e823316a513163b3847d05a21fd4242937d23e603546aa943306d251ec69544af817e150a1ecc0bf073e124c6558011253e34ac1ec811d08b236d462e84af235633ca257c47f03d61fd422482d10ece037ca1983690a6a3552249c01127be0f6605f85468407112c101439f817e0f646d840bf8aee124c05f420580da06a205fc0bf040a1dd407a850b06220e7c2574205808a0ec410243ed88ae0d8c3e742058aee011405f8205102e195c67a8da318be1cf426b42058022105434a84530cae07e42e68fdf19fe115c1f684d1098a0814095922d0b111316439895f102e158c5f340bf8aee02fc249c329002102fe02280110aee124c1d8869501ce1dd407a850b062241741df84c50da63d7c60980bf0abe04f4015907d011e212a249c045002215dc24984c5231e4a7c620866d0a16134418888170ac634b4226938725962f9a249c685023a12145d38bdd28522564a3d845717ca2ed42498b988af708cc98a4577904a125a2b1cd2d0f4636a2104c463041110de1af84368aab20745f7454b8c4650ca285c0e101c63042282d3ed293d124e3d1862087db0fb405c80b717310fb664f80b517b900462498011022b0d6c1ac83531afe32ac7c08cf28023124c2a383ed09262db428280110a16045462e8db508fe1a040738d930116553208acb6d0a0a196c342811d26fa2fb406a86931f02161c6558d932a16045430b8615109a23e42c187651b69141612785051afd00462498543092635fc0088c5d19e636d41c6887b10a2037c2858b6d07da03d43ba81151c26161c6c9401187da142c2498b6d023a0042285c4930a16151e6bf8543903e36d22a0c26b0c3d142e1f6849316da141428583490755142e2498da10a1631742a08cf31b6a32545f680b72ca115066da838d10f620ec0c2450b892636841f6811d26fa2fb406a86550a163e0448a8caa8a17124c6d083ed023a2fb46798555100632aa282c243046e2fb408e8c5c89f3034435385628927209424944f58ff64c72277c81f18bd13ae239847118bd065e32f819685430a849ed40a7814e20c2259c0a70d45124e24984b289af02dc11984948967205c5b74493892612cc24b44d3a6020682259c3ed098a12cc26b84af0486038426944d78486))) (q (ReplayFast.packedGroup 6 0xb143ef839889e70a3416984f30e1213c41a087fba6b617523f3caf9103e2c1218dc2d3090e0c6a2d7c25b0cba16bc34887750d0a03d43e487690fa3038c82e45af84b611947dd902f02ba197494d89090e921d8c37082d3265e176c1ae95f30fa21f9c3fd878d0b5e42a23fdc5af213d1f9e89c878d22b91f4e2fa894a8fa32d1c40f8b688f9f1c6c15495e48f9b2ba45a3813316551f2658e881f16511ee61a9835b16391ea61518af884b7021c3d3825b0f921e9c3dc86a704b61cf440b87cd0cbe116408e8b051eb646dc5b781a30f522d023e6c0d11ff21f2e05c80b715c51ee63dc825b0f93205c5b147b984b6194c39e88170f721b4c08e80af1f021d0c58247b98f723e045828b2915e64df41a980b701aa12ea3dcc73d0ca63e043a180b715e51d0e594849586a6125212dcb7516c2096c3538b170e8602e43dc837f16051ee608e961e84b72dd45b08f81164e096c581811d26fa173457880d5166602dc8bb92330625096e1a9868101be096c2588af1015e1b4a3d6d505017656ba3d4c17321b11e9e3c98b4f0f3720945ba4793902e207c5a6421588ba08523c7cbe10e7e2e523c1c16d02d630a23bdcc2d2c7e06823bcc779176604c45ed4779825a04bc68f475387d2110c24d44eb829e1d4c3008607022a51bc275477388aa46da3a9c14f0c020ef2371c16d02d63092267c87d12d6227a20cc7bb0fdd0fde20c94d88727133c5da813117c9095616b86e2842b09ac185419d8bb200b411141958f6a09520a9d4a923ae493a0a7c829003e1d4c36f409f8fb2121c0f8845f07ee053c1b6879f042a06749f58039032a027c3c7815300560e9416b83928ee320a499c476f903a2c623aec75d1926209c659475d9042206464845918b22216a00fc75d003e20742bb882928e62d3a3aec25103061a243a985190eae02e437c80d12cad1be6233866b251e52a49278fbb0df11d5e40e882919251d4eb36801e8ea31a2440e87508e670a2416446e3890e4daa2cac81d1a7d15fe4148594895f1cf45c44319903a2fd200fc6e3095e15fc00f83190aed007e2bf8ed1003d15fe128801e895f12bc00fc01f0dc615fca37881d1652181c678457f803e071e40e882319f5007e40e801f16c6071c371946f0c0e367a00fc1c7103a1b8c00f83c90e66200c2bf47338dc620740e3801f079251bc39986e3103a071ca37801f10062d9200fd46f0306007a399c3190d0f181c62d457f960a0c6457941c7903a1d3c0c1881d0dc61a24399857f0d0e1d4440181c7188e2fd23a8c04519651cce1e488231965071e39981c68e9f208c6d3474581722cc23a1c73d0e822c5a39cc73d0e82300a399c0d52c211cc64018c048da31d943b48b288d8b1d9460b42658492099227ec7f309f9069e1ad86d081df03bc0d3452b88c61b121cec44b0a550e4e1ce83928e57105c9164023869e008a12ec48104b903b624480ec850711e41414519843e4aa21e5c18307950cce28c833284470b4c111414f890e053a393c6e7108910ee222843a840f08fc103428382da0a0a392c6590ff91c7e227891888e711bc2398471182d1b8e41486e28e3b1cd43314717960e541457246ef90463362371c21f0dc61b7c3778715903a336a377c5430dde1c54401881d19251c5623293391f76181c389c81d1af51bfe0978d0a8ddf094c37746f9ab761bd6616815e8ddf087c9c286e3a51e119c33595bb1f76060c02e46df903a35ca36dc73d19651b461a9835918cd0b966318cda8097175c172402784fa013c02580268baf01042eb46cf8a22238a366c7d50e250c360d8951d06191b1e40e86b8842317cc2f692cf0b320842362d0b90a8d06b613581ad24e51b0e2cc86c50d860272362c0470086170a361c06d00e24f9235ad2cf019a1ad2360c55f061d1afe5ec860517d51ae607080e3182d1ace34585f08307060c35986b909511af68ea850d23891aee344923c8d73104c0c146b58fce067a359c36303051ab60f390e10a5914a6294852f0d57011c66b468ba78a17b203ac07500d60b2a0d3c1a71ea2072c7b5467191e2074c0e58f5285b71a9416d462183ea4b9a2fbc41307f112fe3ca84be85270c843f6419d852606742e445e196522bdc1bf8b208b67563c2f0452b86d204b463b44ed9ae220646b943f18a2614347cd41838306472c10fc8290d55060e4148183073e1aaa0c1c8290d56060c3cf87b508421f5410f881d1af6181c5a741838d12162c4148bb70d16060c40e8d7316e21a3c338853310d221bc47c885111865184999878b0efa12f462781170afa0204272852a830720a4344858b0d561a2c2fb866b03320fc440e8d7b187e038431081830be613b42d94621a49e4a3c82b84ef26f50fc635594670e9219ac2fb81f10ff21a1c1f886208d5720744118d868d4703840718c0a8d431ed435e96412669108621094fe85bf2074629406785be019a349c599296103e63ea80f88d1f35ec6899661179d19ce6998daf2cc22fd2337cd6117865984683438183121a1c1c0403385a600ca323c04700a2078231ec7c10fd51896295852f0e3e138a039c0732585188e23192308c1f40ac7da80fb211506367d78fb30ef63ec20c1c18d0306183a310c53b065d187e16494010a59183e2a3928e8bef19ac3ea8198838b151c0e241dd8c5207722f5c7330071179e3a8874b0071) (q (ReplayFast.packedGroup 6 0xf243a847318a7a007c1a2881d06860d4c103412585be19e4022858d0a7a007c3778125103a1cc45c546ef868a163216fc2df047e1bbc16f867903061eb440287fd0f9520161a2874f903a1d3a3fec675265221dc429949f103a32923e5c81d17c51eb60c18675274255cc994875110ee214ca4f831990460c62377c6ef05bd1d76411881d1b5d1c56ab985768ddf19e411f81830dde12d43a846efaae6053a16fc0450dde0b7a0d7c1af03c91bbeab9858c8d371da48ec46798cf2011434d81c720221bba34dc69b008a1c543d6881d0eba101c67d475d8eba1eb63ff81c68ebb1d74363864b103a542c639475d8eba20745d6475da022207467d471590521c52377c23f04962de234dc67909a2071c1f6d57309d50116414804507da1a6c65b95030ddd1a6e34d87148ddf208c65f43ed808a20a433c86ef0b9a0fb2377c5cd2ae61bba33cc81d1981134640e8b2887db13ac58e434f869e13420a4c8290775011633c8045029220a41f683ba808b05243448679008a472c27587ac8cf320a40a483bb0eba029440e86788f5b207459a4045903a011469947a9871e20023aec14910520eec209814910520eec0a48d010eba0dbc3b3c81d17751d7663c881918f50eee40e8d1282931d9c34d87671052052440e824b06a6087c3df94ff1af61cd41dd8c9309db17e41e541498d36150c207834527420524276875d0f52231c6c347a9868a1d749d08a8309d91e7e10f86670e851d9e3b385cd2b76199c37c47678b9a087a3b1c34d07751d26045811683bf11740ef4743ab76087a38bc40d0fd51be62758770869711141a595a085ab0b5429c42f980820be21ddc2d10e3d077e20787bb077636143f787e906e251220a4c14925da532406180bd0c4e0394114965d03bd19e663d836f177508e623882388cc311ec91544f383ce529c3f7405b8cc2016a11cc239111504a621381288027004c00781a887e30fc42794645a12606f47a845af9f5e141c7d144df80a2137a2c1c07b034115f60d2875e89fb003c0ac4373884e27320a0c3730282511226bc40303c9124e2cc891288f30dd401c443588060a3e733828e884303a43b48895070351e42dd402788ce19aca35802686470e04a4c42d9885a10d41b881cc83f74b4444a414d8cfe03a405f413f827e053401541258f3e1ed42078323084102ee05d808708f207ec09284fd16c5049624981fb024a4ee440b937d01aa047457887650a6619f405b858311f6516c2e6885316ce0b645994125823a4ee4a2d8f5b0b9a2bcc5ba8b690c8a2cd405b873d0249124e24981fb0afa1a0c40b82af09ad15f62d78493a91607ea1cbc0e301c22bda0fdc49303f62d8440b8b6303f707ec2498011072e15f440b8cff09ad15f6249801103f60e5c40b811d0df10e5e1cb8cff0b5d0e5e3698459072e02bc5ba86530e7a46dc5a080e128c2338444a41fb892615f438b88170b9a047400886790fea2d9c5788b330b2607a405b81fb05b11c5e249857d0e2e1ca640b84d68e2f124c2be88170df311648db801116062cfc310c76501c2490a2bec4930afa04742e68b750ca61cf45b48af30c422cd22bec0110afa16ba310c0b7024b1e8c09285ed92ba0b622f0cae102e62b9a2bec6d3072e02bc5ba8b690fe6133e329873d099d135e581823315e1124e0b3849315fa08cc576946f1ebe52a40b38afd16ba08ac22d87b50df246dc19791d727fa3e0459d832b164205cc06f83532079124e34b816708b646dc2be822b0f5616bc58786e103761d6406887cb0fb61ca424984d68b5f2bcc1198b048afb0b8c37c44fda772205c5b044cf8b2602ca13bc277005511e604380bb099e13f45be87c5015e15f45a28af9169e1a0407088170eca11e49c38c9728ce23ec5a38735117e1934a30457d847a1f9a267c087099e13f627e8167169a207c5ba44cf899e13f63ff87a6899f02ec23c86f916f911e65a6823d16050e5e08e8b04871b11e433e857d113e205427281850f8617b21bac487051210040318374858b19642e2425b899e54aa0b7c87f09f904461b48110826719543a087ac8177021c12d816f026602ec7c0902f28de0b145908b6315da2cbc5ad966110d221d41c6816715f90b1609980bb1f022c3c39a8167072e0b14579439782ce02ec7c080f50bc21d9c1abc0e30eea4172162cb050caa02dc3a14133961e0e5c05dcb0f04561b843ac8729205e51bca3986f902ba02ec5908b6315da2cbc5ad8767026642b205dd02f28de057406887cb01762c1c58c8ae316122c443b381331fad02ee05d834f10060b446ad816715c105be12d82c502de0d5c5868b45163a200c57486eb0f510d5e2d78357103e2c6205dc74115ca02ec38b435786ae05bc3e48803103e2bca1abc16f0dd61f2415187e682df0d5c5a28b0d0e8202e40b7862115d105be1ab8b4505f62be41bf8b4e814f05bc05343578b5e0d5c40f8b190e82207c3e58af30c431954b274357a8ce06eca4d87b10f560e8c2338c9705f640bc32e87f9249e3d6c1978621090e207c3f38b19166a2dbc5a08357002902ee43786550176554a162c2c5168a16be40f8b6289e747f42878fae858b096c2d786eb0fce0b141ae84f2858b1bac3f3932f058a13ce15187c8858b197494d846512121d242ed86eb03323eec81787630f8a3d6c18482592952493c8eb828d09e6) (ReplayFast.packedGroup 6 0x527c40e8c7a806f1b6c01ac037043e00d43ab8183073e045441486ce806b00dc414803d0ee21be410f8601006a061201ec2dd006e087c3448379012215fc414881d06b20294a33803d06ca336c94787752a761a6a052c81d105200dc048857f0a86094c325950b01aa029436785b30309029601b821f0f663eec69884251ad220242ff811481230b7401b821f06f220a440e809108ce519c0138735014a152c36f40a5806e105c10f8fbb01621c6c3f6870f06ce313a048c03710520d6411f8675043e150c05a949f10d221bc43a8851022e020420b81e502ca063c10d8115083a1b3c38e871e806f024401b946f014a13ac8e582608123029404881c70ede060c0ed40a5806e053ca378251014a0a4440e8686852300dc12884eb23c2000438d845b28be104ca37860706b220740f582d51aa6002423d838106d20f9443b87811daa27f2128c091006e116ca2f84d1069a053c052881d160a1da41c0414f829e00dca37869704a2098630384cc84a300dc22d814f09d612ac39a946f28be181c189876305a9053e01b845b28be024434b843d038e1dbc26887630e6a12ac0a781db8bf20faa0e3c03728de02443054037812215dc12880370ea218041e54037806e104c680858d08b2517c0e3847b069a002443d88a501be0b44192827f0702112443b88970cea02442bb82510ed6020404586bb0e460b24130877d05e100de34b875106b202442bb831904a233e443788510d2e1d4405a87490d761c8c0ed81c706c2104c08b8081059a19c4a53803683b70c6434b829881230de4344809108b6076c8c7866b28ce4a3c2b39503290e4d6424193fd02520a442c788612a8a1b1c8449057047e10aa0edc09103b608fc12595030b2d076e04894890122076ca37950306260a4c40e8bad17162f8c1e485f907962e7a149c1db103a0244a378313082a1afc2fc82930aa90c4e40e8bea83b70244a37950306de107c0ed881d062613b46024313acc221a443a800909da31ca0edc1db05aa166c189886910ea4ca440e8c5a8b3720746cf441f903a192c35c950a86df0244a37845b239600042558e670e8e0dbc26685f9083e0c8619085f6899b2074654436f8122116c255873528de10543b182d50bf2181440e8ce5052633d216ac81d19e1024620a8091231e496c9ac8d010eba11ac241858d038e002406f887b114a181435d82d527be1d4216ac349082a0b7416883250e5600dc13f94a706cd02469ac8361063210540e380911fbe115c14cc36f0ea102462c686750c96092c0e3932910ee214c1898201293e080cb30874f02561d44057875d079617fc35d84cd2c5a0a642cd859d01ea1d2c2f385db05aa1fb4048870d0a591cce224834d11551bbeb0583891a7d0f8e1f186ee8e630d940d3904e8e5b1c8c29643818012037c23d83808e2b03841e0c1130782086237fc3e50826433a324c06d0341152e1ac823f0c9202e4a309551063d0dde07182d1069a152c1bb46ef888658ca305c81d16d1165639a94a50ead00d640e860b0c0e35a401a8d7a831f05940c7821b08ee165236dc823103a34ca367c5f90e251b163e686ff0d5304b40988bc68d4313ac5af4227844e514a34ec79f077510b6b308d9e83f707ec4984235846a10b209fc3f5027d130611884c08c8b03c432246658cfe23ca172cc6105c9019e319806686eb1aa41ba4491846e12422adc35b04c906062388180863707d418d403383e600ca092c37902490b5606082d489d706ac27542578ab6095a033c62b00cd14ee0fa853a8cc31da45d6463981224944015462fa50e09f2149c45b0002399c25587470e320a4a094c41508b6009c947925b28ce46dc24189c9025106be0d781e68beb10540f245bda3562e82282c73f1b4d12e61ff8732892f157c2e1442b8ed21b120c0c47f08f6336a0a0c18102810c8e0b081f50b790a6631c92b6844f052c33291b10b861edc640412981361c8c16482990a59028688385d12415014e2cc8322807b014c609803d02fe10ac072403d8916089c993813d007a18c40944053891607cc3fc924f29524a3c0508467019e0b5c02942538496094c5e7425dab7618bcab994ff0f6a1fe43f487ef0e4206ec3ac86b70e5a09743ed442d8a0a54c21dcc6db1949065620784610ff204fc0ca42558e8a25b45fe413f86da4cc409f81f783ee09520bdc42d07720de40bd8f810ee110b6275879f07720de47c0817a87db11fc23b8b4087730ee41bc817b1252087a1dcc37902f61ed4b229573293613ac4148b45161a1fc457443b788e211dc59b4301a6b61a7216fc73d28c10a6e3e985f509720eda0b7c16f0cc105ee0928679008a05ec1dc857716be1c54a3794ff20221ed420484550f4a12a4216848118761a8418082b328020ac416f90d705363d6486586cf21a10ef635486a50fb50ee60bd8455236e011433c812507da172c0d1858d01be05ac3ba80f50ed2411a0bdc12502f60ee21a2c723059905ee3b8834502f613aa1a2c125068a0ee6300882927550d1633c90112ae613ac4148ae9168a200c58642df82e6178459d88031615049600f8045077208fc1e58679008a007c1dc812505be0ef41a2881d195a20744018bee85bf14f427583c91625049600f83bd2ae6125a00fc04505be049411f801f103a092c5c5401f8a7a1bbc00f412585be19e409281830e62))))) (q (q (q (ReplayFast.packedGroup 6 0x21d444a401599660d5400a40918d0a0eca03cc72b01361c8c0a3813d03ca01e40d48097126901e603c807b0c3d00566ae8c65022e005202bc03d188218c402b814b014a1cac1134057807a015c07386951a32304c91d8403003e121c8f985cb17e20a24929809100564b6c49b861305ae109c45881b70166039425c872127b6045440f94910bd2209408bc23d18c9045608a88171ace17ec6bc41159ad217ec6bd40e5856613ca059c33f0c5e0b0a02bc03d0806007c997805708060a2404d83670e4613ca02bc0570f8a082405e801b0c7102465f88116803f024401e929f003e039408e8459231e301c65d8cc103d619ec2c980b3197e50a42408cb502e61f1c070849d0252490a072c03d253e024400f8cb7103e3302059c03d02ce024401e929f003e519465d8593251e02bc66087f5180e519c1938735016632e200fc149102e00f407293590692310433684592852120436980af231e04740a4929f0122308c6948d050d72164c0b98895003e21dc6918897247659c463d40e5807a197ca8f8115029200f494f809101ca05bc0a7881b003a33f20b7c403007a494c02b414f9036306208ac03d0cbe4a7c0488d132a3e00f4048929f022a308a0a4c03d253e02440a4811d08b250a424080451a66308400e8d02808b4a7c1938044829300f432f951f007a197c94f8091029e039423187c502de48c40bb8c21029234420bbc4630cbe07c43fc929b28ce4c1405640e5829e069c1b2881f01c905be201865f253e015c3e2818b015e079403783db0fae06646108d1101be08f41a884b0829f00f494f8091184604546894149807a1f14057835108de19ec06f823d0fed0246048813f8dd600f209dd23b0b1102fe3ba83ee814b052c49b8403017d024604888250149045e92980c4817f050410681e2814b024405280bf102e305a05fc0a5007a045c05f412990ee21e449d88390af2177208bc6d3015e463c0488817022d04963e19298822f33c408b80e70bf6339208bc7f319e2133c67540bf814a024440b8cda814b029405f93df08b2024422687f3285214d42358769102e3014618836906ed02fe0528091102e30fa052c03d0122037c0528459231e1b4c7af80af02564d641a4853506c611ec40b80bf195210846a940bf8f46193c05f867b03d632143b4889503f621dc1b4895702ee22b422685930f46193c49d84c90b6a0e4429f8ebc817f0b44b1740a5807a024405f8365034e037c05240bfa57e205c6bd864f0b261f14057923b0fe613846b94091812202fc08b881f19f5045e048881f017e31940488115847a037c3ba80f5115102fe04880bf007a207c08a40b38c9a02ca08ac47308ce184c0578c1706b608f4ad440bf8122207c048803d017e119c309848f06a2519c650877501ea1ae42159070817f119c309848f01be0d4411e9467194255e2048c0bf08b2024408a803d064e049404880bf022a00f4193923b08b214d407a87750eda045c6018033185e386421c41178eda1dd423e80e12486320c709834f0b0e229c6a388c91261045605f8459012200f408a8117024b305429a86211999045e04880bf007a045436980af231e11643fa847d022e314462c864d0a6a30bc1b493df18061ce43994117812202fc01e8115231e116406f8535022e1db4921827b1a99045e0be8d50822b0de4022d18f008902fe04880bf2476069c1b280e581ea1dd43b280e4817f024401e80bf187a33646b880df06a6045495f94530d4e0d94ab68c910e8241ba08acd7104f635e2072c6a320e102fe947924f027a519c9828ca1293652a423387f906f207c43d5932f0eea02b407a86a3080618e405e81a70eca41c2056d30d0919024604880ad08b248ec05f8cb318ca33ec23d834d0a6a10846ae40bf864e00f2056c09124760b9461f8cdb01be0d94052c0f50eea215a048c0ad014a02440564045a8ae0112048d457012102968c780f50cee319467d8da7014a36ba056cd8728ca03d433b8c3f19b635ec6b980a58d721dd40f587690b26193429980bf1c3650d2048d18f06f200f4022c129265d00f60048086806f1f6409d403588ba0fd40fb813f06da4ab499882768067038c60a4009806a002410f803320220522019c829006a00dc004857f008a122c10f87f907761a743a187b529fe1be4313862b081e00f40c3803305a6498caba8371045e025c0e680e5060a02b201ec0090a8600d434e86df0496087c1dd859529fd00de414803500120eec344821f0f7e1c4c01b869d0dbe40442a180b7047e05ec20794ff0f6a11842c587f11fea1d5c5ef8305030e0c2416c83a4806f17e4092401f83d605ba004c009006e00f4ab9801f0b9a1a8200fc0370012101c0048929006e00242048035003e097201ec037001253fcab9823f02f600f421b8409032a115424184a30692404439a881d01222e7c2a58be28123024405b823f026658646424091994a03843c8403d801208fc0bd8037006a007c203840904b900de00480370b9a163201bc009006e08fc0bd818303be0f2c2fc875c806f00243a88929001208fc0bd8035024a19e411a83c906324e843a74009806e002401e803508b6517c022403d806a20746114009847e00241e585f9006e51bc01a881d1a51002601b845b28be00dc00480350cf20d4c94780af040d002601a8679001221dc42980350ece) (ReplayFast.packedGroup 6 0xc8640b8bd8838f071c19083bf0762365c69a8321077e311c5de824316721214a168d971a6a071c19083bf188e2ef40b38d471a821cf405b86a701a216248134321864a2ef46cb8d35038e0c846a38b0f0e6a0cbc8e58f811a82059c6628655016e1254613432f864a2ef463f80b5038e0c846a38d4906b2059c61392852b510c966cb8d35038e352462386d3184e4a14057832518fe0d64ad44325838e365c69a86d3015e311c6138d491f022c546624321902e35220fcc1f9036a57a468d42ef85de0e7218cc5330a910c4e182800884a7094c3c18d4a8613068c0da83bf1a86424a183c7410f1d0c160ae80ee840f0b7410342f58dee50f2002c005212a06fc85b42f18d8a1aa45d742ed849e090c0ad42e586a60d6c66942d9816e02e400e42d59ad602dc5e342458e9a0912165c3f30a990a663418278852711741b887af07490a462d785130a12481213dc76919f509deadd8c1a84e33ddc0de90da84db436c0df915284c307440dc90f8826b18a409a425d8b9e174488442538f0605a462640f181e219140e481b31eb1094640f882518c9092e3148f5a847f1d943b48cea846b1d943b48cda841b18ac864412187fa1f64090820d0b91089e3dd8724843f16642d0815e841b0a9c3f641fb8f7636b20bfc95902b905de8178c9702bd04f6119867b2a621dac43b808110a612840f3401d973e05dc00e8b77102e059c5ce40a9815210fa00ec01d027a2e4200ecb9f02fe2b8c0bb8817173a19749ac8f5b291a2e645c7801d023905fe0bb817f0d062e7c15781fa82ff2e645cf813d172205fc0fdc817173905fea3785fd172d04f640f8b9e823b00f4062c17f043e0d84062811d02ce04f43698b79016a2c3c07a877508563fec121810115ee0afc04d94cb205a3034286901882ff087c1b080c5023a059c09e86d316f202d43ba842b205104f634a811d161e0d8c2b282350e15047608e80c506c230541b1821f0762311c5d5848526fa250c1138243164e54840bf801119fe104467785fb19c648b41c790f0818b04741b18361069207ec67d80c519d20dfc119823717562c9c00a948b002103161068233046e2eac59386d31ebe005409e80110b4a0312106ccfb08fe083436980af2b51083667d847f041a56a2113c20d09f233a20fdc1fb06c6089a11acc2d008b08ac81787b3008a0cba113c45b236e2c3c11586e10eb21adc0dd865d1eb61f6c26341fb86c2116c11391b7046608dc0fd8bad008a2ca20fdc65d1eb6084c0fd8765072e2c6c9218b2283f719747ad845b064e039c2de8ba7174a1d9407081fa845f2c3c3a3822b0dc2116c19080b0844f0d8410980f50eea2c3c115845b0ff2087c1a48227045e07c43698f5f015e4c148db8395087e11acad4422f8ac22eb2113cb0f0e6a113c05a95a9063e107417a421f823a0d8c1b0834918e2116c5878c730eea1d9433e816717ee130c07a847f043e4224635858725fe1594634907d0da602c45c6871b04664234288950e843f31cc1bf8233046e2e340228b06823b0d841b1811d102e31ca10dcfd50396403a08ec8170e7e0d8410f84851b56311c5d68cc119fe086c08e8cf0843f205c3ff83610692087c60b86b9175a02d411984ba843f1164369865f236e02bc60b8ccf1eb658640088237002a2ca210dc0b5175908365d580b518e1082610481d303963d3a104cf5d0392425a103c343016a2f8a0fbc3b90e8214120f5c73917fa1cfc62841df86d204b41c541db8a4e162205dc5d122cd002600480ba839b002430641c7801235120cec00918ad06560048d76831f00246b2418780122daa0c1c00916e505f60048b5482ef00245cd414b80122f52084c0091b3103b632c868323e216646d685c3096e15443934075979a02dc6b8403780d6551a00fd2a106ba042400f8177084e0d74111828908021c8c03a82cb002e026c0168036803f0d7408485892542007c0a5830f05720f7a00fd2a129260424950835d02ee007c2c482232346115c18781b104e221946c6881f1abd007e08492a106ba05dc22b801f0e464cbc28c401f86ba0a24372801f04464a84084835d02ee115c23184270c7e060c2d8858b04da03b200fc10925420d740bb846308ae088c0be826d030e13fc0d886bd0216007a0c3c4270306203c2d880ed830e03ac0764187884e0a240c384010595061e04982b5006f0a241128487006e4c420c1ce2d296a026c1df417d86ba1ba20bdcb8b049230fa084c109033a10041ae822305124dec03596070b120f1c34a85188213088c1ae828902120c1c2df80a3200d04261ae92a104460a2416980a3019a4a749bf9007021209b448186d9058d05de1698de924f505be11b8233169a021c5e6414f90fa1a0449c414b8db2240a0a4c8171879051e40b8d7e825319740cc411d8bda132208bc7230b11045632f94c881cb34746c8889d1a9102ce412881f17e9029629782ed0a59021e00a825900f3522c01e401fa02a143481240158012005494f8086802b007ca408015007a01e41938f0f104a015e40f8d32802b007ca40803d0cbe015ca8f8c410d2a18c403c923b1a3202cc00a80a48167197c0a5849728a5029605288171a7a188461e40a59a7e324c61f8d7b1b0e1cfc07080a50991005640f8825002901e601e932f00f2052c3954079807a015c997801f0b96105c03c40a592aa)) (q (ReplayFast.packedGroup 6 0x6c684c81bd1ead06961f885310045063e8b991710f1244f20bec65d0079052e00381b11ac61544984413d89ce008a090c1ab05e10426096812f18e9039624c80e520020ba480f40e585ce0bac8ce40c5834a4d22053c52f0522008a01ac29b004500be0558562804f498c01a4023827a008c6b4813d0046205c6b3813d0046063c19f802f004604f40138c3302ce063a017c13d0046525a013c023027a009c0a582330426063c40b8d67205e19bc43488750421008e013814b018a008c0178023018a029c004865b0ab1029e011802701c900be121817c804700f4017816700460314013814b0b9a33fc0fc81092cc257a46c7402f807a03140138121044e00bc22d865d28de05748db8f5b061100be090802f1a36048440b8d1c805f089c01180270296112c218812d03fa00bc05a8c98805f089c0118027029610c48858617014e0b7422b802f038e48546cd835f0eca1994671402f804e052c2258023044e04b40fe910b0c2a598421880a707ca11dc0b4932b03da21dc43c802f115a22dc6cd839d03be0a0c36a934d25e60732113c121018a2cb45ac80c5004e052c011966116a2031440b946f16ad04860908217a05e00f2090c121014e085c40b80c516b2029c09080270296008c10b95191b21085e6c78d9b0046009c0a580c516ae57dc20d856f1932091c5a98ce282431dcc01e945b004e052c0118121025657a43df81c7014e366c6c9876504b50486113803c814f008c01e80c5004e052c57d80a7189210c4af49519183604ac1138c42814f00f432e82770046009c0a5966128de310a011c03d0046029c0908167042e306a090c03d014e1974add80a7004621a443a80c5165a3474b1c856d0242345a10bc03d205e029e011886910ea03140538b2d018a17341b740a7807a008c4348875042e172c053827f183633fc2fe8d1484ff21a443a82170b96029c2e68c490b9a09fc2048929181a0b3c5fd836304d63a62167c0270296114c437889b0e7e02d4a36427f8f760c7210bc01104fe102410b81c703b31f6447387ed054e076213fc0231a3a205c68d42178b9a0e04434402390d221d410b82cf004609fc00880a78ada029a13fc21304fd008e01e80c5004600241d88afa8047085c1a780a7059e00f467f82170022009c0a5812d06f203140ae937d01aa21a445988a10506071c46e91b708ae0da440b8c990046338a1b4c03d26fa0cdc1e1434f859e085c6248817014d0b3e10b886910ea00f4062816728de0b3c57d8c45063b17f462142cf807a029c0b39639059e47846a142cf807a059c13fc0c506dd085e1a781c7007a009c0a5837910da22bc0628371001204b41f2839d0f4208ac10b945919fe057420990a0842f00f443688af004e052c1ce87a1045651f422583e506d221a4459887510e207a40b484770752253418e83c50846085c3e18ce504fe0b3c06a87e50fd2120c15e833c870321d4ab3945886e33e0c01e436f95f659a45ac434f807a009c1bc80c507fa1f643f68f5b28b6237432d82bf06250c861fe87d90d661fb20e1c0b725910316062803d0d2a2e4c2ac40c5836a00f49ac80c506c2196ca8f81c30eea03d43e8424f86c61a9a013c03d0d2a009ca3b81b50cd23d6c62383bf014e071c12c87c7001a116491d86d31a321594913824f28be070a127c3bf04b646045fd873f1891009e09e8d69004e09640438b43102e359c64b85fd1ac1009e09e81b5004e093a108c13d077e59a4619402785ba04f40c786831ad219f404381b50cd21d941ac88171ace119c14c902f0dd624242ac80b1004e30cc2b287d52cd2038425a847f10f63344a87883b01021614146871b09ca0b242008210849f48ec64341b5a65e00f209ec81f292200f432e881f1eb6029a084c12b1ebe06d2053c24f02960c8405388df1a39029e084824f0296029c3758c4a814f093c0a58321192e366c1a780a716b236540b58213049e052c09e9477038e068c37f434f904a35a2190cd95014e0c845ac434d856636da127c0a716b236541278d9b06420cfc084424f827a029c5ac8d95104a35a41a68d1d0b9a093c625434d821210c443488750bfa364467f84911895093e0b5867b12523394a98887710a6093c6cd87bf064317f46c8424f9252339423d84052a4a369464d812b06c6150209ec3bf014e2d641278d69188e0396121814a814f03940538d690212059ca4840a781ca35a46ca8c4b077e00540a5847106b6029cad48825016a366c8e58c9a81cb36540848321077e312c9ac8415002a052c09e8d9b291a51bc81780e4827b0d24084813d01890c86084869504c72e4ca8f40a7814e3632087c65d248224243d584290bd5036e16c8bdb016a327206bcfc50ba23efa053c23d08e2084c247835b104a0d3400480870296111c24f855b12ce21a442980d501b6037c06b881f10ea234401e83210cba56ec5518ce51a3a0f8c0e382890446043c64d81851112098c0539528869b0d344128d9b047a0dfa1a6c03d06b6123c32e902f103e347422183e904723d6c0c2432f8b120a62190cd8b0af63122090c16502d204840e3414b82960c845eb865d065e547c5bf432f82960c845eb865d1eb62f4c19f8213065e0efc5ec881f0eca2f0c12d948d038d0cfe3d986630e4a25142b88694865f2bac0a5832117ae19747ad8bd30bfa2f42192c5d122d9) (q (ReplayFast.packedGroup 6 0x1960c183b1001100b6004923b16f9005e200822306be0a2401680c7002e1c6c2f3403187660e541d4400b82020c5c00491cb00020a4c7338217001603549ad833904fa05ccaf393b9030a19dc032844108ce2df40ac87e7076e0974a8788750102233c05883e100620cc49588345027a44ea018c3e105920b0c391898329f204f4852916b2252445486986f7006102c61db849b169e2cac0888b3680cb0004004800b26b60ce49dc8185042e04040b986771cce472c13e80d50526199c3fc8fbb28a202c40af87990e360a349188b7d0fce0edca878081058e0cb419a8065087d05ce2008289090e05cc9dc830082e70f541ed84270fae02c2005c1010012472c00082931cce199c00580b1084e119c9dc817306be11e42008289044a091429b802505a2198c2ba80e727b505ce0c28b7d03461f9c1db80e12b5240ec2f08173016a2c2a005c00b0002002438d8315070e0c9c5be43878fce03843de43158e361c1c3848314867b0e1c8b34315800200243f684010576029c9dc8d19030a068c14dcb7d0731002e080800900020c5419e871b0e0e1c2400593b9030a068c14d43b9884a1a7a19ec00902020c5494480011cce02c41d1842508ce0cf445a8b7d05164ee4917818503461f6c1cc431586820a34058842525a9040600491cb00020a4c1b287c90eea0e5c07a88568003002410b8b0f000251bc22d81670826517c38d83ab0eea02a4247811d01ea0e5c0ae87692072423483b83152112419438582b102024172191c09b1a62105c3f681e5010a1ab217bc59d0b890b5e33e80e1245259a2149c35b06b22c32050c0a10ba6173c87f426b84d6174c2e7904084d7420c2e8904884bf3cf41a1902483e70e547b641dd83ba41e41ca907e83bb0da41ba907a835f3dbc1b48f6c834f008c1c0834320f24ba483d4193822e40741b49016822f0dd41ca9012819740541ca902481574a1c9ed4015802a0962026c04d0abe4dfa029c3b90789013e16b82d3019500be01e8087009e0d24a4181a7005e045c0c2402f8d0a07cc17b818929320e3c41f8425085e10cc029840b005e05840f0825f26c900be32c859927ca00bc321405385ee10cc217949903121a1463795b103ca00ac0c9809b015649cc0ee80530645045e2e5804f2906069c01e834923e6059c20b81172a3e1a5413582930cb606bca2495c480eb01d440b8b7084c70d4c5d14117aa3e196c34a8cff23e6105c13183bd022e12fa131c4172a3e196c34a81af822e1fb2027c03d0122025449a8349082e079c0d7804f07be0d1413143f38b0e00f20c9c0a326f6064c07943f1842e34220a3c3f1103e051a1f8cdb5104a36021f7cf6b037a433a006c00d039e06e47b242d1804a32c4269419d82da038c604404598b60fc461b8045102e316422d945f181e1dd407a8e12808b0fbc1f88c3708260674254811d06c62ffc1688217008a4ee48f08c1d17063154615844903d211d2022cb0f08261b4c022856509520d8c61643f1903e316a1f7c81718b1009e243802683fb03440fe4325864a437213ac27500790fb61f6916706d245721f6c375072a45620eec62903ba177c08643eb8ba6435a1f2c3f72a710f2e34186950d221474ac943c99fc2174480e43b984660ee2174c24905d10f1e174823d17010f165e3823d1705092e341824a8787174c7ee43bfa3360da48cb43bb8d2a00f2125c24b0bdd0ee61248c368767471c1b491cc87530dd48e140bb8176435a1cec4ff2875008e2878022872b143401140898112008a1c8c60300450e2e2fd80228703142401143758a0e008a1b7c50300450da6280802286cf13a401143438a26008a138c67f0e290976b3486ee848f097412341f9868607e20e4c1c904e1048609087cc85bf194c16f42f5882e0d9a033c64100cd018603082f486bf1adc1ba434f8bc6131211dc00f04750c7636e84de8037006c27e4311804a1d7a184c18528de0042019c0e100650bc62c2861b0b010a169d785990d15099e304802280d301a482980230a02143c82a92fb1e8501a617882b9055a4dbc15f904b209a415482786fd00d2415ca6593dd20b63f0413388810eee4edc142930f20b90bc60118f430a124154178803d28b6486a178c6dd1e324f6a175c185290a0042174cc3504662f12173c4af17010a6e14d825d0f1a0b3e2e885cf21e50a6e123878d052343b42e991d28507196c18791bf0ae5091e88085d32425067e08f8723033e075c20982772cbe106406c419f848e067c13fc52d014e161c870419f823e021403d87ed082a0ff42048277033e33fc0ae42478fde10541fe8409048e09de623948b28ee068a123c15d0afa1964249422b8202089e215823304231d94330408b8116008a054c6d300121a542b28b0f01520844623865f0eca205c5818f5b01c2490c12c40a984220ebc6238b0507da002491d8b190cbe11647af81f1044e1fe4587822b1a3247b41ca825903460d640708173084243bc8218b29066a02a2113c00924762c645ba873f0da611446238c9506b22c140578d8916510846108947716810846a3b881700120c9c59f42079262008a0fec6a704aa07ac7fc407d8e2201f434192b283f3081c65241eda06a06cc81f41dfa5b6155c0f28e6a839b079c0778008805300a40df82088393073c0dc8f62836306c40d981c91ec1071e215816b0621) (ReplayFast.packedGroup 6 0x2f491d8009005201cc01b872300fd02f601e804b000e0a34094828b08c60ab414f87eb061657bc37080bd01921d5435b81a1183d01fe491819080e70c3487082408097001c145846305520a74155830b2bde14ac4e48037a56200d200fc317063d001e01e84630cbe48c401e8695007a021c7c0801f06ba01640258463032e197c09d87230b0e0b1c0048007271a02f401b91bf121e16e428a807f00e63b640c280a1073202ec0a4d2270f02072203fc03d010e065c32f81f100fe0d040d1872f037900de01e8059010e3e0400f835d0e460b1c231865f271a001c004804b032e07c40b9803706821cbc0a481bd8d06190a0a4c18503460524913800c806f00dc9bd4173807a197c6d94149814206f42e98f58818743040d990fc80b30d7402c40a1846e018a04ed0cf0ba2452a02cc03d048e065c231865f271a58a41a0824d2476012ca4995ef056a00f4231865f271a030c05e8087247648c4123801f0292012c7c080a1013a016439181728143024c0c292270b120282126c071245d091e01e801f0292021c32f8683048e010c10f85ef0b5247b2123c03d08c6511a0a4c03d010e118c0cb865f1256576a025c087029209340258246849b00f40948709192e021c0cb84f10bb21fec1834247807a0524094824d192e0a5438185890349052601e81290d5e093464b82950cbe4a6c0438009003e3e040cb8149006a1c042ed8191065e068a0c8c5f302c70e440c24149807a065c0b1812902920c1a0b1c5d7192e021c03587fa829300f432f819708c6021c7c0801f049a325c14a85d7029204a438d835d0d5e1bb43fc82dd02c61fb42c482b501260c2c2ea937b03221a0c29d4191830a068c066824706fa09ac36595c9125e24b497887771de6224c8d785d321cd052601e81290e36515414c8529030a068c400830702c6028200fc087003e0c6c0c8406384a2052201ac52d0069007e20081f105a6121c23184f5003e0d7446b80c924f61d2c2f3806307f10c8e18b832303a20c7a19ac7c50079073e37886fb07d6073c7c34327864e13ec01a4327a56614b2191c3ef062e3e2214bc1d121a9071e3ec87ec83430a5c020852b019d05de1a191cc81bb02dc7ec40a9a8ee05dc03c8011007a021c05486d3015e0d240e38c4703460d8408e80dd08261dd421581a081bb037c11b80dd2a610c7e7ac81bf07dd071e0e3803c837b06f419141c7838e021c05441c7a91651dc0d58c470346020422c831f094e120c3ba80f50392071c191c1cf2076040c866431fa8ee020422c945f03560d2462381a302ee1b4c057877518820724336842b038e08dc01983c0862f073c04081d307dd0b8e11b842a82ef00f404382e3249e52a494786951a3230b40bb431587320334082826a85d3084c11b82e8860f0d74b1142e985d22d1a17dc0dd29ed06560ca8359008a1a0423f82fb01c2022a17dc04508fe0d645a382e9010e59945e3408b811608dca8742e9810e014a0cacd7b032a059c168c8171af10b3e6b8881f1b4d0b0e29a84a9054a0dca159c2e9078d0a461fe84550f760db447387ef05660e92019c033102e1ae2147c723064509b67c0877484c320946ae41a184c209b2066c2cf05210256066929d0341024604a809082bf3f8c0df900e817f02fc0af837523f106be0d7802307024562134d1d106d24722124c03f099509161dc9236844b08947cd838123e9089601183691f45088e61c81691a7107ce03d820f01dd061e04292b107ad05260a48c3e8307060c1ba83431f4d060e7db8381241905ce94392892b2e18f20afc0bf23fd056651b900c825b3ddc1c0916a803b0c1c00e4113888e111400e411197d204b4084cd27025e2ee2083c109003904061ba8f6e81d307cc7b940bf872a0da49064001800202fc0c34001817e000400840bf8cee002405f80c7876200f205fc03d015202c40058001102e1ca45788b1716060d6405a847f07b102c600491cb2476002c0588f810eea03d41cb87290eca4172058c00b0012472c3c940898aa2153a032c13d0679002e0c18065169e002c5828685017e022424480e9011202fc06a818300162c140328b4f001202c45ba86eb23962bcc2008b1906b62454328828f16d1005e1ae80168113002c58280bf0112122c0328b4f03061a1406380e984924c9c57983a70f35031e0058b05011201945a78183018e2bcc17d879a818f01945a7879b00ca2d3c223835b168211b4063849b042e1352063c065169e02fc1ad80d50012234c4288113016a472c58c4089968202fc06a8065169e2ca40448af3018e09240f48351016a542c0898619107a10ea044c0e900ca2d3c594835108da02fc06a899b001248ec3d486d10eea2c641b285bb1d863e4c2228ec12286228c4538377020e02249b0889711920daca36834b05e21cec39b826906ce12ca074c1830012161c0328b4f16520d44368877523b20d9491d8af3049245d205fc065169e002405f8b1924762bcc124800b160a060c49a8b290da20d5a05fc065169e0d5416e800b160a060c49a8b2906ca1b4405f40c7963201945a7800923961e6a005c00b16ea02c60328825169d002e109800b030501960328b05018e02c458c40c780ca2c141b18f810eea2ca407482130da203d41a990708163060c0548af3089e08cc07080b506b212ecad4831f16ea107442792e1161d)))) (q (q (ReplayFast.packedGroup 6 0x23c15f80d2811f013c1be8963030a0e64066810b062a023c9bd83c281a70aec3f6406986fa01a4047809b009e061404380d3060e1dd41b7817b25b603d409e811f2101034e09883ba80d3013c0c2841700d21fb40b8839880d3026c20b81e307ba034c03f830700d204b61f68e930fdd01a607a809b009e1c0403486b9023f207c35140d3813606d2027c3bb009e059c08f841108b6129424180f526b20c2400a828d0e16532c15f809b12c603f2027c11f0136013a048c3fd102e07e2027c58900fe0c1c0c5804f0612047c4b19359034e0ca4096818b0822024202dc7d70fd9013e02d8309023e062c2c4896300fe4d6400a80d3060e069c07e81dd00820a940d487070066120c027834681a7047c02393db018e4d640c58361023e4d640d385a70612258c00a83c701a60dd43ba9059044e4232069c7752102089c82a405b8316162403f811f06124d642088307034e0a1c09d8773039a18c425f8141058601b40eb805b068a034c29c41cd885e10a4a1441a988221fb20d3c36101e9062e9ac82bf023d03f60ee83ed01fa064a098c07f01361622096c03303b9047e20a812d023e0c241aa412d882a093a08fd359023e0d2c09683fb090250a421382a707ad047e1a5812d082a4d643f481e703ca067c74981af06c60d840ed841503ca079c08f8309002a031c3ba81a925de32c4115412da6b20c2400a812d0262120412083fb291a079c0f2811f03161f740cf829d21e20d8451c8033034e0e9a098c12d0612005420a87dd053a079c0f2811f069a0d8444c8161026206a2096c309077600549ee8521082a073408e8361018e03d43ba822b0ed204b21a5c34b0a360eea1a5c703061232f42fa430986fa10541b881e503ce0eec0cf858883b70eec2c481db049f079c0cf81e4837344ec1ba913e820304047b9838122cd05460c881510275044610b815c820f0c240dc90f5062e041c1f783090372148c0c8840702760a740b987b301420d2c2548111049e43da1a5c0a909510c2618b810707de453428e809d06960c22203c0e707df0e4418b8107036a01fc126818505d6258c25483bb29960afc1b341079f120fba01bc6a7043600dc0838fd0880b12044a443fd87fa0b6405a8be08073167c366803887fb0b64651402396fa008a1d6c0bd25b9029e0d283ad014d0fe66d788251af50fde1c880108267324c5e781331ae50fd63ba833705b90f9681c81cb20ed053e23f814f0ad90f8683a81cb206d0f7e236960487b319fc63242398cae194c5f14113822608e42fe804487870f642e783c287b33f9c2e8902287ab1cd41ae43a79e8a0da47a343558fda1fbc8c283a70069097e880839521f503ee12f860f06aa174c07d8f6087970d5c1a581c10069033e31180cf0379051e68c87a6821304240a3438f82d605b44128c2e85cf08a4993848b071d04263d3816b00c5041e084873f020d04c61c78298822308dc12182e6821304241bc813102210f1e019946f01c201121e2c23704862e1218ecbbb103e2eba0e6c31d03990f0600087a6877348741a18fb4859b0f0416683b88307060c07443c187820b348ed43c1859a1e1491243b98f1a1e048ef42cd8efa1e2c3c391dc82ef0b1c1668401258903a6074838102ed03a67c683751f21008e074834300450ede39e8d72846307ac118801c86db00949a44023804603a21b3c36d06cd008e011915c82030d0c08043ad876601cc1d643b38106136c2d684dd0d4a4a4405343b1832e064436143a982f605be0318817103e05ba1d3ce9303cd0e961c887a686df1d940bd436d86da0da48f3436d89ca0dbc1b6439786d60eea0bdc17b047a08cc5e7436786ce47aa1c3c07f02750df61dd809b06d7093403f858886cf0e548f1435f86be0d9c8fe42cf86d60b3a1bbc37706d20e548614377a1820dd485f436d86ea478a1b5c825102e35ca1b3c36924090d7e1ba839523e90d760e188ed11ee21d443983e486af16641a24355a10a0d0c7a4418383061e243bf8353a41e0e047dc40918dce1fba01ec091007909e613c803c86a30f2c01e424b849600f21a5ced900790436086803c868b488401e407d80fa00f20cfc19f007909fe13f803c84ef09dc01e4283850600f20fdc1fb00790cfe953803c858b0b1401e433da8a200f2197c33f007905fe0bf803c821f043c01e420d841a00f209ac135007908be117803c822b045401e40ed81da00f20b3c16700790c9e620803c86371d6c01e42af855e00f217fc2ff00790c36920803c860f547c01e42f789ee00f2073c0e700790b7649a803c85573d7c01e429f928600f214ec94500790a669be803c852b33fc01e428d961e00f2145d455007909ae309803c84a31b4c01e424d9eb600f2123c959007909068f9803c8393418c01e41bd926e00f20d0d3830079065e341803c8323196401e41738d0a00f209dc691007904a6346803c817b197c01e407f8cb600f2039d1f10079002e3b2800a809700f431a862d0d2100de121801c800f00f43e2803d000e0a341448079006e1f6c35b83bd0252118c064804b053e21aa025c03d010e0324004828b0a8e065c14481a3051a118c32f8323053a0aac3ef95ef064e27240a282f6806f00dc19a803d0d06001c1458289010e118c0cb865f0a8e1684b1b85f0806f00f40258197000e0a2404381a305160d747c0846305a6) (q (ReplayFast.packedGroup 6 0x22e2011c7750072008c001803107960a4c02c812d00760dda011c009008e008c4008293005606e201cc775072206141d88019008e02aa00cc391030a0ec4133803100320d6c0ca8c8b00b204b4090837680330d6c6bd400180021dd4007803d0b12031c000841700321b44171810080330d4c1ba83431f5100062c48019009e003c01e803500fe15741268001005f0e441754019882e162400c800f007a00d4080802b80960b740178b7c8033162401e800f006a15742af8417081a100401580e9003206141c882930306001c25b927b2512565c0264019806a157400c8197029605dc0c1402b8802105c007803d006a157403f8331066e0cb49ce807100561b9c26c830d074a004401c935b2bce092a01cc19701d6025c02f88668057006401a93db067205cc01c818500560e92038c663074a004407c82f680df02cc0ad402f80de00bc0cb801680df05cc017404d806a16242ae855100fe013400c87e50dce3a4c03791cb05061c9c0768173002d01be2b484690a1605dc087403b86b60482011c55d0d81003e20b8023082601bc01e921b25b64614352800f0fca4f6c3d9803a804701bc209841700e200f4423855712c616240e480231a3200ea038c03d00e20694037809d014e01542ab8811108e4614058856b01f502c60c683b90ba60d0c88140a780de00f403881a5230a155c3f28e930361027601e80a700e3258c037c03d032e104c20b836b013a01bc19983b100e204d4aec833f0012032ca0b8279075a049405b826717d62fa440d82d4813b0dac106408f9a7e05a461f406f832e00f41c3806e81130fe440f82d080df1624053403d882e00f2034c04f00d100f61cb82bd08020adc20987e1030a35f403781a3072200f2037c2c11afa05cc13a831b0252089403f83b280d70e1c0044065809e08bc0044061852e43d202ac18500a3013c000403f807e1bcc364934102ea24bc1bc88fd01ca0e742d385fd04b20572020c1ed039606fc818400b8016000c16082bf0951002e00182b9057e0db40c28163001600f6004829b019a0a4c3dc846301920c2a005c16300061c6c01e82bf0fb602c49448293001609a201ec003055a0b0415f836d07b60dcc3ee833d242a00ee0b187a6805f07c42af826b037a117c0448256805b08dc1218b8a80571fe4110837b061a15449a286e70c8616dc150401980560dd400c402b9ba60e0477f40198686373a009c003002e006402380510c8e079c1ff80128033000c92b93db0fde1f9420183bc802f061400181b50aba0e4400b8b7d00c9005ea3383c08007000c1a480350032005c0c28011009e000422d9215018a0ddc0d9825f06ea0da4061401787da0e44001802b005e000414980090f72005c016402f80060904082810b00760774051819280570e4401a80030056014c0178205004200ee01a8105248e0772017c003006a0e44017802b80020a4c06287b9011e00b200cc03500060274a0b806b03ba04141f6400386be00c401a816f030a0aec1b38003013a505c0e0805500de01ac15881dd07220e2c004853d00320efc01583690dae097c8d98249076a23643bb806105024c3c907402ba3ee174487e4019806a0274a0b806b0032010c07e85ab0f0e02fa001c35f006205bc0018377030a0e2c09e91f700560efc36b8699110e4bd49df824880570ac401a400382da00d40188377072a0dd400182b12325000e1ba835f02de06141c5803500624d0c1c1803b045a22141d7885d0272046408d825f00da031410283ed0006045c020803d00560d94060858882db00d401882bb02da0d9a0b7c031006a013c15d8367000205b60e883ec82a305ac0b68bf9016a2dea0a0c6e3044504b67359416824b0eec03cc079059d0436147858880f301e40278009024a162409682430282369c628829f0b9a0a543b2810d033e1de413690ac8283013c004812d0486049403c88170472314c2e68295021a348c6cf84570f4646dc1778d4e825b01e45f1881717c104960968da70b121a0423f804f001208dc3b2953910fa25ac0928814825b013c004823700f2205c11c8be3025a348c0a08d4f01c205e4a858ca4828308dc218886910ea559a096c67f025904c620481d8825b10245f1804f001208dc096829111ce367ca8c886910ea4ca408e412d801208dc1098d4f08ee13040b48da51b3e04ac0fd87bb03461fbc2e385250411047e35380d103d609547f14079859e04fc04380090152116413b947700f2129c12984830eea00cc11f80f5208d043608f80bd010e0024086813a823f034404886a71ff21df47fd8273023e07f4a7c959a823f034404886a71ff21df47fd83f504e504360d58173032e0b3c08680a90556094422c963f094e083c240848304a61dd411f90da821b065c008817301a207f40b580910d4e3fe43c5827081cb087c086409d83ae014a034c0d302f5014e0348053011f05cc2a240538136023c1be8963010e01a4029809d082e085c19781e3008604b40b082bf055a2fc49ad9227068102761dd8053011e047c1be8963009e061420b81e3025a1f7415f813d009e0df40c28325082e078c096809d07160fe40a882b9053a400ca65838527ba03941878c7a823f0df40278185027a014c02780632cd2038443d883b0eca0bc2029c37d009e021c1d4804f030a021c197838b00a5034e027816e811f) (ReplayFast.packedGroup 6 0x2f0200fc47102e6065c0008015002605ec1ad95e301020e2443a88cf2b5220940c281f9003e01bc10b831d07c62f04144843517d60e2c0cb86330c4e0fcc11d861d05e9007e1c48875119e21dc429835b08e2007c659821718f60f8cb308c85086a32a2010c197000200545e7817302f6189c8e5879d07aa35ca00fc3592cc9006e1f985528027004c00cc0e108fe54e443d883b003200041bf881f01ce008a00cc197030a1d94103401780a60792009c197000206140b9823d01a6003c197838b05d1003e073828e801b059402984d6800708d482e4001832e05cc00180010802068a000c00f0032000c00086270c620eec28a85c1001e000c00080190036004c1dd85150b4e01f400b8197030a05cc3d987df001a073c050810907d63d64868919f04dd004e00980008007006c00c800f00fa005c0cb81730c4e18c400f896303de147425685c10b861ecc0db83db032e05cc001401f803600640078017032e05cc0f987ef02e61ecc18b80a1063d006e00c800f002e065c31386310e064bec6be85172566170403d87e306450066007801b0032007c00d80190062003c00b8197004203bc0ef8e6b25664ad438c87ea804305cc00d80190062003c00b81970002385c0108e6b25664ad40154031801e005c0cb8173022a050c2c1801f081a0c8a00fc19712c64bec0f7851d095a1c5a00cc01b042e003c03e8017032e05cc00c811502860e6c2c1832312c64bec0f7851d095a0f6c001c00300c1006600d8217001e01f400b819702e62df400c8025034601ec2c180850aae385c99a8611256603bc21286af0e321474ade82cb0562589c0c74019803203c41cd801e8037003c00b81970062057400d8173001e065c0d1807b010a155c959871908021fb2018c0170c4e00c4311820b007603bc0788039000100ee0078019832e0062018c031001e01f40cb84ef15de4acc96d86b10d4a1c643e0946729524a3c1dd85ab0ace14741634031801e065c018803b09de4acc95a802b25b500ee0078017032e189c311820b0036003c0cb85570073039c0214031801e005c0cb815d004201ec0428557256600ae38c87e48043065c00dc0f10033258c009c51d0775003e00b8197030a05cc015800f00360eec01082170026526c186828b02ba03c484394cb00020cec1f98045003203440b58fd88027008410b802b032e061400783990036005c3ef908702ba065c0158185001e0eec1cc87dd002e1f7c84381730036004c13f83f30042085c947804700b900860cb81850036005c2fe808880370eec007802b002e065c0c286270c6200e418b810705c2006c94585230721006e00b800f005600e4843803b0036597ca0b8021026e0fcc80387b3006100ee0158197030a003c01c851f002e0c5c84381730c4e18c40ab8c97028a05540848f5921a60e44291852721a202ec1c88093007e071413e9002807300ac0cb8185001e0e6400b86270c6200043ef87e10b8202ec2918401029100c60cb817300de01e408480dc801f065c0b981a3001e00c41dd840102e6005c0cb81850c4e18c401c83110f764a2c3f78521072100e60cb81730c620d14077852306d900c61dd800f032e05cc01293350346005c01d819702e6068c015803d07e6003c1808017030a149c20081370fda0f4c1e887d70bfa1fb43e18795032e06140b986270112011410b81990f620bcc1a4836507460d1c3b0814f026634a41f48112801f00ac01c803d001e012c1f98030809700ac0cb8173001e068c20081b7002e45340e590a6801f00ac01c803d032e05cc0d1802500960eec1f9800f19ae1f941e687ee809700ac01c872d0079010e0cb81730ef500f60cb8173004a0db40d78b87020100e60cb803902c6005a01cc173032e18c401c81b72c5a00c201cc173032e068c00b8039007710040774039832e05cc0d184010e4609fc09b402b802e05cc5be802b0142085c64b8152805700e401583bb07e605cc5be8017007600f419183350142325ca4d87e3014900eea54803a807305cc5be80170072010c00b817316fa0eec01583f30072149c01e80a1008f118c19a81730c6e18d4313821728ce066494d93fd0ace001c17e87cf0dca02b201ec01702e62df401c803b042e4a3c64b86f4807705cc050403982e6493c0504031832e05cc3138025036e192401080ce8057005c0cb8162802f05cc004801716fa051c1dd40178012065c0b983bb07e600ac00b800b035d005e1dd819702e600241f9802b002e157401887dd061a1e9a018c009077615740cb817307e600ac00b86dd030a0e6401293db0cc61e9a015c001032e17946be87ec804704940be802b034230d46b9808700462f1410b8d090eca0384b3482d710ee185c429950b2cc232241cf8d6a805716240d5803100560152018c197055e0492015c087024a008c5e28d730eca00c469b8241005630d4095966905ae21dc30b885304020fc2018c087024a008c12d8167186900ae04d83ff03cd008e0b382b280330cf4232949b01b5003e2908082800700441c7814080030eec007803d0002105c15d8413081a0aa4001839104ce06141d880230062006417240238002105c2098003072206141d88267008e16b49ed8e670111000e01e800f0002105c15a82bb0826103415480230006532c16640038012000c01881970b3e1b343dc82930bce))) (q (ReplayFast.packedGroup 6 0x7c012400786e2000c031867f01c2049400582a306fe01bc011800706b21e146499387002a240443f825c800f000c6c3806301c2009c0038c932a665544ab240278006018c04f808f04e202bc05c82151925008600480050006207c1ad88250042018c1ec8471071203843fb808b10f621d405780e710a220ec46781252a6605343a98cb319f608546994021800606141ad8009000a04fc0378371024a009c13280d501c2018c09f819b231601bc0108165016e195424f83e710de21b442988c301ee234418c8029097a040c0ea812b025e0d5c0444027800606141ad81250012001424f826510a6035401988d1033600a4010401180060dc40c24009800600243d3400b80160dfc00b400980060eec0c2824d00fe0432002c003030a093403f80bd0c520bb4004802703120044002863a8053111c1ef4027810e007403440238046336a012c08904ce0022011c81719b1008640f8260803f1624039401b8e4610040e34019a9b225040e1400180020e3200ac1f10029005e1db8d86800b00049938425045201dc2a280f3014609ac41f82e7000a103c1238160802b023400340118312005a007c0010275002e119835c800b014c0f0400388260004123966b000200843f680050006006c042834f05fe013c9e4800b0c3e035414c95db034607d43ea80330ff205f422d83028017000401087ed000a4f2400887ef00360bfc0058003064e013c042861f0d56005424281670b9a12a4ab58363001d005604286b50b461dd41f28211047e02dc7e28fbd1f9224fc7e14005800a006c005801106a200a2002c00100360bfc193800527960342002c0010036002c0088029012600843f692b5053e1e540018327002a1c141b1959701ea00140d6801901fe010200ac0010022002c14f802100360bfc0018327050e00540dd828c8023000401087ed0fde006c17f800b00060c9c027819f02ba39ac024829f074224a49c795c5059204741b1809901b2048c1958001033e0a7c00f82ff064e008c00892b5004e0094092402780020a7c19380df033a047a012c6a701ae05441fe873d2089008e00082ff2c8e00cc0488fc680431c8c00d401d80020aba00dc1b5002700041c3400b8002013c03540038002013c00187d90fda1fa4390800b0012019417f813106420a143cb87c08017000400187d90fda4a64142800b00061f643f682bf055a1012005c001009e0c9c00181310609000e00080510026006c17f807f0252013c00189630016532c017400380020144009800300360bfc014801f07ed006e00d8001064e05e4068401b82f20004009800300a20c9c00d812b003e0044353809102be08c40fb801d03d615b443b88531a76049200fc001064e013ca37811080370004009800300a20c9c15780148033006c1c983c90f02006200dcfd3037e3f3a00ccfe50ba2408200ac0110d4e024410d81eb02d63f3c0e58fda802700040288481064e013c14c80c7052a059c2e684a5062605fc22b82f9001f024401b400380a2003c07780010026005417f804f0602003c04086490a46149c0bc9299003204dc0fa812700b60f4c1a280030692006c3fc817d08b6019c490401b80020c9c027830100a21a9c3ba812500660f941f082e3085607dc16c82fa8027000400a82ff0636004c03692990e4604dc95a85288027000413c831b002a0bfc02780250c4a004c03d82db2565004e0008279064e013c04a802500a2004c271812502b2074c4a94015809e0db400a401986c20a24122401580a2003c077401389021c843f787ed0dce0f3c0c38034801f00040278025064e0c441489334800705e447382f28003000c00080a90755000e0cb800100a205cc001802d048608dc009800f0bfa51bc02240138006065c000805102e609641e2400f902e2e22001c001082612a408e836101c600040b980f50eea41743b4811c800305cc0018063032e061400080e7065e0e2c02240018002003600781b48007065c000801502e6003407a877500060dbc11e823301c2098c838806906ca003c8e581b4800700640b9800d0d72065c000801502f61dd407a800304224172001c00d002605cc35c8197000200540bd877501ea000a009c01b002605cc0cb8001002a05ec00681810cda1ae410e887b107621dc429849f005605cc35c877501ea065c0c2882504f633ec10383f31c25006e0098173032e000400a817b001a060433686b9043a21dc42980212396127c015401382e6065c000801502f6003435c80f50e6100360b9819700020054009817b0cda038400f8bcf001a324c1ac80b5089e406a006c19700020054009801f179e05cc0bd8627001a35cc1ae87350e7a1e746c3400d803e03840b9819700020054009817b0cda472c6c3802300360864006825c8037065c0008015179e195c229817302f60614318887710f6214c4ab883b2bd21a3c095801b058a081c3d095d68047007c00991cb1b0e00041698197002a2f3c0b9817b0c6a009c12e887710a651a405795ac803f03840b9819700020054009817b08e20e241ad887710f621d4ad488531076233c057801f05a656b40b98197000200540bd80230ab600ac8e5844706b620940c280570ce60f8c00d8d5d220a081a015c125042e0e7c2168d2280470d6c0b98197000200540bd866d00de472c10b8be3063a4e1c1f187612542) (q (ReplayFast.packedGroup 2 0x5c00c81c308a623b46c38d3d0eca000200bc599024a195429980030efa1cf400b8d3d000221a40ff8203025607ec78140018006258447c8000802b000c003813f00de049432a853300ea07a4044880b10d221bc4b088f91186006c16f94611b0e34f43be87f50cfa1644000400b8022000c0c280090356) (ReplayFast.packedGroup 1 0x3c000817d0026172c001800d0781000e0be8003032202242fe8001803a000c0c2800500120084003813f00de004409280750a66002c00a85990d26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38339 : (runProg 6 (evenMask 217) (s38339,get4 s38339 0) p38339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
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
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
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
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h39 h44 h56 h64 h72 h80 h84 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38339 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3169 64),Z6950,(R u1 Z3 1)⟩,⟨Z694,Z4246,Z7757,Z694⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5217,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u44 Z2249 44),Z6104,(R u44 Z2249 44),(R u44 Z2249 44)⟩⟩,⟨⟨Z141,Z3488,Z7141,Z141⟩,⟨(R Z957 u20 20),Z4532,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1580 93),Z5449,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2398 45),(R Z6336 u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u8 Z358 8),Z3688,Z7364,(R u8 Z358 8)⟩,⟨Z1134,Z4932,Z1134,Z1134⟩,⟨(R u44 Z1820 44),Z5593,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2603 113),Z6580,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z541,Z4079,(R Z7479 u80 80),Z541⟩,⟨Z1318,Z5064,Z1318,Z1318⟩,⟨(R (R u39 Z2000 39) u40 40),(R Z5742 u127 127),(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z6798 u40 40),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 Z3274 64),Z7005,(R u65 Z28 65)⟩,⟨Z767,Z4350,(R Z7809 u40 40),Z767⟩,⟨(R u29 Z1477 29),Z5245,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z6170,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z218,Z3536,(R Z7191 u80 80),Z218⟩,⟨(R u84 Z1019 84),Z4584,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1653 u80 80),Z5476,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2496 49),Z6412,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3756,(R Z7409 u80 80),(R u65 Z440 65)⟩,⟨Z1165,Z4970,Z1165,Z1165⟩,⟨Z1856,Z5620,Z1856,Z1856⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6668,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z560,(R Z4120 u127 127),(R Z7540 u40 40),Z560⟩,⟨Z1353,Z5103,Z1353,Z1353⟩,⟨(R u109 Z2122 109),Z5805,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,Z6844,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,Z7059,(R u65 Z62 65)⟩,⟨Z787,Z4422,Z787,Z787⟩,⟨Z1500,Z5268,Z1500,Z1500⟩,⟨(R u109 Z2326 109),(R Z6234 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z283,Z3589,Z7251,Z283⟩,⟨(R u84 Z1035 84),Z4656,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1729,(R Z5520 u127 127),Z1729,Z1729⟩,⟨(R u113 Z2521 113),Z6477,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z489,Z3841,(R Z7429 u80 80),Z489⟩,⟨Z1197,(R Z5001 u127 127),Z1197,Z1197⟩,⟨Z1931,Z5663,Z1931,Z1931⟩,⟨(R u56 Z2750 56),Z6727,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z576,Z4163,Z7638,Z576⟩,⟨Z1377,(R Z5137 u127 127),Z1377,Z1377⟩,⟨(R Z2183 u108 108),Z5964,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2997,(R Z6886 u80 80),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3427,(R Z7080 u80 80),(R u1 Z100 1)⟩,⟨Z883,Z4476,Z883,Z883⟩,⟨(R u93 Z1533 93),Z5305,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2360 109),(R Z6298 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3641,Z7311,(R u39 (R u8 Z309 8) 39)⟩,⟨Z1101,Z4904,Z1101,Z1101⟩,⟨Z1762,Z5546,Z1762,Z1762⟩,⟨(R u113 Z2553 113),Z6524,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z510,Z3880,(R Z7450 u80 80),Z510⟩,⟨(R u84 Z1232 84),Z5027,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1964,Z5710,Z1964,Z1964⟩,⟨Z2787,(R Z6771 u40 40),Z2787,Z2787⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4202,Z7680,(R (R Z613 u80 80) u108 108)⟩,⟨Z1413,Z5163,Z1413,Z1413⟩,⟨Z2230,Z6036,Z2230,Z2230⟩,⟨(R u124 Z3087 124),Z6926,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3205 u128 128),Z6973,(R u1 Z10 1)⟩,⟨(R Z718 u80 80),(R Z4251 u127 127),(R Z7772 u40 40),(R Z718 u80 80)⟩,⟨(R u124 Z1452 124),Z5223,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u44 Z2257 44),Z6120,(R u44 Z2257 44),(R u44 Z2257 44)⟩⟩,⟨⟨(R u8 Z154 8),Z3496,(R Z7148 u40 40),(R u8 Z154 8)⟩,⟨(R u84 Z967 84),Z4536,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1591 93),Z5455,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,(R Z6342 u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z365 8),Z3719,Z7386,(R u8 Z365 8)⟩,⟨Z1140,Z4953,Z1140,Z1140⟩,⟨(R u44 Z1827 44),Z5599,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2613 113),Z6592,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z545,Z4086,(R Z7486 u80 80),Z545⟩,⟨Z1327,Z5071,Z1327,Z1327⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5756,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2853 56),Z6818,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R u56 Z3284 56) 64),(R Z7012 u40 40),(R u65 Z32 65)⟩,⟨(R Z772 u80 80),(R Z4367 u127 127),Z7844,(R Z772 u80 80)⟩,⟨(R u93 Z1486 93),Z5249,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),Z6182,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3543,(R Z7196 u80 80),(R u65 Z232 65)⟩,⟨(R u84 Z1023 84),(R Z4588 u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5493 u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2508 113),Z6430,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z455,Z3773,(R Z7414 u80 80),Z455⟩,⟨Z1172,(R Z4978 u127 127),Z1172,Z1172⟩,⟨(R Z1865 u108 108),(R Z5637 u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2708 113),Z6681,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z564,Z4130,(R Z7544 u40 40),Z564⟩,⟨Z1357,Z5110,Z1357,Z1357⟩,⟨(R u44 Z2138 44),(R Z5842 u127 127),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2972 u60 60),Z6852,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,Z7066,(R u65 Z66 65)⟩,⟨(R u8 Z791 8),Z4434,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u29 Z1505 29),Z5275,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z6250,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z293,Z3595,(R Z7293 u80 80),Z293⟩,⟨(R u84 Z1039 84),(R Z4671 u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1736,Z5526,Z1736,Z1736⟩,⟨(R u49 Z2525 49),Z6488,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z497,Z3855,(R Z7434 u80 80),Z497⟩,⟨Z1201,Z5006,Z1201,Z1201⟩,⟨(R Z1946 u40 40),(R Z5671 u127 127),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2769,(R Z6740 u40 40),Z2769,Z2769⟩⟩,⟨⟨(R u44 Z580 44),Z4169,Z7648,(R u44 Z580 44)⟩,⟨Z1391,Z5142,Z1391,Z1391⟩,⟨(R Z2188 u108 108),Z5988,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3020 u60 60),Z6895,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3451,Z7102,(R u1 Z104 1)⟩,⟨(R Z907 u20 20),(R Z4510 u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1552,Z5421,Z1552,Z1552⟩,⟨(R u109 Z2364 109),(R Z6304 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u39 Z320 39),Z3649,Z7323,(R u39 Z320 39)⟩,⟨Z1108,Z4910,Z1108,Z1108⟩,⟨(R u39 Z1771 39),Z5557,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2557 113),Z6536,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z518,Z3884,(R Z7456 u80 80),Z518⟩,⟨(R u29 Z1255 29),(R Z5041 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1968,(R Z5716 u127 127),Z1968,Z1968⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6780 u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4212,Z7695,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1425,Z5176,Z1425,Z1425⟩,⟨Z2234,Z6055,Z2234,Z2234⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z6932 u80 80),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3209,Z6988,(R u65 Z20 65)⟩,⟨Z722,Z4326,Z7784,Z722⟩,⟨(R u84 Z1456 84),Z5229,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6132,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩⟩,⟨⟨Z176,Z3505,Z7165,Z176⟩,⟨(R u84 Z972 84),(R Z4550 u127 127),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u64 Z1613 64),Z5462,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6358,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z3730,(R Z7400 u80 80),(R (R u8 Z376 8) u40 40)⟩,⟨Z1145,Z4959,Z1145,Z1145⟩,⟨Z1834,Z5606,Z1834,Z1834⟩,⟨(R u113 Z2617 113),(R Z6612 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z550,Z4098,(R Z7514 u40 40),Z550⟩,⟨Z1332,Z5091,Z1332,Z1332⟩,⟨Z2083,(R Z5773 u127 127),Z2083,Z2083⟩,⟨(R u49 Z2895 49),Z6823,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,Z7037,(R u1 Z37 1)⟩,⟨Z778,Z4384,Z778,Z778⟩,⟨(R u93 Z1491 93),(R Z5257 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),Z6190,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u8 Z250 8),Z3568,(R Z7200 u80 80),(R u8 Z250 8)⟩,⟨(R u84 Z1027 84),Z4614,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5502 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z6444,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z475,Z3797,(R Z7419 u80 80),Z475⟩,⟨Z1180,Z4986,Z1180,Z1180⟩,⟨(R Z1870 u108 108),(R Z5646 u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2720 113),Z6692,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z568,Z4143,(R Z7597 u40 40),Z568⟩,⟨Z1362,Z5117,Z1362,Z1362⟩,⟨(R u44 Z2152 44),Z5855,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z2983 124),(R Z6858 u40 40),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,(R Z7071 u80 80),(R u65 Z70 65)⟩,⟨(R u8 Z795 8),Z4450,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u29 Z1509 29),Z5283,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2336 45),Z6272,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3615,(R Z7297 u80 80),(R Z297 u72 72)⟩,⟨(R u29 Z1044 29),(R Z4691 u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1751,Z5532,Z1751,Z1751⟩,⟨(R u49 Z2529 49),(R Z6504 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z501,Z3866,(R Z7439 u80 80),Z501⟩,⟨(R u8 Z1209 8),Z5014,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1951,Z5691,Z1951,Z1951⟩,⟨Z2779,(R Z6749 u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u44 Z584 44),Z4183,Z7656,(R u44 Z584 44)⟩,⟨Z1405,Z5150,Z1405,Z1405⟩,⟨(R u44 Z2198 44),Z5996,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3028 124),(R Z6902 u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3456,Z7114,(R u65 Z118 65)⟩,⟨(R u84 Z923 84),Z4518,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1556 29),Z5429,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6308 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3674,Z7339,(R (R Z348 u72 72) u103 103)⟩,⟨Z1117,Z4919,Z1117,Z1117⟩,⟨Z1801,(R Z5571 u127 127),Z1801,Z1801⟩,⟨(R u49 Z2577 49),Z6548,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z528,Z4051,(R (R Z7462 u40 40) u80 80),Z528⟩,⟨(R u93 Z1287 93),Z5049,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1973,Z5723,Z1973,Z1973⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z6785 u40 40) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4218,(R Z7708 u40 40),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1440,Z5185,Z1440,Z1440⟩,⟨(R Z2238 u108 108),Z6080,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3105,(R Z6936 u80 80),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3267 64),Z6997,(R u65 Z24 65)⟩,⟨Z746,Z4336,(R Z7804 u40 40),Z746⟩,⟨(R u29 Z1468 29),Z5236,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2300 45),Z6153,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3530,(R Z7180 u40 40),(R u84 Z183 84)⟩,⟨Z988,Z4563,Z988,Z988⟩,⟨(R u64 Z1626 64),Z5471,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2490 49),Z6401,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z406,Z3737,(R Z7405 u80 80),Z406⟩,⟨Z1154,(R Z4965 u127 127),Z1154,Z1154⟩,⟨Z1848,Z5612,Z1848,Z1848⟩,⟨(R u124 Z2662 124),Z6654,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z556,Z4115,(R Z7531 u40 40),Z556⟩,⟨Z1348,Z5096,Z1348,Z1348⟩,⟨(R u109 Z2110 109),(R Z5782 u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2928 113),Z6839,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3333,Z7049,(R u1 Z42 1)⟩,⟨Z783,Z4404,Z783,Z783⟩,⟨(R u93 Z1496 93),Z5262,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),Z6212,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3581,Z7235,(R u8 Z263 8)⟩,⟨(R u84 Z1031 84),(R Z4619 u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5512,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6464 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z483,Z3826,(R Z7424 u80 80),Z483⟩,⟨Z1186,Z4992,Z1186,Z1186⟩,⟨(R u109 Z1906 109),Z5657,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2744,Z6721,Z2744,Z2744⟩⟩,⟨⟨(R u44 Z572 44),Z4151,Z7633,(R u44 Z572 44)⟩,⟨Z1370,Z5125,Z1370,Z1370⟩,⟨Z2171,Z5874,Z2171,Z2171⟩,⟨(R u124 Z2987 124),Z6870,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3410,(R Z7076 u80 80),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4467 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1529 93),Z5296,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2356 109),Z6284,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z303 8),Z3632,(R Z7302 u80 80),(R u8 Z303 8)⟩,⟨(R u93 Z1083 93),(R Z4708 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1757,Z5540,Z1757,Z1757⟩,⟨(R u113 Z2549 113),Z6514,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z506,Z3875,(R Z7444 u80 80),Z506⟩,⟨(R u56 (R u8 Z1217 8) 56),(R Z5020 u127 127),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z1960,Z5700,Z1960,Z1960⟩,⟨(R Z2783 u120 120),(R Z6764 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z594,(R Z4188 u127 127),(R Z7663 u40 40),Z594⟩,⟨Z1409,(R Z5156 u127 127),Z1409,Z1409⟩,⟨Z2207,Z6012,Z2207,Z2207⟩,⟨(R u124 Z3035 124),(R Z6917 u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,Z7128,(R u65 Z128 65)⟩,⟨Z927,Z4527,Z927,Z927⟩,⟨(R u29 Z1566 29),Z5441,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2394 45),(R Z6328 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3680,Z7349,(R Z352 u103 103)⟩,⟨Z1124,Z4926,Z1124,Z1124⟩,⟨(R Z1814 u103 103),(R Z5580 u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),Z6560,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z535,Z4066,(R (R Z7466 u40 40) u80 80),Z535⟩,⟨Z1307,Z5059,Z1307,Z1307⟩,⟨(R u39 Z1989 39),Z5736,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6790 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z671,Z4230,Z7736,Z671⟩,⟨(R u84 Z1444 84),Z5210,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u44 Z2243 44),Z6088,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6941 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3170 64),(R Z6951 u40 40),(R u1 Z5 1)⟩,⟨Z695,Z4247,Z7761,Z695⟩,⟨(R u124 Z1449 124),Z5220,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u44 Z2251 44),(R Z6110 u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩⟩,⟨⟨(R u8 Z146 8),Z3489,Z7143,(R u8 Z146 8)⟩,⟨(R Z958 u20 20),Z4533,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1581 93),Z5452,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),(R Z6338 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z359 8),Z3708,(R Z7371 u40 40),(R u8 Z359 8)⟩,⟨Z1135,Z4935,Z1135,Z1135⟩,⟨Z1821,Z5596,Z1821,Z1821⟩,⟨(R u113 Z2604 113),Z6582,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z542,Z4080,(R Z7480 u80 80),Z542⟩,⟨Z1321,Z5066,Z1321,Z1321⟩,⟨(R (R u39 Z2001 39) u40 40),Z5745,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R u56 Z2847 56),Z6808,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 (R u56 Z3278 56) 64),Z7007,(R u65 Z29 65)⟩,⟨Z768,Z4352,(R Z7810 u40 40),Z768⟩,⟨(R u29 Z1483 29),(R Z5246 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2310 45),Z6172,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3538,(R Z7192 u80 80),(R u65 Z221 65)⟩,⟨(R u84 Z1020 84),(R Z4585 u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1654 u128 128),Z5479,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2505 49),Z6416,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3763,(R Z7411 u80 80),(R u65 Z441 65)⟩,⟨Z1167,Z4973,Z1167,Z1167⟩,⟨Z1857,(R Z5624 u127 127),Z1857,Z1857⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6676,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z561,Z4122,(R Z7541 u40 40),Z561⟩,⟨Z1354,Z5104,Z1354,Z1354⟩,⟨(R u109 Z2128 109),(R Z5806 u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2965,(R Z6848 u40 40),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,(R Z7060 u40 40),(R u65 Z63 65)⟩,⟨(R u8 Z788 8),Z4426,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u29 Z1501 29),Z5270,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),Z6238,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z290,Z3591,Z7259,Z290⟩,⟨(R u84 Z1036 84),Z4666,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1733,Z5521,Z1733,Z1733⟩,⟨Z2522,Z6479,Z2522,Z2522⟩⟩,⟨⟨Z491,Z3843,(R Z7430 u80 80),Z491⟩,⟨Z1198,Z5002,Z1198,Z1198⟩,⟨Z1942,Z5666,Z1942,Z1942⟩,⟨Z2752,(R Z6733 u80 80),Z2752,Z2752⟩⟩,⟨⟨Z577,Z4166,Z7643,Z577⟩,⟨Z1380,Z5138,Z1380,Z1380⟩,⟨(R Z2184 u108 108),Z5968,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2999,Z6891,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3428,(R Z7087 u40 40),(R u1 Z101 1)⟩,⟨Z900,Z4479,Z900,Z900⟩,⟨(R u93 Z1534 93),(R Z5306 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2361 109),(R Z6300 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3642,(R Z7312 u40 40),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1102,Z4906,Z1102,Z1102⟩,⟨Z1763,Z5549,Z1763,Z1763⟩,⟨(R u113 Z2554 113),Z6526,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z511,Z3881,(R Z7451 u80 80),Z511⟩,⟨(R u84 Z1238 84),(R Z5028 u127 127),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1965,Z5711,Z1965,Z1965⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6775,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4206,Z7688,(R (R Z614 u80 80) u108 108)⟩,⟨Z1414,(R Z5164 u127 127),Z1414,Z1414⟩,⟨Z2231,(R Z6042 u80 80),Z2231,Z2231⟩,⟨(R u124 Z3093 124),Z6927,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3206 u128 128),(R Z6974 u40 40),(R u1 Z11 1)⟩,⟨(R Z719 u80 80),(R Z4252 u127 127),(R Z7774 u40 40),(R Z719 u80 80)⟩,⟨(R u84 Z1453 84),Z5224,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u44 Z2260 44),Z6124,(R u44 Z2260 44),(R u44 Z2260 44)⟩⟩,⟨⟨(R u8 Z159 8),Z3498,(R Z7150 u40 40),(R u8 Z159 8)⟩,⟨(R u84 Z968 84),Z4546,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1593 93),Z5457,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u64 (R u44 Z2454 44) 64),(R Z6343 u80 80),(R u64 (R u44 Z2454 44) 64),(R u64 (R u44 Z2454 44) 64)⟩⟩,⟨⟨(R u8 Z367 8),Z3725,Z7390,(R u8 Z367 8)⟩,⟨Z1142,Z4954,Z1142,Z1142⟩,⟨Z1828,Z5601,Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z6596,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z546,Z4087,(R Z7493 u40 40),Z546⟩,⟨Z1328,(R Z5072 u127 127),Z1328,Z1328⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5759,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6819,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,(R Z7014 u40 40),(R u65 Z34 65)⟩,⟨(R Z773 u80 80),Z4370,Z7846,(R Z773 u80 80)⟩,⟨(R u93 Z1488 93),Z5251,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z6184,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3563,(R Z7197 u80 80),(R u65 Z233 65)⟩,⟨(R u84 Z1024 84),Z4594,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5497,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2509 113),Z6432,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z459,Z3774,(R (R Z7415 u40 40) u80 80),Z459⟩,⟨Z1173,Z4980,Z1173,Z1173⟩,⟨(R Z1866 u108 108),Z5641,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2713 113),Z6682,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z565,Z4134,Z7559,Z565⟩,⟨Z1358,Z5113,Z1358,Z1358⟩,⟨Z2144,Z5845,Z2144,Z2144⟩,⟨(R u124 Z2973 124),Z6853,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3366,(R Z7068 u80 80),(R u65 Z67 65)⟩,⟨(R u8 Z792 8),Z4442,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u29 Z1506 29),(R Z5276 u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2333 45),Z6252,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3596,(R Z7294 u80 80),(R Z294 u72 72)⟩,⟨(R u84 Z1040 84),(R Z4672 u127 127),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1737,Z5527,Z1737,Z1737⟩,⟨(R u49 Z2526 49),Z6494,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z498,Z3856,(R Z7435 u80 80),Z498⟩,⟨Z1203,Z5007,Z1203,Z1203⟩,⟨(R Z1947 u40 40),Z5674,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2770,Z6743,Z2770,Z2770⟩⟩,⟨⟨(R u44 Z581 44),Z4170,(R Z7652 u40 40),(R u44 Z581 44)⟩,⟨Z1394,Z5143,Z1394,Z1394⟩,⟨Z2189,Z5990,Z2189,Z2189⟩,⟨(R Z3022 u60 60),Z6896,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3452,Z7107,(R u65 Z115 65)⟩,⟨(R u84 Z920 84),Z4514,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1553,Z5422,Z1553,Z1553⟩,⟨(R u109 Z2365 109),(R Z6305 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z340,Z3651,Z7332,Z340⟩,⟨Z1111,Z4911,Z1111,Z1111⟩,⟨Z1789,(R Z5558 u127 127),Z1789,Z1789⟩,⟨(R u113 Z2558 113),(R Z6537 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z519,Z3885,(R Z7457 u80 80),Z519⟩,⟨(R u29 Z1267 29),Z5042,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1969,Z5718,Z1969,Z1969⟩,⟨(R u39 Z2803 39),(R Z6782 u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4214,Z7699,(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5177 u127 127),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2235,Z6056,Z2235,Z2235⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6933 u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3216 64),Z6992,(R u65 Z21 65)⟩,⟨Z724,Z4328,Z7785,Z724⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5230,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z6140 u40 40),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩⟩,⟨⟨(R u84 Z177 84),Z3506,(R Z7173 u80 80),(R u84 Z177 84)⟩,⟨Z979,(R Z4551 u127 127),Z979,Z979⟩,⟨Z1623,(R Z5463 u127 127),Z1623,Z1623⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6370 u40 40),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R (R u8 Z377 8) u40 40),Z3732,(R Z7401 u80 80),(R (R u8 Z377 8) u40 40)⟩,⟨Z1146,Z4960,Z1146,Z1146⟩,⟨(R u44 Z1838 44),(R Z5607 u127 127),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2626,(R Z6613 u40 40),Z2626,Z2626⟩⟩,⟨⟨Z551,Z4099,Z7522,Z551⟩,⟨Z1341,Z5092,Z1341,Z1341⟩,⟨(R u45 Z2084 45),Z5777,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2916,Z6825,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3324,(R Z7038 u80 80),(R u1 Z38 1)⟩,⟨(R u8 Z779 8),Z4386,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u93 Z1492 93),Z5258,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z6192,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u8 Z259 8),Z3572,Z7204,(R u8 Z259 8)⟩,⟨(R u84 Z1028 84),Z4615,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5508 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z6452,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z478,Z3799,(R Z7420 u80 80),Z478⟩,⟨Z1181,Z4989,Z1181,Z1181⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5652 u127 127),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2731,Z6696,Z2731,Z2731⟩⟩,⟨⟨(R u44 Z569 44),Z4146,Z7599,(R u44 Z569 44)⟩,⟨Z1365,Z5118,Z1365,Z1365⟩,⟨Z2156,(R Z5856 u127 127),Z2156,Z2156⟩,⟨(R u124 Z2984 124),(R Z6859 u40 40),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3397,(R Z7072 u80 80),(R u65 Z71 65)⟩,⟨(R u8 Z797 8),Z4452,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u29 Z1510 29),(R Z5284 u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2337 45),Z6274,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3617,(R Z7298 u80 80),(R Z299 u72 72)⟩,⟨(R u93 Z1070 93),Z4702,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1753,Z5535,Z1753,Z1753⟩,⟨(R u49 Z2530 49),Z6510,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z502,Z3868,(R Z7440 u80 80),Z502⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5015,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z1954,(R Z5692 u127 127),Z1954,Z1954⟩,⟨Z2780,Z6752,Z2780,Z2780⟩⟩,⟨⟨(R u44 Z585 44),Z4184,Z7658,(R u44 Z585 44)⟩,⟨Z1406,Z5151,Z1406,Z1406⟩,⟨(R u44 Z2199 44),Z6006,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3029 124),Z6906,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3458,Z7119,(R u65 Z125 65)⟩,⟨(R u84 Z924 84),Z4519,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1557 29),(R Z5430 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),(R Z6309 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3675,Z7341,(R (R Z349 u72 72) u103 103)⟩,⟨Z1118,(R Z4920 u127 127),Z1118,Z1118⟩,⟨Z1811,Z5575,Z1811,Z1811⟩,⟨(R u49 Z2578 49),Z6550,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z531,Z4054,(R (R Z7463 u40 40) u80 80),Z531⟩,⟨(R u93 Z1292 93),(R Z5050 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,(R Z5724 u127 127),Z1974,Z1974⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6787 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4219,Z7725,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1441 84),(R Z5186 u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2239 u108 108),Z6081,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6937 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3268 64),(R Z7001 u40 40),(R u65 Z25 65)⟩,⟨Z747,Z4342,(R Z7805 u40 40),Z747⟩,⟨(R u29 Z1470 29),Z5237,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2303 45),Z6155,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3531,(R Z7188 u80 80),(R u84 Z187 84)⟩,⟨(R u84 Z1016 84),Z4568,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1627,(R Z5472 u127 127),Z1627,Z1627⟩,⟨(R u49 Z2492 49),Z6404,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3738,(R Z7406 u80 80),(R u1 Z408 1)⟩,⟨Z1155,Z4967,Z1155,Z1155⟩,⟨Z1850,Z5615,Z1850,Z1850⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6656,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z557,(R Z4117 u127 127),Z7533,Z557⟩,⟨Z1349,Z5097,Z1349,Z1349⟩,⟨(R u109 Z2115 109),(R Z5788 u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),(R Z6840 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3335,(R Z7053 u80 80),(R u1 Z43 1)⟩,⟨Z784,Z4414,Z784,Z784⟩,⟨(R u93 Z1497 93),Z5263,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),Z6214,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z267,Z3582,Z7239,Z267⟩,⟨(R u84 Z1032 84),(R Z4620 u127 127),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5514,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z6472,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z485,Z3829,(R Z7425 u80 80),Z485⟩,⟨Z1193,Z4993,Z1193,Z1193⟩,⟨(R Z1920 u103 103),Z5658,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2747 56),Z6722,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z573,Z4154,Z7634,Z573⟩,⟨Z1374,(R Z5126 u127 127),Z1374,Z1374⟩,⟨Z2179,(R Z5894 u80 80),Z2179,Z2179⟩,⟨(R u124 Z2988 124),Z6876,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3413,(R Z7077 u80 80),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4471,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1530 93),(R Z5297 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2357 109),Z6288,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z305 8),Z3633,(R Z7303 u80 80),(R u8 Z305 8)⟩,⟨Z1091,(R Z4730 u127 127),Z1091,Z1091⟩,⟨Z1759,(R Z5541 u127 127),Z1759,Z1759⟩,⟨(R u113 Z2550 113),Z6516,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z507,Z3877,(R (R Z7445 u40 40) u80 80),Z507⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5022,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z1961,(R Z5701 u127 127),Z1961,Z1961⟩,⟨(R Z2784 u120 120),Z6766,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z599,Z4194,Z7673,Z599⟩,⟨Z1410,Z5158,Z1410,Z1410⟩,⟨Z2209,Z6016,Z2209,Z2209⟩,⟨(R Z3051 u127 127),Z6921,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3464,Z7131,(R u65 Z129 65)⟩,⟨Z929,Z4528,Z929,Z929⟩,⟨(R u29 Z1567 29),(R Z5442 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),(R Z6330 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z354 8),Z3682,Z7353,(R u8 Z354 8)⟩,⟨Z1125,Z4927,Z1125,Z1125⟩,⟨Z1815,(R Z5586 u127 127),Z1815,Z1815⟩,⟨(R u49 Z2590 49),Z6564,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z536,Z4070,(R Z7474 u80 80),Z536⟩,⟨Z1309,Z5061,Z1309,Z1309⟩,⟨(R u39 Z1996 39),(R Z5737 u127 127),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2841 56),(R Z6791 u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z682,Z4231,Z7737,Z682⟩,⟨Z1445,Z5212,Z1445,Z1445⟩,⟨(R u44 Z2244 44),Z6092,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6942 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3183,(R Z6963 u40 40),(R u1 Z7 1)⟩,⟨Z696,Z4248,(R Z7770 u40 40),Z696⟩,⟨(R u84 Z1450 84),(R Z5221 u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u44 Z2253 44),(R Z6111 u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩⟩,⟨⟨(R u8 Z148 8),Z3493,(R Z7146 u40 40),(R u8 Z148 8)⟩,⟨(R Z959 u20 20),Z4534,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1582 93),(R Z5453 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2412 109),(R Z6340 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u8 Z361 8),Z3710,(R Z7373 u40 40),(R u8 Z361 8)⟩,⟨Z1137,(R Z4936 u127 127),Z1137,Z1137⟩,⟨Z1822,(R Z5597 u127 127),Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z6584,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z543,Z4082,(R Z7481 u80 80),Z543⟩,⟨Z1322,Z5067,Z1322,Z1322⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z5746 u127 127),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6809,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 (R u56 Z3279 56) 64),(R Z7010 u40 40),(R u65 Z30 65)⟩,⟨Z770,Z4362,Z7833,Z770⟩,⟨(R u93 Z1484 93),Z5247,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2312 45),(R Z6174 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3540,(R Z7193 u80 80),(R u65 Z226 65)⟩,⟨(R u84 Z1021 84),(R Z4586 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5480 u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2506 113),(R Z6420 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3765,(R Z7412 u80 80),(R u65 Z446 65)⟩,⟨Z1169,Z4974,Z1169,Z1169⟩,⟨Z1860,Z5632,Z1860,Z1860⟩,⟨Z2681,Z6678,Z2681,Z2681⟩⟩,⟨⟨Z562,Z4123,(R Z7542 u40 40),Z562⟩,⟨Z1355,Z5105,Z1355,Z1355⟩,⟨Z2133,(R Z5810 u127 127),Z2133,Z2133⟩,⟨(R Z2969 u60 60),Z6850,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3355,Z7063,(R u65 Z64 65)⟩,⟨Z789,Z4430,Z789,Z789⟩,⟨(R u29 Z1502 29),Z5271,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z6244,Z2329,Z2329⟩⟩,⟨⟨Z291,Z3593,Z7261,Z291⟩,⟨(R u84 Z1037 84),Z4667,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1734,Z5522,Z1734,Z1734⟩,⟨(R u49 Z2523 49),Z6480,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z492,Z3847,(R Z7431 u80 80),Z492⟩,⟨Z1199,Z5003,Z1199,Z1199⟩,⟨Z1943,Z5667,Z1943,Z1943⟩,⟨Z2754,Z6738,Z2754,Z2754⟩⟩,⟨⟨(R u44 Z578 44),Z4167,(R Z7644 u40 40),(R u44 Z578 44)⟩,⟨Z1381,Z5139,Z1381,Z1381⟩,⟨(R Z2185 u108 108),Z5980,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3015,Z6892,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3430,Z7091,(R u1 Z102 1)⟩,⟨(R Z904 u20 20),Z4487,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1535 93),(R Z5312 u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2362 109),(R Z6301 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u39 Z316 39),Z3644,Z7318,(R u39 Z316 39)⟩,⟨Z1106,Z4907,Z1106,Z1106⟩,⟨Z1765,(R Z5550 u127 127),Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z6528,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z512,Z3882,(R (R Z7453 u40 40) u80 80),Z512⟩,⟨(R (R Z1251 u72 72) u120 120),Z5037,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1966,Z5712,Z1966,Z1966⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6777,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4210,(R Z7689 u40 40),(R (R Z616 u80 80) u108 108)⟩,⟨Z1416,Z5172,Z1416,Z1416⟩,⟨Z2232,(R Z6044 u80 80),Z2232,Z2232⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6928,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3207 u128 128),(R Z6984 u40 40),(R u1 Z18 1)⟩,⟨(R Z720 u80 80),Z4314,Z7782,(R Z720 u80 80)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5225,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R (R u44 Z2263 44) u60 60),Z6126,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩⟩,⟨⟨(R Z165 u20 20),Z3500,Z7159,(R Z165 u20 20)⟩,⟨(R u84 Z969 84),Z4547,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1604 u127 127),Z5458,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6344 u80 80),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u8 Z370 8),Z3726,(R Z7398 u80 80),(R u8 Z370 8)⟩,⟨Z1143,Z4955,Z1143,Z1143⟩,⟨(R u44 Z1832 44),Z5602,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2615 113),(R Z6608 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z547,Z4094,Z7503,Z547⟩,⟨Z1329,Z5088,Z1329,Z1329⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5760 u127 127),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6820,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3318,Z7023,Z35⟩,⟨(R Z774 u80 80),Z4378,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1489 93),Z5253,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z6187,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z244,Z3564,(R Z7198 u80 80),Z244⟩,⟨(R u84 Z1025 84),Z4595,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5498 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z6436,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z471,Z3793,(R Z7417 u80 80),Z471⟩,⟨Z1177,Z4981,Z1177,Z1177⟩,⟨(R Z1868 u108 108),(R Z5642 u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2714 113),Z6683,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z566,Z4138,Z7588,Z566⟩,⟨Z1359,(R Z5114 u127 127),Z1359,Z1359⟩,⟨(R u44 Z2150 44),(R Z5846 u127 127),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z2975 124),Z6854,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3392,(R Z7069 u80 80),(R u65 Z68 65)⟩,⟨Z793,Z4444,Z793,Z793⟩,⟨(R u29 Z1507 29),Z5279,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2334 45),Z6256,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3613,(R Z7295 u80 80),(R Z295 u72 72)⟩,⟨(R u84 Z1041 84),Z4687,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1749,Z5530,Z1749,Z1749⟩,⟨(R u49 Z2527 49),Z6496,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z499,Z3857,(R (R Z7436 u40 40) u80 80),Z499⟩,⟨(R u8 Z1204 8),Z5010,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1948 u40 40),Z5678,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2777,Z6744,Z2777,Z2777⟩⟩,⟨⟨Z582,Z4171,Z7654,Z582⟩,⟨Z1396,Z5146,Z1396,Z1396⟩,⟨(R u44 Z2191 44),Z5992,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3023 u60 60),Z6897,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3454,(R Z7110 u40 40),(R u65 Z116 65)⟩,⟨(R u84 Z921 84),Z4515,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1554 29),Z5425,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,(R Z6306 u80 80),Z2382,Z2382⟩⟩,⟨⟨Z343,Z3671,Z7334,Z343⟩,⟨Z1114,Z4912,Z1114,Z1114⟩,⟨Z1799,Z5567,Z1799,Z1799⟩,⟨Z2575,(R Z6539 u40 40),Z2575,Z2575⟩⟩,⟨⟨Z522,Z3886,(R Z7458 u80 80),Z522⟩,⟨(R u93 Z1281 93),Z5045,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,Z5719,Z1971,Z1971⟩,⟨(R u39 Z2807 39),(R Z6783 u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4215,(R Z7706 u40 40),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5181,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2236 u108 108),Z6064,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z6934 u80 80),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3237,(R Z6993 u40 40),(R u65 Z22 65)⟩,⟨Z729,Z4330,Z7789,Z729⟩,⟨(R u124 Z1458 124),Z5233,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2297 45),Z6148,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3527,Z7176,(R u84 Z181 84)⟩,⟨Z980,(R Z4552 u127 127),Z980,Z980⟩,⟨(R u64 Z1624 64),Z5467,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R Z6372 u40 40),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R (R u8 Z378 8) u40 40),Z3733,(R Z7402 u80 80),(R (R u8 Z378 8) u40 40)⟩,⟨Z1147,Z4961,Z1147,Z1147⟩,⟨Z1845,Z5610,Z1845,Z1845⟩,⟨Z2628,(R Z6616 u40 40),Z2628,Z2628⟩⟩,⟨⟨Z554,Z4102,(R Z7523 u40 40),Z554⟩,⟨Z1343,Z5093,Z1343,Z1343⟩,⟨(R u45 Z2090 45),(R Z5778 u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2921 113),Z6829,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,Z7042,(R u1 Z39 1)⟩,⟨Z781,Z4395,Z781,Z781⟩,⟨(R u93 Z1493 93),Z5259,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z6200,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3574,(R Z7207 u40 40),(R u8 Z261 8)⟩,⟨(R u84 Z1029 84),Z4616,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5509,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z6456,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z481,Z3800,(R Z7421 u80 80),Z481⟩,⟨Z1182,(R Z4990 u127 127),Z1182,Z1182⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5653,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2734,Z6704,Z2734,Z2734⟩⟩,⟨⟨Z570,Z4147,(R Z7608 u40 40),Z570⟩,⟨Z1368,Z5121,Z1368,Z1368⟩,⟨Z2161,(R Z5862 u127 127),Z2161,Z2161⟩,⟨(R u124 Z2985 124),(R Z6861 u40 40),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨Z88,Z3399,(R Z7073 u80 80),Z88⟩,⟨(R u49 (R u1 Z840 1) 49),Z4462,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),Z5292,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),Z6276,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z300,Z3618,(R (R Z7299 u40 40) u80 80),Z300⟩,⟨(R u93 Z1076 93),Z4704,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1755,Z5536,Z1755,Z1755⟩,⟨(R u49 Z2531 49),Z6511,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z503,Z3873,(R Z7441 u80 80),Z503⟩,⟨(R u8 Z1215 8),Z5016,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1956,Z5696,Z1956,Z1956⟩,⟨(R Z2781 u120 120),Z6753,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z586,(R Z4186 u127 127),(R Z7661 u40 40),Z586⟩,⟨Z1407,Z5152,Z1407,Z1407⟩,⟨Z2204,Z6008,Z2204,Z2204⟩,⟨(R u124 Z3033 124),Z6912,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,Z7123,(R u65 Z126 65)⟩,⟨(R u84 Z925 84),Z4520,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1564 29),Z5436,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),(R Z6312 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3677,(R Z7345 u40 40),(R (R Z350 u72 72) u103 103)⟩,⟨Z1119,Z4922,Z1119,Z1119⟩,⟨(R Z1812 u103 103),(R Z5576 u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2579 49),Z6552,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z533,Z4055,(R (R Z7464 u40 40) u80 80),Z533⟩,⟨(R u93 Z1293 93),(R Z5056 u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,Z5732,Z1975,Z1975⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6788 u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4226,(R Z7733 u40 40),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1442,(R Z5192 u127 127),Z1442,Z1442⟩,⟨(R Z2240 u108 108),Z6082,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6938 u40 40) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 (R u56 Z3272 56) 64),Z7003,(R u65 Z26 65)⟩,⟨Z748,Z4346,(R Z7806 u40 40),Z748⟩,⟨(R u29 Z1474 29),Z5240,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2304 45),Z6156,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3533,(R Z7189 u80 80),(R Z189 u72 72)⟩,⟨(R u84 Z1017 84),Z4582,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1637,Z5474,Z1637,Z1637⟩,⟨(R u49 Z2493 49),Z6406,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z429,Z3739,(R Z7407 u80 80),Z429⟩,⟨Z1160,Z4968,Z1160,Z1160⟩,⟨Z1851,(R Z5616 u127 127),Z1851,Z1851⟩,⟨(R u84 Z2664 84),Z6660,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z558,(R Z4118 u127 127),Z7534,Z558⟩,⟨Z1350,Z5100,Z1350,Z1350⟩,⟨(R u109 Z2116 109),Z5797,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2934 113),Z6842,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3337,Z7056,(R u1 Z44 1)⟩,⟨(R u8 Z785 8),(R Z4418 u127 127),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u93 Z1498 93),Z5266,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),Z6220,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z281,Z3585,Z7246,Z281⟩,⟨(R u84 Z1033 84),Z4651,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1712,Z5516,Z1712,Z1712⟩,⟨(R u113 Z2518 113),Z6474,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z486,Z3830,(R (R Z7426 u40 40) u80 80),Z486⟩,⟨Z1195,Z4997,Z1195,Z1195⟩,⟨Z1924,Z5661,Z1924,Z1924⟩,⟨(R u56 Z2748 56),(R Z6723 u40 40),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u44 Z574 44),Z4155,(R Z7635 u40 40),(R u44 Z574 44)⟩,⟨Z1375,Z5128,Z1375,Z1375⟩,⟨Z2180,Z5956,Z2180,Z2180⟩,⟨Z2990,Z6884,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3417,(R Z7078 u80 80),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4472,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),Z5301,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),(R Z6294 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u8 Z306 8),Z3637,(R Z7304 u80 80),(R u8 Z306 8)⟩,⟨Z1095,(R Z4731 u127 127),Z1095,Z1095⟩,⟨Z1760,Z5544,Z1760,Z1760⟩,⟨(R u113 Z2551 113),Z6520,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z508,Z3878,(R Z7447 u80 80),Z508⟩,⟨(R u84 Z1228 84),Z5023,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1962,(R Z5707 u127 127),Z1962,Z1962⟩,⟨Z2785,Z6768,Z2785,Z2785⟩⟩,⟨⟨Z605,Z4198,Z7674,Z605⟩,⟨Z1411,Z5159,Z1411,Z1411⟩,⟨Z2215,Z6020,Z2215,Z2215⟩,⟨(R u124 Z3080 124),Z6923,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3465,Z7133,(R u65 Z130 65)⟩,⟨Z934,Z4530,Z934,Z934⟩,⟨(R u29 Z1568 29),Z5443,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6332 u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R u8 Z355 8),Z3684,Z7356,(R u8 Z355 8)⟩,⟨Z1131,Z4928,Z1131,Z1131⟩,⟨(R Z1817 u103 103),Z5587,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),(R Z6572 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z537,Z4074,(R Z7475 u80 80),Z537⟩,⟨Z1310,Z5062,Z1310,Z1310⟩,⟨(R (R u39 Z1998 39) u40 40),Z5738,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6796,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z692,Z4234,(R Z7742 u40 40),Z692⟩,⟨(R u124 Z1446 124),Z5213,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2246 44),Z6096,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6943 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3202,Z6971,(R u1 Z9 1)⟩,⟨Z714,(R Z4250 u127 127),(R Z7771 u40 40),Z714⟩,⟨Z1451,Z5222,Z1451,Z1451⟩,⟨(R u44 Z2255 44),(R Z6112 u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩⟩,⟨⟨(R u8 Z152 8),Z3495,(R Z7147 u40 40),(R u8 Z152 8)⟩,⟨(R Z960 u20 20),Z4535,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1590 93),Z5454,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),(R Z6341 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z364 8),Z3718,(R Z7375 u40 40),(R u8 Z364 8)⟩,⟨Z1138,Z4952,Z1138,Z1138⟩,⟨(R u44 Z1826 44),Z5598,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2612 113),Z6588,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z544,Z4083,(R Z7484 u80 80),Z544⟩,⟨Z1323,Z5068,Z1323,Z1323⟩,⟨Z2067,(R Z5752 u127 127),Z2067,Z2067⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6812,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3280 64),(R Z7011 u40 40),(R u65 Z31 65)⟩,⟨(R Z771 u80 80),(R Z4366 u127 127),Z7835,(R Z771 u80 80)⟩,⟨(R u93 Z1485 93),Z5248,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),(R Z6176 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3542,(R (R Z7194 u40 40) u80 80),(R u65 Z227 65)⟩,⟨(R u84 Z1022 84),(R Z4587 u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5489,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2507 113),Z6428,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3767,(R Z7413 u80 80),(R u65 Z447 65)⟩,⟨Z1170,Z4977,Z1170,Z1170⟩,⟨Z1863,Z5636,Z1863,Z1863⟩,⟨(R u49 Z2682 49),Z6680,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z563,Z4124,(R Z7543 u40 40),Z563⟩,⟨Z1356,Z5109,Z1356,Z1356⟩,⟨Z2136,(R Z5816 u127 127),Z2136,Z2136⟩,⟨(R Z2970 u60 60),Z6851,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,Z7064,(R u65 Z65 65)⟩,⟨Z790,Z4431,Z790,Z790⟩,⟨(R u29 Z1503 29),Z5272,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2330 45),Z6248,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z292,Z3594,Z7285,Z292⟩,⟨(R u84 Z1038 84),(R Z4670 u127 127),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1735,Z5523,Z1735,Z1735⟩,⟨(R u49 Z2524 49),Z6484,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z496,Z3850,(R Z7432 u80 80),Z496⟩,⟨Z1200,Z5005,Z1200,Z1200⟩,⟨(R Z1945 u40 40),Z5670,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2768,Z6739,Z2768,Z2768⟩⟩,⟨⟨Z579,Z4168,Z7646,Z579⟩,⟨Z1383,Z5141,Z1383,Z1383⟩,⟨(R Z2186 u108 108),Z5984,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3018,(R Z6893 u40 40),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3434,Z7096,(R u1 Z103 1)⟩,⟨(R Z906 u20 20),Z4507,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1536 93),Z5420,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2363 109),(R Z6303 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z317,Z3647,Z7322,Z317⟩,⟨Z1107,Z4909,Z1107,Z1107⟩,⟨(R u39 Z1770 39),Z5554,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2556 113),Z6534,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z516,Z3883,(R Z7455 u80 80),Z516⟩,⟨Z1254,Z5040,Z1254,Z1254⟩,⟨Z1967,Z5715,Z1967,Z1967⟩,⟨(R u56 Z2796 56),(R Z6779 u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4211,Z7691,(R (R Z617 u80 80) u108 108)⟩,⟨Z1419,Z5173,Z1419,Z1419⟩,⟨Z2233,Z6052,Z2233,Z2233⟩,⟨(R (R u124 Z3100 124) u128 128),Z6930,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3208 u128 128),Z6987,(R u65 Z19 65)⟩,⟨(R Z721 u80 80),Z4318,Z7783,(R Z721 u80 80)⟩,⟨(R u124 Z1455 124),Z5228,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6127,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩⟩,⟨⟨(R u84 Z175 84),Z3503,Z7163,(R u84 Z175 84)⟩,⟨(R u84 Z971 84),Z4548,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1606,Z5459,Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u108 108),Z6350,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u8 Z374 8),Z3729,(R Z7399 u80 80),(R u8 Z374 8)⟩,⟨Z1144,Z4956,Z1144,Z1144⟩,⟨(R u44 Z1833 44),Z5603,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2616 113),(R Z6610 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z548,Z4095,(R Z7504 u40 40),Z548⟩,⟨Z1330,Z5090,Z1330,Z1330⟩,⟨(R (R Z2082 u72 72) u120 120),Z5772,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u56 (R Z2863 u40 40) 56),(R Z6821 u40 40),(R u56 (R Z2863 u40 40) 56),(R u56 (R Z2863 u40 40) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,Z7029,(R u1 Z36 1)⟩,⟨Z776,Z4380,Z776,Z776⟩,⟨(R u93 Z1490 93),Z5256,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),Z6188,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z247,Z3566,(R Z7199 u80 80),Z247⟩,⟨(R u84 Z1026 84),Z4599,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5501,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),Z6440,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z472,Z3794,(R Z7418 u80 80),Z472⟩,⟨Z1178,Z4982,Z1178,Z1178⟩,⟨(R Z1869 u108 108),Z5645,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2719 113),Z6684,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z567,Z4142,Z7595,Z567⟩,⟨Z1360,Z5116,Z1360,Z1360⟩,⟨(R u44 Z2151 44),(R Z5852 u127 127),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z2976 124),(R Z6857 u40 40),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3393,(R Z7070 u80 80),(R u65 Z69 65)⟩,⟨(R u8 Z794 8),Z4446,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u29 Z1508 29),Z5280,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2335 45),Z6260,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3614,(R Z7296 u80 80),(R Z296 u72 72)⟩,⟨Z1042,(R Z4690 u127 127),Z1042,Z1042⟩,⟨Z1750,(R Z5531 u127 127),Z1750,Z1750⟩,⟨(R u49 Z2528 49),Z6500,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z500,Z3861,(R Z7438 u80 80),Z500⟩,⟨(R u56 Z1205 56),(R Z5011 u127 127),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z1950 u40 40),(R Z5679 u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2778,Z6748,Z2778,Z2778⟩⟩,⟨⟨(R u44 Z583 44),Z4182,Z7655,(R u44 Z583 44)⟩,⟨Z1402,(R Z5147 u127 127),Z1402,Z1402⟩,⟨(R u44 Z2197 44),Z5994,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3024 u60 60),Z6901,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3455,Z7113,(R u65 Z117 65)⟩,⟨(R u84 Z922 84),Z4516,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1555 29),Z5426,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),(R Z6307 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z347 u72 72),Z3672,(R Z7335 u40 40),(R Z347 u72 72)⟩,⟨Z1116,Z4916,Z1116,Z1116⟩,⟨Z1800,Z5570,Z1800,Z1800⟩,⟨(R u49 Z2576 49),Z6546,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z525,Z4050,(R Z7459 u80 80),Z525⟩,⟨(R u93 Z1286 93),(R Z5046 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,Z5720,Z1972,Z1972⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6784 u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4216,(R Z7707 u40 40),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5182 u127 127),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2237 u108 108),Z6068,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),(R Z6935 u80 80),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R u56 Z3266 56) 64),Z6995,(R u65 Z23 65)⟩,⟨Z745,Z4332,(R Z7803 u40 40),Z745⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z5234 u127 127),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2299 45),Z6150,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z182,Z3528,Z7177,Z182⟩,⟨Z982,Z4555,Z982,Z982⟩,⟨(R u64 Z1625 64),Z5468,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6382,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R (R u8 Z379 8) u40 40),Z3735,(R (R Z7403 u40 40) u80 80),(R (R u8 Z379 8) u40 40)⟩,⟨Z1148,Z4964,Z1148,Z1148⟩,⟨Z1847,Z5611,Z1847,Z1847⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6620 u40 40),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z555,Z4114,Z7525,Z555⟩,⟨Z1347,Z5095,Z1347,Z1347⟩,⟨(R u45 Z2095 45),Z5781,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2927 113),Z6830,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3328,Z7048,(R u1 Z41 1)⟩,⟨(R u8 Z782 8),Z4402,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u93 Z1495 93),Z5261,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),(R Z6204 u40 40),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3575,Z7227,(R u8 Z262 8)⟩,⟨(R u84 Z1030 84),(R Z4618 u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5510,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z6460,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z482,Z3823,(R Z7423 u80 80),Z482⟩,⟨Z1184,Z4991,Z1184,Z1184⟩,⟨(R u109 Z1905 109),Z5654,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2738 56),(R Z6716 u80 80),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z571,Z4148,Z7625,Z571⟩,⟨Z1369,Z5122,Z1369,Z1369⟩,⟨Z2170,(R Z5868 u127 127),Z2170,Z2170⟩,⟨(R u124 Z2986 124),Z6869,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3405,(R (R Z7074 u40 40) u80 80),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4466 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),Z5293,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2339 45),Z6280,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u8 Z302 8),Z3620,(R Z7301 u80 80),(R u8 Z302 8)⟩,⟨(R u93 Z1082 93),(R Z4706 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1756,Z5537,Z1756,Z1756⟩,⟨(R u49 Z2532 49),Z6512,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z504,Z3874,(R Z7442 u80 80),Z504⟩,⟨(R u56 Z1216 56),Z5019,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1957,(R Z5697 u127 127),Z1957,Z1957⟩,⟨(R Z2782 u120 120),(R Z6756 u40 40),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z593,(R Z4187 u127 127),(R Z7662 u40 40),Z593⟩,⟨Z1408,Z5155,Z1408,Z1408⟩,⟨Z2205,Z6010,Z2205,Z2205⟩,⟨(R u124 Z3034 124),Z6913,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,Z7124,(R u65 Z127 65)⟩,⟨Z926,Z4526,Z926,Z926⟩,⟨(R u29 Z1565 29),Z5438,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6316 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3679,Z7348,(R (R Z351 u72 72) u103 103)⟩,⟨Z1121,Z4923,Z1121,Z1121⟩,⟨(R Z1813 u103 103),Z5579,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2588 49),Z6556,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z534,Z4062,(R (R Z7465 u40 40) u80 80),Z534⟩,⟨Z1304,Z5058,Z1304,Z1304⟩,⟨Z1976,Z5733,Z1976,Z1976⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6789 u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4227,Z7735,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1443 124),Z5208,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2241,Z6084,Z2241,Z2241⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6940 u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 (R u56 Z3273 56) 64),Z7004,(R u65 Z27 65)⟩,⟨Z750,Z4348,(R Z7808 u40 40),Z750⟩,⟨(R u29 Z1476 29),Z5242,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2305 45),Z6164,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z194,Z3534,(R Z7190 u80 80),Z194⟩,⟨(R u84 Z1018 84),Z4583,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1643,Z5475,Z1643,Z1643⟩,⟨(R u49 Z2494 49),Z6408,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3741,(R Z7408 u80 80),(R u65 Z434 65)⟩,⟨Z1161,Z4969,Z1161,Z1161⟩,⟨Z1854,Z5618,Z1854,Z1854⟩,⟨(R u124 Z2668 124),Z6664,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z559,(R Z4119 u127 127),Z7537,Z559⟩,⟨Z1352,(R Z5101 u127 127),Z1352,Z1352⟩,⟨(R u109 Z2121 109),(R Z5801 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2942,Z6843,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3339,Z7057,(R u1 Z45 1)⟩,⟨(R u8 Z786 8),(R Z4420 u127 127),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u93 Z1499 93),(R Z5267 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),Z6228,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z282,Z3586,Z7248,Z282⟩,⟨(R u84 Z1034 84),Z4652,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1723,Z5519,Z1723,Z1723⟩,⟨(R u113 Z2519 113),Z6476,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z488,Z3837,(R Z7428 u80 80),Z488⟩,⟨Z1196,Z5000,Z1196,Z1196⟩,⟨Z1930,(R Z5662 u127 127),Z1930,Z1930⟩,⟨(R u56 Z2749 56),Z6726,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u44 Z575 44),Z4162,Z7637,(R u44 Z575 44)⟩,⟨Z1376,Z5133,Z1376,Z1376⟩,⟨Z2182,Z5960,Z2182,Z2182⟩,⟨Z2991,Z6885,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3422,(R Z7079 u80 80),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4475,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1532 93),(R Z5302 u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),(R Z6296 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u8 Z308 8),Z3639,(R Z7305 u80 80),(R u8 Z308 8)⟩,⟨Z1096,(R Z4732 u127 127),Z1096,Z1096⟩,⟨Z1761,Z5545,Z1761,Z1761⟩,⟨(R u113 Z2552 113),Z6522,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z509,Z3879,(R Z7448 u80 80),Z509⟩,⟨Z1229,Z5024,Z1229,Z1229⟩,⟨Z1963,Z5708,Z1963,Z1963⟩,⟨(R Z2786 u120 120),Z6770,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z612 u80 80),Z4200,Z7678,(R Z612 u80 80)⟩,⟨Z1412,Z5160,Z1412,Z1412⟩,⟨Z2229,Z6024,Z2229,Z2229⟩,⟨(R u124 Z3082 124),(R Z6924 u40 40),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨Z139,Z3467,Z7139,Z139⟩,⟨Z936,Z4531,Z936,Z936⟩,⟨(R u29 Z1569 29),Z5444,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6334 u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u8 Z356 8),Z3686,(R Z7362 u40 40),(R u8 Z356 8)⟩,⟨Z1133,Z4931,Z1133,Z1133⟩,⟨Z1818,Z5588,Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z6578,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z539,Z4078,(R Z7477 u80 80),Z539⟩,⟨Z1315,Z5063,Z1315,Z1315⟩,⟨(R (R u39 Z1999 39) u40 40),Z5741,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R u56 Z2844 56),Z6797,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z693,Z4236,Z7754,Z693⟩,⟨(R u84 Z1447 84),Z5215,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u44 Z2247 44),Z6102,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3158,(R Z6944 u80 80),Z3158,Z3158⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38339 ok38339)
