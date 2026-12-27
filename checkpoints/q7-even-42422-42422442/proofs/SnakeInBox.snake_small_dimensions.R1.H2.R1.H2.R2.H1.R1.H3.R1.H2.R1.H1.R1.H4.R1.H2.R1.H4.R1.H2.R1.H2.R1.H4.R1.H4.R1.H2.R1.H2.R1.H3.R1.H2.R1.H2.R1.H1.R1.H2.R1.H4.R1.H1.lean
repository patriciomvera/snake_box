import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s42416 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 1153035864956862502) (lf 57349)) (node (lf 88255274414891845003001860) (lf 12080144436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592303) (lf 8855337967672552390696) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 11141341222) (lf 6510338135) (lf 6510338135))) (node (node (lf 13355901063) (lf 3506485) (lf 1153049060304551992) (lf 13355901063)) (node (lf 3154485291) (lf 15033720928) (lf 3154485291) (lf 3154485291)) (node (lf 12027736542807803314182) (lf 7379562416274619760686) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 130851011411976) (lf 1908841) (lf 1908841))) (node (node (lf 25840603750407) (lf 3457393) (lf 25840603750407) (lf 25840603750407)) (node (lf 16308936883) (lf 9371756716550672252944) (lf 16308936883) (lf 16308936883)) (node (lf 114912724033677) (lf 9372026952319524274228) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788374702) (lf 90169483231246) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14429642899) (lf 954852741804097566) (lf 14429642899) (lf 14429642899)) (node (lf 135801968320663) (lf 7896017198347805163550) (lf 135801968320663) (lf 135801968320663)) (node (lf 990909030104334484) (lf 8855401035659521736776) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139654554599638) (lf 108861718052886) (lf 139654554599638) (lf 139654554599638)))) (node (node (node (lf 1335431) (lf 3490065) (lf 127556503011396) (lf 1335431)) (node (lf 1368103) (lf 963870381587324982) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 9371954888128416448552) (lf 12819226783) (lf 12819226783)) (node (lf 15101305041) (lf 16510050422) (lf 15101305041) (lf 15101305041))) (node (node (lf 9731907717) (lf 3547567) (lf 8560226107782356140102) (lf 9731907717)) (node (lf 11068316684945203691532) (lf 1008923977362178134) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 4899528713) (lf 117659421818926) (lf 4899528713) (lf 4899528713)) (node (lf 128108407095464) (lf 8560226073697495678984) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 44531361898505) (lf 105564055560256) (lf 44531361898505) (lf 44531361898505)) (node (lf 93091568025198314593337364) (lf 7896107262643771342864) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395921) (lf 9371864823832450269238) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192107217) (lf 9002839848374808018958) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237129) (lf 864783491727163427) (lf 1237129) (lf 1237129)) (node (lf 3825639465) (lf 9371810767442782191646) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568553951430) (lf 9371954907919625748556) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007723) (lf 1153035863883120662) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 134154378182736) (lf 4630683653)) (node (lf 819750800901554310) (lf 1008911880586788928) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 17248559289) (lf 7379562415175108132908) (lf 17248559289) (lf 17248559289)) (node (lf 1990819) (lf 140750777180230) (lf 1990819) (lf 1990819))) (node (node (lf 13624500363) (lf 3244369) (lf 9076897090125446414440) (lf 13624500363)) (node (lf 1062952877763625100) (lf 7526983229984559317008) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595147913) (lf 100067638165556) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429734148749316948012) (lf 7231790286609372577804) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 14161191059) (lf 918823943845543952) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 8265105194513416765456) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132506252353737) (lf 7896107289032050409536) (lf 132506252353737) (lf 132506252353737)) (node (lf 111830139851395719213236274) (lf 8560036929110215540756) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1288081172555022350) (lf 918828892922937388) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 516147) (lf 139648580960286) (lf 516147) (lf 516147)) (node (lf 1549291054145634376) (lf 9371954912317672259668) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 141304358953199) (lf 134151425392676) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2617319431) (lf 3326247) (lf 7674728341350577111096) (lf 2617319431)) (node (lf 101716168335525) (lf 13690830915) (lf 101716168335525) (lf 101716168335525)) (node (lf 117111747322053) (lf 139649520484396) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 82472499068936) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743109) (lf 3514795) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384938639) (lf 9371702673355143708688) (lf 131403384938639) (lf 131403384938639)) (node (lf 1053954476615417994) (lf 112162266251316) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307497500845) (lf 7674674273965792755724) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14295408773) (lf 783715955963707422) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407855654) (lf 7822194193255813709854) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309182611) (lf 8855401031261475225664) (lf 16309182611) (lf 16309182611)) (node (lf 16443547861) (lf 8560226080294565445652) (lf 16443547861) (lf 16443547861))) (node (node (lf 1335331) (lf 864786796906020910) (lf 1335331) (lf 1335331)) (node (lf 855787295240175770) (lf 8264925063722461151272) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1663131) (lf 1071933685383413772) (lf 1663131) (lf 1663131)) (node (lf 17248952545) (lf 127554489745446) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 548871) (lf 3383707) (lf 1153049059096592422) (lf 548871)) (node (lf 125905692598437) (lf 1008905283517022260) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309023) (lf 8265060171711282511912) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 891803996086911014) (lf 6376054815) (lf 6376054815))) (node (node (lf 22541129293831) (lf 3359035) (lf 1153056756886061112) (lf 22541129293831)) (node (lf 11745468587) (lf 16107044931) (lf 11745468587) (lf 11745468587)) (node (lf 963880284776317062) (lf 8265006131814288850990) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 57731139051561) (lf 7231952413996934955016) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 96217938927759) (lf 3277175) (lf 96217938927759) (lf 96217938927759)) (node (lf 8929043885775664726162) (lf 7822239221555506102288) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886822541) (lf 7896071254737473241142) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 107761669537806) (lf 1974385) (lf 1974385))) (node (node (lf 12282159239) (lf 963877533244899358) (lf 12282159239) (lf 12282159239)) (node (lf 9076626847213796245654) (lf 7084369466302363254814) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653250196) (lf 116561923440716) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1144050111280234678) (lf 130851950936086) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1597579) (lf 3277077) (lf 135253084520516) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 1080971125167358006) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1581121) (lf 7895990184446622285868) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 882806692436803640) (lf 843877) (lf 843877))) (node (node (lf 11342585993) (lf 3293509) (lf 1153049061244076102) (lf 11342585993)) (node (lf 11068532865973856010252) (lf 1080987068958376032) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7047028805) (lf 7896161322331974303790) (lf 7047028805) (lf 7047028805)) (node (lf 16040960235) (lf 9076734907762302648328) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225023080250851336) (lf 878288798419763216) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702591025331) (lf 112159850332176) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843385361) (lf 131953610063926) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419347177) (lf 8560181040999756775438) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1515657) (lf 13087604776) (lf 1515657) (lf 1515657)) (node (lf 12416639157) (lf 8265042151815214858270) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553853078) (lf 131955623329876) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248919773) (lf 7305658340891777351716) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 130857453863016) (lf 11074084997)) (node (lf 57727112241189) (lf 1144019866924638272) (lf 57727112241189) (lf 57727112241189)) (node (lf 614467) (lf 9371810775139363586092) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 6789032397843495747592) (lf 7315726437) (lf 7315726437))) (node (node (lf 3020005387) (lf 3211609) (lf 3020005387) (lf 3020005387)) (node (lf 61026049810447) (lf 8264852992934283558928) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035209) (lf 7379562419573154644020) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057873069) (lf 90169349013516) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7748434236364146507923) (lf 13087408144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 6715371534432717832222) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1080987069898653896) (lf 7822338327135587500096) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16577880275) (lf 127553281785876) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671546511) (lf 13087637548) (lf 10671546511) (lf 10671546511)) (node (lf 1007659) (lf 9371900839435329765406) (lf 1007659) (lf 1007659)) (node (lf 1007711) (lf 9372026971011221946454) (lf 1007711) (lf 1007711)) (node (lf 140204310388959) (lf 8560118002699601379364) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 4764852231) (lf 3391789) (lf 9002902921859335503928) (lf 4764852231)) (node (lf 128105521160359) (lf 1008918477656555596) (lf 128105521160359) (lf 128105521160359)) (node (lf 117111478853765) (lf 8855401020266358947884) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 8707601867903835865096) (lf 16443547845) (lf 16443547845))) (node (node (lf 774698310208405636) (lf 3309923) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071952929991475342) (lf 94567664025616) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535388872717) (lf 116560312827956) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574827) (lf 7674728317161321299980) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1237015) (lf 819744752982736926) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 9371720695450234617886) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7852433477) (lf 112163608428616) (lf 7852433477) (lf 7852433477)) (node (lf 2023543) (lf 1153049057888632852) (lf 2023543) (lf 2023543))) (node (node (lf 417827) (lf 963865983540641827) (lf 417827) (lf 417827)) (node (lf 532541) (lf 8264952085320225423400) (lf 532541) (lf 532541)) (node (lf 6510321741) (lf 828747553117241358) (lf 6510321741) (lf 6510321741)) (node (lf 1157564758318907584) (lf 7305739406784581795878) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260681) (lf 127555697705016) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 864791194952532022) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341855) (lf 131952670539816) (lf 8523341855) (lf 8523341855)) (node (lf 15101321375) (lf 12349038648) (lf 15101321375) (lf 15101321375))) (node (node (lf 9740205138888510980100) (lf 3522875) (lf 8560226106682844512324) (lf 9740205138888510980100)) (node (lf 15772016811) (lf 17047249022) (lf 15772016811) (lf 15772016811)) (node (lf 1646665) (lf 7896107279136445759534) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 7674728314962298044424) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 711647915559436422) (lf 3219847) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 29140480991253) (lf 7527136352371890192400) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898132620) (lf 109963377180726) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722695761) (lf 129751902421006) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782145171) (lf 1144003926154002462) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558581) (lf 7896026205547059920926) (lf 35737953558581) (lf 35737953558581)) (node (lf 7986667543) (lf 139651667968076) (lf 7986667543) (lf 7986667543)) (node (lf 974905) (lf 9002839852772854530070) (lf 974905) (lf 974905)))) (node (node (node (lf 872488965) (lf 3277079) (lf 129755660517446) (lf 872488965)) (node (lf 100617059377319) (lf 900827140743299136) (lf 100617059377319) (lf 100617059377319)) (node (lf 175926223028284) (lf 7527082324569524437036) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 1107986671658254392) (lf 1925349) (lf 1925349))) (node (node (lf 7379454313395251101828) (lf 3260743) (lf 9003056057440805912656) (lf 7379454313395251101828)) (node (lf 103915460010125) (lf 1144046255204073539) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416009) (lf 8265105211006091182126) (lf 5436416009) (lf 5436416009)) (node (lf 16040943787) (lf 8781713103371979554824) (lf 16040943787) (lf 16040943787))) (node (node (lf 14026940559) (lf 878296495001272336) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447589) (lf 9371864802941729341456) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396716465226405969936) (lf 9371900852629469298742) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9445818464107210014928) (lf 1153035863346249742) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1269899) (lf 783720904101576748) (lf 1269899) (lf 1269899)) (node (lf 106115288703145) (lf 7822338308443889827870) (lf 106115288703145) (lf 106115288703145)) (node (lf 712789) (lf 139652339056726) (lf 712789) (lf 712789)) (node (lf 140753864720572) (lf 1153012775078117412) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 13221601413) (lf 3260709) (lf 134156257230956) (lf 13221601413)) (node (lf 31338833158153) (lf 13422362691) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663171) (lf 7822338316140471222316) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 78074452492296) (lf 7315693637) (lf 7315693637))) (node (node (lf 5167521805) (lf 3391835) (lf 5167521805) (lf 5167521805)) (node (lf 11142328842320922066958) (lf 6420223621556246741008) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1044945627757707400) (lf 7896071253637961613364) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175177957) (lf 108861046964236) (lf 16175177957) (lf 16175177957))) (node (node (lf 3556941829) (lf 1080953530431176720) (lf 3556941829) (lf 3556941829)) (node (lf 31339772796951) (lf 7822176178857304195102) (lf 31339772796951) (lf 31339772796951)) (node (lf 1080987069898621072) (lf 123158187999296) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2007157) (lf 135249863294996) (lf 2007157) (lf 2007157))) (node (node (lf 1302673) (lf 1008900885470511148) (lf 1302673) (lf 1302673)) (node (lf 1548459) (lf 8855446048566051340318) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 828747552714588168) (lf 1810643) (lf 1810643)) (node (lf 1153061708313116862) (lf 8560181053094384680996) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 8781587028970692018232) (lf 9597689991)) (node (lf 128104447385737) (lf 1144026466477916236) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377182341) (lf 98967723868206) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274567) (lf 8707610875103090622472) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828891447050372) (lf 3359083) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466419) (lf 95667175669776) (lf 1466419) (lf 1466419)) (node (lf 100344237589254090412032012) (lf 139650057355316) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438324271) (lf 9002947933666353479692) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 47832447049751) (lf 900806791725080606) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 7822203200455068467230) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726246480931749908) (lf 9371864833728054919240) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986798647) (lf 7305649325995941199894) (lf 7986798647) (lf 7986798647))) (node (node (lf 1466531) (lf 1080971124630487086) (lf 1466531) (lf 1466531)) (node (lf 12953559221) (lf 9371765736944066543656) (lf 12953559221) (lf 12953559221)) (node (lf 761933) (lf 9933119508) (lf 761933) (lf 761933)) (node (lf 3219847) (lf 9002839861568947552294) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 135252279214136) (lf 1335429)) (node (lf 8412526040113757855906) (lf 13087719478) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114341567) (lf 9371900844932887904296) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 15570526312) (lf 1843297) (lf 1843297))) (node (node (lf 9740205152083120300036) (lf 3440961) (lf 8707908145663846449220) (lf 9740205152083120300036)) (node (lf 24741897609229) (lf 1008922875703066708) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416071) (lf 7822338317239982850094) (lf 5436416071) (lf 5436416071)) (node (lf 132506789159081) (lf 1153029265873731592) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 783713206178758790) (lf 3408255) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864341) (lf 9371810759746200797200) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395977) (lf 112162400469046) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792662138960) (lf 17181032462) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7896026205551422750854) (lf 783718705078321192) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543159) (lf 7379562407478526738462) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164759) (lf 8265105227498765598796) (lf 135804116164759) (lf 135804116164759)) (node (lf 860217) (lf 9002902903167637831702) (lf 860217) (lf 860217)))) (node (node (node (lf 1409392645) (lf 3473693) (lf 17181491270) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 12885450816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 141300197744825) (lf 9371756731943835041836) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990891) (lf 140750642962500) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3457357) (lf 9076897076931306881104) (lf 11476770955)) (node (lf 1062952877763674276) (lf 6420178585559972954128) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595147973) (lf 9371954891426951331886) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722712141) (lf 78074720927756) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 936828446616682632) (lf 864780748316999696) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103915996881045) (lf 131951059927056) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912724066449) (lf 9371954895824997842998) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153054011731804368) (lf 90169885884436) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 156136825651212) (lf 819749701120606252) (lf 156136825651212) (lf 156136825651212)) (node (lf 864792845495992488) (lf 116558836432926) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510256201) (lf 8265105231896812109908) (lf 6510256201) (lf 6510256201)) (node (lf 14093884496544902529086) (lf 114360215797796) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 7231862348606289805445) (lf 3211559) (lf 135255903092846) (lf 7231862348606289805445)) (node (lf 10920724715757726105608) (lf 1008916278633300040) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 97926090784102505085681668) (lf 116559775957036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 9076437670186895654920) (lf 6778560549) (lf 6778560549))) (node (node (lf 5167751181) (lf 3375457) (lf 5167751181) (lf 5167751181)) (node (lf 131403384971431) (lf 92368640737296) (lf 131403384971431) (lf 131403384971431)) (node (lf 7181279307) (lf 109963242962996) (lf 7181279307) (lf 7181279307)) (node (lf 16175177901) (lf 130851279847436) (lf 16175177901) (lf 16175177901))) (node (node (lf 12147925139) (lf 756694358199435294) (lf 12147925139) (lf 12147925139)) (node (lf 30239992635415) (lf 9371702681051725103134) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309199059) (lf 8265096213702441074752) (lf 16309199059) (lf 16309199059)) (node (lf 7852433461) (lf 1153022669609173012) (lf 7852433461) (lf 7852433461))) (node (node (lf 1843345) (lf 1144008871808360492) (lf 1843345) (lf 1843345)) (node (lf 1564827) (lf 7379472340983537303592) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 738675560435449868) (lf 1827019) (lf 1827019)) (node (lf 17249067201) (lf 101166210285606) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 10134610055) (lf 3277107) (lf 8707908139066776682552) (lf 10134610055)) (node (lf 1044928033423917192) (lf 14362001443) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8412670170696942895236) (lf 100067235512366) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 108860778528776) (lf 7449927719) (lf 7449927719))) (node (node (lf 17043571204103) (lf 3285391) (lf 17043571204103) (lf 17043571204103)) (node (lf 7717969971) (lf 7379508356586416799760) (lf 7717969971) (lf 7717969971)) (node (lf 130305886871749) (lf 8855401024664405458996) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090799) (lf 1153049057351761932) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256777044238822162438) (lf 918841536971112478) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135801968418983) (lf 7084360459103108497438) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330671253) (lf 131954818023496) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310421719) (lf 7305658333195195957270) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 55528894308389) (lf 819754092724666420) (lf 55528894308389) (lf 55528894308389)) (node (lf 1548469) (lf 109962437656616) (lf 1548469) (lf 1548469)) (node (lf 14832804045) (lf 828747553654112278) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 8560181054193896308774) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 8707908129171172032550) (lf 548869)) (node (lf 88255274414894044026257412) (lf 954862087988478004) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592287) (lf 9371846801737359360040) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 11141079078) (lf 8523620447) (lf 8523620447))) (node (node (lf 13356032135) (lf 3359031) (lf 8781713129760258621496) (lf 13356032135)) (node (lf 3020251147) (lf 15033172035) (lf 3020251147) (lf 3020251147)) (node (lf 98531217821732469624815622) (lf 105564793733166) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161895) (lf 134149546344456) (lf 7584161895) (lf 7584161895))) (node (node (lf 9961448974183116652550) (lf 3482023) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282388627) (lf 7084369458605781860368) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323533) (lf 7379562420672666271798) (lf 130306155323533) (lf 130306155323533)) (node (lf 131957436268718) (lf 91268994875406) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 10671546503) (lf 954870333990141982) (lf 10671546503) (lf 10671546503)) (node (lf 7010591510958326464662) (lf 8264952079822667284510) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364884) (lf 8855446071655795523656) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139654554599606) (lf 114359276273686) (lf 139654554599606) (lf 139654554599606)))) (node (node (node (lf 1597575) (lf 3522833) (lf 129755526299716) (lf 1597575)) (node (lf 30239724216359) (lf 963877534855512118) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325167) (lf 9372026945722454507560) (lf 17114325167) (lf 17114325167)) (node (lf 17248821469) (lf 16509788278) (lf 17248821469) (lf 17248821469))) (node (node (lf 92918464454789) (lf 3178821) (lf 9002947965552190685254) (lf 92918464454789)) (node (lf 11068532865973856059428) (lf 1144031966183538774) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259986953) (lf 123156980039726) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957033337000) (lf 8707800026287440527368) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 44531361882121) (lf 123156241842243) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025196665124454420) (lf 8265042144118633463824) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62127843418129) (lf 116560447045686) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419363561) (lf 9076626824669780443150) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1515671) (lf 864783498371137576) (lf 1515671) (lf 1515671)) (node (lf 4362543145) (lf 7527172388865490616350) (lf 4362543145) (lf 4362543145)) (node (lf 999917328870719638) (lf 9372026965513663807564) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17248985325) (lf 8707908120375079010326) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 135253889826896) (lf 4630814725)) (node (lf 1384489) (lf 1008913531800387648) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 105564659515436) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1597603) (lf 1044949473161969744) (lf 1597603) (lf 1597603))) (node (node (lf 7453250302387237781643) (lf 3342673) (lf 1153056760107286632) (lf 7453250302387237781643)) (node (lf 1433647) (lf 86871082516496) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 7822239241346715402292) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429734148748914294828) (lf 7674512144379207122956) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 12013723795) (lf 918841536031588368) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 9371954874934276915216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085524113) (lf 8855337980866691924032) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577896691) (lf 101165002326036) (lf 16577896691) (lf 16577896691))) (node (node (lf 1288081174635470870) (lf 918841537910636588) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 516139) (lf 7896161313535881281566) (lf 516139) (lf 516139)) (node (lf 778333) (lf 9372026969911710318676) (lf 778333) (lf 778333)) (node (lf 141304358953183) (lf 135250937036836) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 4764803079) (lf 3457321) (lf 1153029269094957112) (lf 4764803079)) (node (lf 92919941079177) (lf 13691805772) (lf 92919941079177) (lf 92919941079177)) (node (lf 125907840344261) (lf 7896161321232462676012) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 7305586267904576503816) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787525) (lf 3539297) (lf 112709673787525) (lf 112709673787525)) (node (lf 131404458745999) (lf 6641602564839673528336) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679437) (lf 7896125296833490157620) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 9076626823570268815372) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295670933) (lf 878297595452440606) (lf 14295670933) (lf 14295670933)) (node (lf 93696104730989123407855638) (lf 7895981169550786134046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929188018558074372242) (lf 9371909865326282195008) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443547829) (lf 9076734914359372414996) (lf 16443547829) (lf 16443547829))) (node (node (lf 303139) (lf 918829992434565166) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 9371729708147047514152) (lf 1548349) (lf 1548349)) (node (lf 999920077649821850) (lf 140747891376140) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 17248952513) (lf 134151559610406) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 155659) (lf 3178761) (lf 107764488110136) (lf 155659)) (node (lf 99517145063557) (lf 1008913530995081268) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341879) (lf 116559507521576) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 936839992360697894) (lf 8523603999) (lf 8523603999))) (node (node (lf 40133315338247) (lf 3391803) (lf 7674737355146901635140) (lf 40133315338247)) (node (lf 11611234443) (lf 16107724912) (lf 11611234443) (lf 11611234443)) (node (lf 109964519030918) (lf 9371810776238875213870) (lf 109964519030918) (lf 109964519030918)) (node (lf 7584161865) (lf 7674674271766769500168) (lf 7584161865) (lf 7584161865))) (node (node (lf 96217938911371) (lf 3424633) (lf 96217938911371) (lf 96217938911371)) (node (lf 1482805) (lf 7896026197850478526480) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132676) (lf 8265006136212335362102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856946281) (lf 108861181181966) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429642887) (lf 1008895937332641822) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651826838) (lf 7379517371482252951582) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 117661435084876) (lf 1761367) (lf 1761367)) (node (lf 7986913385) (lf 135249997512726) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1597587) (lf 3162391) (lf 17181474884) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1144014371850010678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702584) (lf 8264925065921484406828) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876645) (lf 891813891691561016) (lf 876645) (lf 876645))) (node (node (lf 13490069641) (lf 3342661) (lf 1153051260267364422) (lf 13490069641)) (node (lf 95119232770189) (lf 1144037459110920227) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899512329) (lf 8265096203806836424750) (lf 4899512329) (lf 4899512329)) (node (lf 15906726091) (lf 1153035862943596552) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023080250834952) (lf 756694357259911184) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 99517816152213) (lf 7822338300747308433424) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192721) (lf 139650191573046) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856721) (lf 9076689875064563744782) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101165137297544) (lf 1008898686447255592) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115288719529) (lf 8855337962174994251806) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798001593970114710) (lf 139652204838996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248919741) (lf 8560036937906308562980) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 13221568645) (lf 3178789) (lf 135255500439656) (lf 13221568645)) (node (lf 31338833174537) (lf 918844288233209928) (lf 31338833174537) (lf 31338833174537)) (node (lf 680003) (lf 109962706092076) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 7674476113383164837896) (lf 7852597349) (lf 7852597349))) (node (node (lf 5167489035) (lf 3277145) (lf 5167489035) (lf 5167489035)) (node (lf 61026049777679) (lf 8855148803294062952464) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249747652) (lf 7527136372163099492404) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726093) (lf 91268860657676) (lf 15906726093) (lf 15906726093))) (node (node (lf 1220629) (lf 954852740864573456) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 7084306415907579953182) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008921229187940496) (lf 8265060184905422045248) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880243) (lf 129752305074196) (lf 16577880243) (lf 16577880243))) (node (node (lf 12819095695) (lf 954857689941966892) (lf 12819095695) (lf 12819095695)) (node (lf 11585104751533025017898) (lf 8265105202209998159902) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1007699) (lf 9372026976508780085344) (lf 1007699) (lf 1007699)) (node (lf 1153061708850118878) (lf 9002839860469435924516) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 2617434119) (lf 3457325) (lf 1153030368606601272) (lf 2617434119)) (node (lf 128104447402121) (lf 1008918473160097859) (lf 128104447402121) (lf 128104447402121)) (node (lf 125907571875973) (lf 9371909854331165917228) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547813) (lf 1153011673687425032) (lf 16443547813) (lf 16443547813))) (node (node (lf 918813498284261508) (lf 3342691) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071961176664260750) (lf 7822194185559232315408) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162573) (lf 117659824472116) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856929839) (lf 8560172032700990390284) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 30238650327059) (lf 864780749256523806) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107957927) (lf 7084333437505344225310) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704818709) (lf 7822338331533634011208) (lf 5704818709) (lf 5704818709)) (node (lf 7986896951) (lf 6125057705276382412822) (lf 7986896951) (lf 7986896951))) (node (node (lf 1351843) (lf 1008901980485435427) (lf 1351843) (lf 1351843)) (node (lf 4094074925) (lf 100066832859176) (lf 4094074925) (lf 4094074925)) (node (lf 794717) (lf 140747891392526) (lf 794717) (lf 794717)) (node (lf 3162371) (lf 7674674288259443916838) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 129754720993336) (lf 1106053)) (node (lf 125905692565637) (lf 900827140072210486) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575607) (lf 139649252048936) (lf 12953575607) (lf 12953575607)) (node (lf 17114587351) (lf 13154607172) (lf 17114587351) (lf 17114587351))) (node (node (lf 79791760605864921497911300) (lf 3350935) (lf 8707800059272789360708) (lf 79791760605864921497911300)) (node (lf 15771984011) (lf 963886879429279828) (lf 15771984011) (lf 15771984011)) (node (lf 4899528773) (lf 8265042160611307880494) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388489) (lf 8560172030501967134728) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 783705509597364358) (lf 3416479) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64324987412517) (lf 105562780467216) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854107422429315212) (lf 8265042165009354391606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510992464) (lf 130851414065166) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118208171532423) (lf 1144021518340046878) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772813353) (lf 8264961087021922041886) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426780905495) (lf 7896161338824648720460) (lf 65426780905495) (lf 65426780905495)) (node (lf 958569) (lf 1153022669743390742) (lf 958569) (lf 958569)))) (node (node (node (lf 1409359877) (lf 3375389) (lf 130855172161606) (lf 1409359877)) (node (lf 96218610196615) (lf 918841539252813888) (lf 96218610196615) (lf 96218610196615)) (node (lf 175926223028280) (lf 98967589650476) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990885) (lf 891820488761327684) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3293511) (lf 9076843033735778336848) (lf 1138699)) (node (lf 130304812884133) (lf 1144046259834699888) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874249) (lf 8855401021365870575662) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772246187) (lf 9003074032256896827400) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731940489) (lf 878297594512916496) (lf 9731940489) (lf 9731940489)) (node (lf 101716973625493) (lf 116557896908816) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553901350691461164236816) (lf 8265105215404137693238) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1153054011731837160) (lf 82473304375316) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 156134677839884) (lf 878297596391964716) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953526453) (lf 7896125284738862252062) (lf 12953526453) (lf 12953526453)) (node (lf 6510272585) (lf 131956428636256) (lf 6510272585) (lf 6510272585)) (node (lf 140753327849660) (lf 101166076067876) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 135255768875116) (lf 11074183301)) (node (lf 57728185999397) (lf 13423370312) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728707) (lf 7896125292435443646508) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 6789041405042750504968) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217707533) (lf 3490139) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142328850567594852366) (lf 6641584550441164013584) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1044949476249747592) (lf 8265006135112823734324) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507057823949) (lf 114358605185036) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5704425477) (lf 1080971122617221136) (lf 5704425477) (lf 5704425477)) (node (lf 31339772698647) (lf 7895963155152276619294) (lf 31339772698647) (lf 31339772698647)) (node (lf 8855446076609772716176) (lf 131954281152576) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7852679253) (lf 17181081620) (lf 7852679253) (lf 7852679253))) (node (node (lf 1581215) (lf 1008913530458210348) (lf 1581215) (lf 1581215)) (node (lf 1548443) (lf 9371954882630858309662) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 936833943771676680) (lf 1810635) (lf 1810635)) (node (lf 1148553160883421374) (lf 8707908128071660404772) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 10134560903) (lf 3408175) (lf 9002947957855609290808) (lf 10134560903)) (node (lf 128105521160329) (lf 1144026463994478659) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670172896167502018) (lf 7822230230848925761582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 1153012773199069192) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891648401540) (lf 3178861) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3691421747) (lf 7822203192758487072784) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947084) (lf 7896161325630509187124) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438291503) (lf 9076734909961325903884) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10256632915856606773254) (lf 900827138461597726) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802102669479) (lf 7895990176750040891422) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319301) (lf 116561655005256) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986667575) (lf 8560027923010472411158) (lf 7986667575) (lf 7986667575))) (node (node (lf 1351717) (lf 1144009973803499566) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 105564391079976) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 828747553519894548) (lf 15101305045) (lf 15101305045)) (node (lf 3227907) (lf 9076626837863919976486) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3375377) (lf 17181376568) (lf 1597573)) (node (lf 8412490009117514285188) (lf 954863187500105782) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292335) (lf 8265105207707556298792) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 15838961772) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9731907719) (lf 3473729) (lf 9003056050843736145988) (lf 9731907719)) (node (lf 59926403964965) (lf 1008922877850550356) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874311) (lf 7896125293534955274286) (lf 57729796874311) (lf 57729796874311)) (node (lf 131957033566408) (lf 7674737322161552801800) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1187857) (lf 3441023) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 7527172381168909221904) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418185) (lf 7822338321638029361206) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792527921232) (lf 7231952417295469838350) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1237141) (lf 878297596123529256) (lf 1237141) (lf 1237141)) (node (lf 3825655849) (lf 105563719991326) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068487) (lf 8855401037858544992332) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693418338862825528) (lf 1153030366324899862) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 2483134469) (lf 3490077) (lf 127557308317776) (lf 2483134469)) (node (lf 819750800968704162) (lf 13087801408) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 17248559295) (lf 7896026213243641315372) (lf 17248559295) (lf 17248559295)) (node (lf 1925315) (lf 140750642700356) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3539277) (lf 1153055658985029712) (lf 13624254603)) (node (lf 1062944631225090188) (lf 6641539514444890226704) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 110514274869385) (lf 7084369478396991160372) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722466349) (lf 6789041407241773760524) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1543675923) (lf 878307490117713936) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460773) (lf 139647641436176) (lf 134702859460773) (lf 134702859460773)) (node (lf 132506252353741) (lf 7527172407557188288576) (lf 132506252353741) (lf 132506252353741)) (node (lf 1153054011597586640) (lf 8560027921910960783380) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1279072875734794252) (lf 878301994438541356) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 516157) (lf 117658348077086) (lf 516157) (lf 516157)) (node (lf 794709) (lf 8855401042256591503444) (lf 794709) (lf 794709)) (node (lf 14093884496544902398014) (lf 127554355527716) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1105927) (lf 3227943) (lf 17181818990) (lf 1105927)) (node (lf 10920940896786378440740) (lf 1080973874818842696) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 97926681079912863791333380) (lf 117659287601196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 81372987424776) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743115) (lf 3408225) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384971407) (lf 7822176171160722800656) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772262603) (lf 8265042163909842763828) (lf 15772262603) (lf 15772262603)) (node (lf 132507057627309) (lf 134149814779916) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14295408787) (lf 878294296917508126) (lf 14295408787) (lf 14295408787)) (node (lf 65424633258007) (lf 6641602572536254922782) (lf 65424633258007) (lf 65424633258007)) (node (lf 14295916691) (lf 8855392024062220468288) (lf 14295916691) (lf 14295916691)) (node (lf 16443662549) (lf 1153029266679037972) (lf 16443662549) (lf 16443662549))) (node (node (lf 1843393) (lf 1144021519279570988) (lf 1843393) (lf 1843393)) (node (lf 1466539) (lf 8264916056523206393896) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 10403020812) (lf 1826971) (lf 1826971)) (node (lf 141304358904033) (lf 107763280150566) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 11208351879) (lf 3375413) (lf 8781695115361749106744) (lf 11208351879)) (node (lf 1044936279962468488) (lf 14362001475) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8412670172895966150788) (lf 7822239238048180518958) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798663) (lf 114358336749576) (lf 7986798663) (lf 7986798663))) (node (node (lf 25839664226311) (lf 3342703) (lf 25839664226311) (lf 25839664226311)) (node (lf 92487031301390908245950482) (lf 7527082309176361648144) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 112713566560397) (lf 9371909858729212428340) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735727) (lf 81373390077966) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10256777044239291965446) (lf 10940039198) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135801968418967) (lf 7379508364282998194206) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007206549) (lf 139651399532616) (lf 134705007206549) (lf 134705007206549)) (node (lf 140204310421687) (lf 8560036930209727168534) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 29140078338053) (lf 878301994975412276) (lf 29140078338053) (lf 29140078338053)) (node (lf 1548461) (lf 7822320299542938452008) (lf 1548461) (lf 1548461)) (node (lf 1810645) (lf 1107970730551590934) (lf 1810645) (lf 1810645)) (node (lf 3326211) (lf 9002902911963730853926) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 8781695105466144456742) (lf 155655)) (node (lf 99517413531813) (lf 963869282075697204) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523358271) (lf 112161460944936) (lf 8523358271) (lf 8523358271)) (node (lf 6510338079) (lf 828753601303609382) (lf 6510338079) (lf 6510338079))) (node (node (lf 7305658333200028598407) (lf 3408183) (lf 9003074058645175894072) (lf 7305658333200028598407)) (node (lf 7181033515) (lf 15033983072) (lf 7181033515) (lf 7181033515)) (node (lf 118210990497927) (lf 7822284274044454305838) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584161893) (lf 135249057988616) (lf 7584161893) (lf 7584161893))) (node (node (lf 96216999387275) (lf 3391859) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308953267) (lf 7527091316375616405520) (lf 16308953267) (lf 16308953267)) (node (lf 130306960629957) (lf 105565330604086) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654084812974) (lf 9076545759876487626766) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 12282224791) (lf 963859941058854942) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 8855247890182446678046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 9371954905720602493000) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 135805928128694) (lf 127553416003606) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 1204363) (lf 3178773) (lf 130855037943876) (lf 1204363)) (node (lf 30239724199943) (lf 1008906378532012067) (lf 30239724199943) (lf 30239724199943)) (node (lf 17114325151) (lf 95669054717996) (lf 17114325151) (lf 17114325151)) (node (lf 17248821457) (lf 2097307) (lf 17248821457) (lf 17248821457))) (node (node (lf 11342520453) (lf 3195205) (lf 1153035867104346182) (lf 11342520453)) (node (lf 11068532857727317475340) (lf 1080987063388209187) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436416069) (lf 131953073193006) (lf 5436416069) (lf 5436416069)) (node (lf 7449976939) (lf 8781587002582412951560) (lf 7449976939) (lf 7449976939))) (node (node (lf 1224988445433233416) (lf 734173610343907344) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93091568025198314593222676) (lf 8855337954478412857360) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192777) (lf 117659958689846) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074449) (lf 9076680867865308987406) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220745) (lf 918826693899681832) (lf 1220745) (lf 1220745)) (node (lf 106115288719541) (lf 109961766567966) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951382) (lf 117661971955796) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248985309) (lf 9003056025554968707094) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 9463472261) (lf 3473695) (lf 17181573200) (lf 9463472261)) (node (lf 31338833174565) (lf 1080969474624847936) (lf 31338833174565) (lf 31338833174565)) (node (lf 565315) (lf 7822284272944942678060) (lf 565315) (lf 565315)) (node (lf 1089999767986520226) (lf 140753058881640) (lf 1089999767986520226) (lf 1089999767986520226))) (node (node (lf 1155085) (lf 3490133) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 7822131135164449013776) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455598217) (lf 7896026217641687826484) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177963) (lf 82472767504396) (lf 16175177963) (lf 16175177963))) (node (node (lf 14161207443) (lf 10939924496) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 6420223629252828135454) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132505178546321) (lf 9371846814931498893376) (lf 132505178546321) (lf 132505178546321)) (node (lf 16443662547) (lf 108861583835156) (lf 16443662547) (lf 16443662547))) (node (node (lf 1288081174635470862) (lf 11544059948) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1007679) (lf 8265096195010743402526) (lf 1007679) (lf 1007679)) (node (lf 1007709) (lf 8855446079352376918102) (lf 1007709) (lf 1007709)) (node (lf 141304358953151) (lf 17181212708) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1543626759) (lf 3309867) (lf 7674737348549831868472) (lf 1543626759)) (node (lf 128104447402149) (lf 954875284275494988) (lf 128104447402149) (lf 128104447402149)) (node (lf 112713432342661) (lf 8265096202707324796972) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 8707538817509052563464) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552868493) (lf 3162467) (lf 112711552868493) (lf 112711552868493)) (node (lf 855780147877691534) (lf 7379472327789397770256) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928551710789) (lf 8265060178308352278580) (lf 59928551710789) (lf 59928551710789)) (node (lf 8855504637150434525356) (lf 1153022669072302092) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136283269) (lf 810737553727979550) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104703966975552176150) (lf 8264916051025648255006) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1744981) (lf 8855446067257749012544) (lf 1744981) (lf 1744981)) (node (lf 16443416757) (lf 1153035863748902932) (lf 16443416757) (lf 16443416757))) (node (node (lf 319523) (lf 11678277678) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 98967321215016) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 747682759824424974) (lf 1810525) (lf 1810525)) (node (lf 17248821441) (lf 135251071254566) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 548875) (lf 3211529) (lf 108863999754296) (lf 548875)) (node (lf 125906229469349) (lf 1144013272338382900) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228243487) (lf 117659019165736) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 1044926383417786406) (lf 15101321431) (lf 15101321431))) (node (node (lf 40134926016521) (lf 3473723) (lf 9002902928456405270596) (lf 40134926016521)) (node (lf 15772000427) (lf 17046986878) (lf 15772000427) (lf 15772000427)) (node (lf 963880284776317062) (lf 7527172397661583638574) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584161833) (lf 9076626821371245559816) (lf 7584161833) (lf 7584161833))) (node (node (lf 96217938911367) (lf 3449251) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638579237) (lf 8264961079325340647440) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117504253868195217548) (lf 9371810780636921724982) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946257) (lf 114358739402766) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14429905047) (lf 1008913529518686238) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 7527091324072197799966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986667591) (lf 123158993305676) (lf 7986667591) (lf 7986667591)) (node (lf 974965) (lf 17181098006) (lf 974965) (lf 974965)))) (node (node (node (lf 7158066364012550996100) (lf 3211543) (lf 114362497499206) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 1144021519950659638) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047702584) (lf 7084360466799689891884) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843843) (lf 936849887965347896) (lf 843843) (lf 843843))) (node (node (lf 110512261177481) (lf 3162439) (lf 1153056757825585222) (lf 110512261177481)) (node (lf 130303739125925) (lf 1144037461594194016) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 8855392014166615818286) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 8707908112678497615880) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956877) (lf 878294295977984016) (lf 9731956877) (lf 9731956877)) (node (lf 134702322573477) (lf 8265060158517142978576) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396716473473078755400) (lf 8265096208204882935862) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419347153) (lf 8560226076996030562318) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1302683) (lf 1008913530189774888) (lf 1302683) (lf 1302683)) (node (lf 12953526455) (lf 9371846796239801221150) (lf 12953526455) (lf 12953526455)) (node (lf 6510272597) (lf 123159664394326) (lf 6510272597) (lf 6510272597)) (node (lf 140753864851676) (lf 8707610890496253411364) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 17181769832) (lf 10000375941)) (node (lf 57728185999399) (lf 13422362659) (lf 57728185999399) (lf 57728185999399)) (node (lf 1614019) (lf 8265042159511796252716) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 8707493781512778776584) (lf 7047258181) (lf 7047258181))) (node (node (lf 1140957189) (lf 3342681) (lf 1140957189) (lf 1140957189)) (node (lf 11142112669538808283150) (lf 9371657637358869921808) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 936859236700815496) (lf 105565196386356) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726061) (lf 101164465455116) (lf 15906726061) (lf 15906726061))) (node (node (lf 3556941843) (lf 963859940119330832) (lf 3556941843) (lf 3556941843)) (node (lf 1499191) (lf 7379454321087469649950) (lf 1499191) (lf 1499191)) (node (lf 1080978823225868432) (lf 116561118134336) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16309182643) (lf 130851816718356) (lf 16309182643) (lf 16309182643))) (node (node (lf 14966579343) (lf 963864889196724268) (lf 14966579343) (lf 14966579343)) (node (lf 1564861) (lf 8855401012569777553438) (lf 1564861) (lf 1564861)) (node (lf 12765696389844770111562) (lf 747682759421771784) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1153061708850118846) (lf 9076626836764408348708) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 4764917767) (lf 3506477) (lf 8560226100085774745656) (lf 4764917767)) (node (lf 101716168319113) (lf 1008918479804039244) (lf 101716168319113) (lf 101716168319113)) (node (lf 125908377247941) (lf 8855446056262632734764) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 91268592222216) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046280383705464964) (lf 3178857) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176664227982) (lf 9371720687753653223440) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928551661581) (lf 123157382692916) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856897071) (lf 8560181039900245147660) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 47830836371475) (lf 878307491057238046) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669491) (lf 7379481342685233922078) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852433429) (lf 7896125307828606435400) (lf 7852433429) (lf 7852433429)) (node (lf 8523800663) (lf 90170020102166) (lf 8523800663) (lf 8523800663))) (node (node (lf 1368227) (lf 1008913530592428078) (lf 1368227) (lf 1368227)) (node (lf 499765) (lf 7822239234749645635624) (lf 499765) (lf 499765)) (node (lf 6241820749) (lf 747682760227078164) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 8560118003799113007142) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 130854232637496) (lf 1138821)) (node (lf 125906229436549) (lf 12215148598) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575599) (lf 7896161319033439420456) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 13288824902) (lf 14967038111) (lf 14967038111))) (node (node (lf 9740205152082650513412) (lf 3375425) (lf 9002947964452679057476) (lf 9740205152082650513412)) (node (lf 8633859947400709554314) (lf 963886881576763476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259987013) (lf 9371846805035894243374) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388457) (lf 8707745983091911983112) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 783713206245908618) (lf 3359103) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339638464533) (lf 7822284257551779889168) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898083468) (lf 8855337975369133785142) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792662171752) (lf 134149948997646) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 118209782210711) (lf 774711505823563816) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655861) (lf 8855256897381701435422) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 8265096220299510841420) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852597305) (lf 1153029266813255702) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 2483101701) (lf 3391773) (lf 134153707094086) (lf 2483101701)) (node (lf 100616656707719) (lf 12885426211) (lf 100616656707719) (lf 100616656707719)) (node (lf 175926223011896) (lf 7896017206044386557996) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876163) (lf 936856485035114564) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3342663) (lf 1153049061915164752) (lf 1006739467)) (node (lf 130303739076749) (lf 6198817656675055681552) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028745) (lf 9371909855430677545006) (lf 7047028745) (lf 7047028745)) (node (lf 1071986469458493610) (lf 1153051256106614792) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14026940557) (lf 810737552788455440) (lf 14026940557) (lf 14026940557)) (node (lf 134702591025317) (lf 117657408552976) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 8855401025763917086774) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919587536) (lf 7305586274501646270484) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 156136825323532) (lf 810742501865848876) (lf 156136825323532) (lf 156136825323532)) (node (lf 12416622761) (lf 8265060166213724373022) (lf 12416622761) (lf 12416622761)) (node (lf 794711) (lf 139653010145376) (lf 794711) (lf 794711)) (node (lf 134156258083004) (lf 107763145932836) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 17181802604) (lf 13221666949)) (node (lf 57727112224777) (lf 954873085252239432) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 8265060173910305767468) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 7674485120582419595272) (lf 7852564549) (lf 7852564549))) (node (node (lf 3020005381) (lf 3539291) (lf 3020005381) (lf 3020005381)) (node (lf 11142328850567594819598) (lf 7084306408210998558736) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1044949476249731208) (lf 9371810779537410097204) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507057823917) (lf 127552744914956) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5704687637) (lf 1144003925214478352) (lf 5704687637) (lf 5704687637)) (node (lf 65424767508519) (lf 8264898036627138740254) (lf 65424767508519) (lf 65424767508519)) (node (lf 7718215763) (lf 139650862661696) (lf 7718215763) (lf 7718215763)) (node (lf 7852679221) (lf 8560117993903508357140) (lf 7852679221) (lf 7852679221))) (node (node (lf 1843359) (lf 1080971124496269356) (lf 1843359) (lf 1843359)) (node (lf 1564851) (lf 9372026940224896368670) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 1044920334828765192) (lf 1810587) (lf 1810587)) (node (lf 17249067249) (lf 9003056033251550101540) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 11208302727) (lf 3457327) (lf 9076734934150581715000) (lf 11208302727)) (node (lf 828755251310133384) (lf 14227767331) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7822338331541218279556) (lf 7896017207143898185774) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986864231) (lf 101164197019656) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171471) (lf 3195245) (lf 1171471) (lf 1171471)) (node (lf 3557187603) (lf 6715425569931664982032) (lf 3557187603) (lf 3557187603)) (node (lf 100344827939107644646129676) (lf 8265096207105371308084) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503521126143666995246) (lf 1153035863212032012) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10256777031044682629126) (lf 918823944785068062) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802102669463) (lf 8264925058224903012382) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112149942421) (lf 117661166649416) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975031351) (lf 91269531746326) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29140078370853) (lf 1144021519413788718) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581245) (lf 7822284270745919422504) (lf 1581245) (lf 1581245)) (node (lf 15101305037) (lf 140747421474836) (lf 15101305037) (lf 15101305037)) (node (lf 3260675) (lf 1153022670817132582) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138823) (lf 3408145) (lf 108864805060676) (lf 1138823)) (node (lf 8412526037914533249156) (lf 954870335600754742) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292319) (lf 9371909852132142661672) (lf 12819292319) (lf 12819292319)) (node (lf 15101321425) (lf 15973179502) (lf 15101321425) (lf 15101321425))) (node (node (lf 11342520455) (lf 3506497) (lf 1153049061109858372) (lf 11342520455)) (node (lf 59927477723173) (lf 1144030864524427348) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120453641) (lf 8265060175009817395246) (lf 44535120453641) (lf 44535120453641)) (node (lf 131957033566376) (lf 8560181037701221892104) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 9346855575561) (lf 3506559) (lf 9346855575561) (lf 9346855575561)) (node (lf 93089501971846011145191444) (lf 109960827043856) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535388905489) (lf 7896125297933001785398) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192107241) (lf 7305739393590442262542) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659209) (lf 810740302842593320) (lf 10134659209) (lf 10134659209)) (node (lf 35737953542185) (lf 7822284265248361283614) (lf 35737953542185) (lf 35737953542185)) (node (lf 122609976533143) (lf 9371909871923351961676) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040507) (lf 8560226081394077073430) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630618117) (lf 3522845) (lf 129756331606096) (lf 4630618117)) (node (lf 783718705347707014) (lf 954868685058244672) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12953559225) (lf 8264961094718503436332) (lf 12953559225) (lf 12953559225)) (node (lf 1925283) (lf 936857584546742342) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3178833) (lf 1153056758496673872) (lf 11476787339)) (node (lf 1062952877763674252) (lf 7084261372214724771856) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107132035271) (lf 7379517383576880857140) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429734148749317144652) (lf 9076437672385918910476) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 3422740499) (lf 900809545336029200) (lf 3422740499) (lf 3422740499)) (node (lf 134702859460757) (lf 8855391997673941401616) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709085556881) (lf 109964048269376) (lf 123709085556881) (lf 123709085556881)) (node (lf 1990771) (lf 91269397528596) (lf 1990771) (lf 1990771))) (node (node (lf 1302559) (lf 864785697394393132) (lf 1302559) (lf 1302559)) (node (lf 499763) (lf 123155906297886) (lf 499763) (lf 499763)) (node (lf 696393) (lf 9371909876321398472788) (lf 696393) (lf 696393)) (node (lf 14093884496544365527102) (lf 129753378816036) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1006706695) (lf 3260711) (lf 17181884534) (lf 1006706695)) (node (lf 10920940896786378440712) (lf 1144024264971190339) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 97926681115941660810297348) (lf 123156845821996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 8707529810309797806088) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787531) (lf 3473761) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015105872015) (lf 8264898028930557345808) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758980235) (lf 8855337974269622157364) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 135249326424076) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136283283) (lf 774708756708950046) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 7527046288075924013086) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 9371900858127027437632) (lf 16309215443) (lf 16309215443)) (node (lf 16443662517) (lf 8560181044298291658772) (lf 16443662517) (lf 16443662517))) (node (node (lf 15101075601) (lf 810743601377476654) (lf 15101075601) (lf 15101075601)) (node (lf 1466523) (lf 95668786282536) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 9396248588) (lf 1728715) (lf 1728715)) (node (lf 141304358904001) (lf 108862791794726) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13355835527) (lf 3391797) (lf 9003056044246666379320) (lf 13355835527)) (node (lf 1044936279962452104) (lf 14362894422) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1630279) (lf 7896026214343152943150) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 127552476479496) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603766799) (lf 3375473) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282405043) (lf 98965710602256) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871693) (lf 8855446060660679245876) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773485231) (lf 9076464695083194810382) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671546515) (lf 10603749406) (lf 10671546515) (lf 10671546515)) (node (lf 105015642742935) (lf 7527082316872943042590) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 7896161336625625464904) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805995245751) (lf 101165136543766) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 55528894341157) (lf 864790095440904244) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564735) (lf 7896107275837910876200) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 747687708499165220) (lf 1810637) (lf 1810637)) (node (lf 3350935) (lf 1153030367398641702) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286727) (lf 3547567) (lf 9003056034351061729318) (lf 286727)) (node (lf 95119098552453) (lf 963877534721294388) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309039) (lf 7822338313941447966760) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 882796796832153638) (lf 8523604055) (lf 8523604055))) (node (node (lf 1122313) (lf 3424567) (lf 9076897063737167347768) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 16107462768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117661167575234) (lf 7896071250339426730030) (lf 117661167575234) (lf 117661167575234)) (node (lf 7047258153) (lf 17180983304) (lf 7047258153) (lf 7047258153))) (node (node (lf 96216999387271) (lf 3252619) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308920467) (lf 100065222246416) (lf 16308920467) (lf 16308920467)) (node (lf 121509793800333) (lf 7822284278442500816950) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654017663150) (lf 101164599672846) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 14429708439) (lf 963857187447791646) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361651925142) (lf 9371756724247253647390) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 9372026963314640552008) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139654554370230) (lf 129752439291926) (lf 139654554370230) (lf 139654554370230)))) (node (node (node (lf 1335435) (lf 3195157) (lf 134153572876356) (lf 1335435)) (node (lf 56628540203047) (lf 1008906383028650038) (lf 56628540203047) (lf 56628540203047)) (node (lf 9371810785588483047582) (lf 7822203208151649861676) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1153045214564942032) (lf 2097275) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13490004101) (lf 3260741) (lf 9003056051943247773766) (lf 13490004101)) (node (lf 11068532865973856059404) (lf 1080987066810892384) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874309) (lf 139649654702126) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288176133265261412394) (lf 9002947931467330224136) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1225023080250851340) (lf 711647910458277904) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 101716973740197) (lf 9371846788543219826704) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750363153) (lf 123157516910646) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363537) (lf 7674737325460087685134) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1515669) (lf 11275624488) (lf 1515669) (lf 1515669)) (node (lf 101717107974313) (lf 7896107270340352737310) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108003719927611542) (lf 123159530176596) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17248985277) (lf 91270471270436) (lf 17248985277) (lf 17248985277)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 129757942218856) (lf 10000343173)) (node (lf 22542605918217) (lf 1144019869408149568) (lf 22542605918217) (lf 22542605918217)) (node (lf 581699) (lf 8265006130714777223212) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 76974940848136) (lf 1876069) (lf 1876069))) (node (node (lf 1140957195) (lf 3178841) (lf 1140957195) (lf 1140957195)) (node (lf 61026049810471) (lf 7895918111459421437968) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 8264961099116549947444) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873101) (lf 7674521151578461880332) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14161436819) (lf 9664225296) (lf 14161436819) (lf 14161436819)) (node (lf 9002839869819446395028) (lf 6641584558137745408030) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132506252353681) (lf 112163071557696) (lf 132506252353681) (lf 132506252353681)) (node (lf 16443662515) (lf 114359142055956) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960982613777367054) (lf 11543273516) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 417835) (lf 8855392005370522796062) (lf 417835) (lf 417835)) (node (lf 778315) (lf 9371954913417183887446) (lf 778315) (lf 778315)) (node (lf 141304358887615) (lf 7305739405685070168100) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2617368583) (lf 3375405) (lf 8560181064089500958776) (lf 2617368583)) (node (lf 101716168335497) (lf 963882481382768716) (lf 101716168335497) (lf 101716168335497)) (node (lf 125908377215173) (lf 8265105209906579554348) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 90169080578056) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 3195235) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071961176664260774) (lf 7527046280379342618640) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928820162629) (lf 9371864822732938641460) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 7305793435686459179020) (lf 1957999) (lf 1957999))) (node (node (lf 954862087049461892) (lf 810734798842003486) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407757334) (lf 8855211861385427648542) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 46734814781461) (lf 9371954901322555981888) (lf 46734814781461) (lf 46734814781461)) (node (lf 1103514964915290292) (lf 9003056024455457079316) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 352291) (lf 13087653934) (lf 352291) (lf 352291)) (node (lf 4362575917) (lf 7822230227550390878248) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 10403037198) (lf 6510321749) (lf 6510321749)) (node (lf 141303419248833) (lf 17181229094) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 548883) (lf 3227913) (lf 114361557975096) (lf 548883)) (node (lf 99517413499013) (lf 1144013269854871604) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341871) (lf 123156577386536) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 12349300792) (lf 17114603743) (lf 17114603743))) (node (node (lf 9740061023700435124228) (lf 3506491) (lf 1153030369411907652) (lf 9740061023700435124228)) (node (lf 11745452171) (lf 17046683715) (lf 11745452171) (lf 11745452171)) (node (lf 117661100425350) (lf 109962840309806) (lf 117661100425350) (lf 117661100425350)) (node (lf 7047028777) (lf 7305793433487435923464) (lf 7047028777) (lf 7047028777))) (node (node (lf 6420178585566483398790) (lf 3187075) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638579221) (lf 7379562399781945344016) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707800064226900869260) (lf 7527172402059630149686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913489) (lf 127552879132686) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171532435) (lf 1080971123556745246) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 100066161770526) (lf 1515577) (lf 1515577)) (node (lf 5839052823) (lf 131955086458956) (lf 5839052823) (lf 5839052823)) (node (lf 974953) (lf 8560117995003019984918) (lf 974953) (lf 974953)))) (node (node (node (lf 1089541) (lf 3227927) (lf 127556637229126) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 900825489529700416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 7379508371979579588652) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 1044936279022436408) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13490266249) (lf 3211591) (lf 8707908152260916215888) (lf 13490266249)) (node (lf 130303739125901) (lf 1144037463741677664) (lf 130303739125901) (lf 130303739125901)) (node (lf 7047094345) (lf 9371900848231422787630) (lf 7047094345) (lf 7047094345)) (node (lf 16040943819) (lf 1153049057083326472) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059465) (lf 774708755769425936) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573461) (lf 8855355968876922372112) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396644407632368042000) (lf 8855392018564662329398) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 141303419314385) (lf 9076734911060837531662) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1269907) (lf 1144006675268616232) (lf 1269907) (lf 1269907)) (node (lf 12416639145) (lf 112160789856286) (lf 12416639145) (lf 12416639145)) (node (lf 5839167561) (lf 131955757547606) (lf 5839167561) (lf 5839167561)) (node (lf 140753864851644) (lf 9002758795676143108132) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 130857722298476) (lf 11074117765)) (node (lf 57727112241161) (lf 13423108168) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630403) (lf 112161729380396) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 9076428662987640897544) (lf 7047258149) (lf 7047258149))) (node (node (lf 3020038157) (lf 3359067) (lf 3020038157) (lf 3020038157)) (node (lf 11142328850567594852390) (lf 6346436645261274316816) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8560226109437932765320) (lf 7822284277342989189172) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307900154029) (lf 107761535320076) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5704425491) (lf 1008895936393117712) (lf 5704425491) (lf 5704425491)) (node (lf 31339772796967) (lf 92369580261406) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080987069898653840) (lf 117660629778496) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1108019665060905138) (lf 134150351650836) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 8191210140077751713934) (lf 1008900880973791267) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548467) (lf 9371909846634584522782) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 10402988040) (lf 1827037) (lf 1827037)) (node (lf 1153061708849987774) (lf 1153022670682914852) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 4765048839) (lf 3522861) (lf 8707800052675719594040) (lf 4765048839)) (node (lf 128105521160357) (lf 1080976071694614604) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111747289221) (lf 9371954890327439704108) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 7305658325498614562824) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891648401546) (lf 3309929) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8781505959233624260750) (lf 7379481334988652527632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 131953475846196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574767) (lf 8560226075896518934540) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 30238650327047) (lf 900809546275553310) (lf 30238650327047) (lf 30238650327047)) (node (lf 135802505339063) (lf 95668115193886) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135043605) (lf 8855355999663247949896) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 6789140491931134230550) (lf 8523800631) (lf 8523800631))) (node (node (lf 1400995) (lf 1080959579020197934) (lf 1400995) (lf 1400995)) (node (lf 499757) (lf 8264961092519480180776) (lf 499757) (lf 499757)) (node (lf 761941) (lf 10403086356) (lf 761941) (lf 761941)) (node (lf 3195139) (lf 8707691956389057855526) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 134152767569976) (lf 1204357)) (node (lf 6641602578041397330052) (lf 12214362166) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575583) (lf 8265096200508301541416) (lf 12953575583) (lf 12953575583)) (node (lf 17114587295) (lf 13959913552) (lf 17114587295) (lf 17114587295))) (node (node (lf 9740205152083120300038) (lf 3408193) (lf 1153035866970128452) (lf 9740205152083120300038)) (node (lf 1417261) (lf 1008922871206674467) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 112161863598126) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474212521) (lf 9002893888271801679880) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 783713206245908614) (lf 3383707) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64325255864357) (lf 8265006115321614434320) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 9371846809433940754486) (lf 1712209) (lf 1712209)) (node (lf 1657386792662171728) (lf 135249460641806) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 118209782145159) (lf 878296496611885096) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558569) (lf 9371765731446508404766) (lf 35737953558569) (lf 35737953558569)) (node (lf 118211661586583) (lf 9371900864724097204300) (lf 118211661586583) (lf 118211661586583)) (node (lf 958521) (lf 8560181045397803286550) (lf 958521) (lf 958521)))) (node (node (node (lf 4630585349) (lf 3440925) (lf 135253218738246) (lf 4630585349)) (node (lf 100617059360903) (lf 12886237248) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575609) (lf 8264952087519248678956) (lf 12953575609) (lf 12953575609)) (node (lf 1876131) (lf 1044942876092203076) (lf 1876131) (lf 1876131))) (node (node (lf 9597722763) (lf 3391821) (lf 1153052360450097232) (lf 9597722763)) (node (lf 846771849111306380) (lf 6346391609265000529936) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912455614661) (lf 8855446057362144362542) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 1153056753664835592) (lf 1941613) (lf 1941613))) (node (node (lf 14026940553) (lf 819744752043212816) (lf 14026940553) (lf 14026940553)) (node (lf 134702591025301) (lf 123154966773776) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178579145) (lf 8855446061760190873654) (lf 132505178579145) (lf 132505178579145)) (node (lf 1153054011731837136) (lf 8559964871516177481748) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 156136825651220) (lf 878300894926897196) (lf 156136825651220) (lf 156136825651220)) (node (lf 12953526441) (lf 9371864810638310735902) (lf 12953526441) (lf 12953526441)) (node (lf 712777) (lf 139654083887216) (lf 712777) (lf 712777)) (node (lf 2089087) (lf 108862657576996) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 134156391448686) (lf 13221798021)) (node (lf 57728185999369) (lf 963880282359513160) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734412161093) (lf 9371864818334892130348) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 8707502788712033533960) (lf 7852564517) (lf 7852564517))) (node (node (lf 5167489029) (lf 3318163) (lf 5167489029) (lf 5167489029)) (node (lf 96218744414351) (lf 7527028265980833103888) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 7527172400960118521908) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 129751768203276) (lf 16175177933) (lf 16175177933))) (node (node (lf 10182981059645083369476) (lf 1144021517400522768) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 65424767508503) (lf 8855193846986918133790) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430150867) (lf 7896161332227578953792) (lf 14430150867) (lf 14430150867)) (node (lf 7852564533) (lf 9002839851673342902292) (lf 7852564533) (lf 7852564533))) (node (node (lf 1581201) (lf 1144008874291871788) (lf 1581201) (lf 1581201)) (node (lf 1564843) (lf 7084324435803647606824) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 140747891343368) (lf 1827027) (lf 1827027)) (node (lf 17249067233) (lf 1153049058962374692) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13355786375) (lf 3506479) (lf 1153035866164822072) (lf 13355786375)) (node (lf 1044936279962468516) (lf 14227767363) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8412634141899923931268) (lf 8264952088618760306734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 107761266884616) (lf 7449927751) (lf 7449927751))) (node (node (lf 17043571204107) (lf 3244397) (lf 17043571204107) (lf 17043571204107)) (node (lf 7717953587) (lf 7084360451406527102992) (lf 7717953587) (lf 7717953587)) (node (lf 114912724082885) (lf 8265105214304626065460) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735787) (lf 9003056020057410568204) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10256777044239291965458) (lf 918821190502998046) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 100617327796375) (lf 9371729702649489375262) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206597) (lf 123158724870216) (lf 134705007206597) (lf 134705007206597)) (node (lf 113039213249465437307715638) (lf 6789149499130388987926) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 55528357437477) (lf 819754099167117364) (lf 55528357437477) (lf 55528357437477)) (node (lf 12685058221) (lf 8265006128515753967656) (lf 12685058221) (lf 12685058221)) (node (lf 1843421) (lf 10403102742) (lf 1843421) (lf 1843421)) (node (lf 3293443) (lf 1153029267886997542) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 114362363281476) (lf 1204359)) (node (lf 8412526040113556504708) (lf 963870386754863158) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325175) (lf 8855446054063609479208) (lf 17114325175) (lf 17114325175)) (node (lf 17248821471) (lf 16375832692) (lf 17248821471) (lf 17248821471))) (node (node (lf 13490004103) (lf 3522881) (lf 1153051260133146692) (lf 13490004103)) (node (lf 59926403915789) (lf 1008923975214694486) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028807) (lf 116559910174766) (lf 7047028807) (lf 7047028807)) (node (lf 1080992018976014504) (lf 1153030365385375752) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 44531361898509) (lf 3539327) (lf 44531361898509) (lf 44531361898509)) (node (lf 93091568025198314593337380) (lf 7822320286348798918672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192781) (lf 8265060179407863906358) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363565) (lf 7674674275065304383502) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12416376981) (lf 819747502097350696) (lf 12416376981) (lf 12416376981)) (node (lf 4362543157) (lf 8265006123018195828766) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 8855446073854818779212) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007731) (lf 9076734915458884042774) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 130855843250256) (lf 2483200005)) (node (lf 819747502366670982) (lf 963875884313002048) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 17248559293) (lf 9371765739143089799212) (lf 17248559293) (lf 17248559293)) (node (lf 1990851) (lf 1044943975603830854) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3211601) (lf 1153052362060709992) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 7379409277394614468624) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 7527091336166825705524) (lf 114912455614601) (lf 114912455614601)) (node (lf 110016382146554406048989228) (lf 81373255860236) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013707411) (lf 900827137522073616) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 9371900831738748370960) (lf 134702322458773) (lf 134702322458773)) (node (lf 132505178579089) (lf 7822320312737077985344) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986896947) (lf 7305658332095684329492) (lf 7986896947) (lf 7986896947))) (node (node (lf 1288063580368977934) (lf 900827139401121836) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 499755) (lf 131951999451166) (lf 499755) (lf 499755)) (node (lf 794697) (lf 8855446078252865290324) (lf 794697) (lf 794697)) (node (lf 115457101795695841518534718) (lf 130852890460196) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1543577607) (lf 3309863) (lf 7305793459875714990136) (lf 1543577607)) (node (lf 10920940896786378424328) (lf 13690830883) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 97926681115943859833552900) (lf 131952938975276) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 6124994647185017716744) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835723) (lf 3490145) (lf 112711552835723) (lf 112711552835723)) (node (lf 131404458746023) (lf 8855193839290336739344) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772246155) (lf 9371846808334429126708) (lf 15772246155) (lf 15772246155)) (node (lf 15906676909) (lf 17181016076) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147925125) (lf 878296495940796446) (lf 12147925125) (lf 12147925125)) (node (lf 93694038668630720082395158) (lf 94568603549726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134419) (lf 8265105220901695832128) (lf 14430134419) (lf 14430134419)) (node (lf 134706483601589) (lf 1153030366190682132) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 123158188507280) (lf 819750800632234030) (lf 123158188507280) (lf 123158188507280)) (node (lf 1400987) (lf 7822203205952626606120) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 828747552983023628) (lf 1728667) (lf 1728667)) (node (lf 141304358772929) (lf 114360350015526) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11208417415) (lf 3424565) (lf 9076843020541638803512) (lf 11208417415)) (node (lf 1400875) (lf 15033172003) (lf 1400875) (lf 1400875)) (node (lf 12027664485213765386246) (lf 8264961095818015064110) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6912794663) (lf 129751499767816) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750411) (lf 3408241) (lf 25840603750411) (lf 25840603750411)) (node (lf 12148170899) (lf 7822230214356251344912) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323589) (lf 9371954894725486215220) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654084813034) (lf 82472901722126) (lf 139654084813034) (lf 139654084813034))) (node (node (lf 12282159251) (lf 13087522846) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 98966650126366) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653364932) (lf 9371900862525073948744) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310192311) (lf 107762206408726) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88255274378863047984037892) (lf 864790088998453300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592311) (lf 8265042157312772997160) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 11007123492) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 8560226090190170095654) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p42416 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197c34d52218b9e487e20f87cea43b07ac0278216a4373b54769870f1db148661e687d70fa1485e29a85f50a2921ae481886a90df2284437521585020b4a909c66d043d48462ba85e2a41f02dc074520d88360e0a904c641005941c69049071241241b2838c797216141be83690710e1641ba905c52b0a46363277bc7990f2e3bda0ffc1e300760a7c0ff52098f321e4c83952078e8647ca902c0b7021d03b605b80eca4071d0c3b35201a07a40fc385903aa3ff10548ab51fda0821e4c81d51fb82260a2c05b82bea3f311342f985f508f547de48f88918796228444851f59236221e4868886a3e71f043c151f185720b0414580eaa3df02dc07551ed836203aa8f5c5590e9d47a605b8110a3cf07bc145802ca3a7018c8e947c78f8e10e43f451e586aa08b28f1c0210c8912062238480a10f1e4c3cc9086a3c30bf41f051df83da19128eec8571015476e1e985e2a3b3024c426c84d23af244440651d5a38a22f28e9c4470902474604988ad915a243c4055191803e46428e7c28905c947362958ad8a39719143a485e2a3930f2c44a89171111471e200842c92170fa421748019002242a22dc44508b53b0601d80431d81471648788aca38717542f0850ca383078c0ff51bf888a1934253845aa37b1c0c14483e08e8b1d142f151bb851202f408751b98eca1ec28dbc1870c2a073a079c617084a1f42077c0ef002a03ca8dac5f908c214328d9c6130efe1f3a8d8c7610eb619128d7c61b235b10c48d5c8df11c222723efc4190c1e1f7c3e783f50bee1ecc35491a2a353183c3ef91a788321f428d2c5fd0f65468e3d887b30e86198c32251a180aa11d28cfc025003e185408847f1901a1fbe00887f10fdd467635784e0891f0204247519b8c361ef48ccd0dd11b1123e227859f091d44e62cf9138a32f108c3e9516d8cbe11ca8afc1ed06e209a411f45778c9e07fa003c05f00c615dc0038f809eff107c3e640078aee048c02f8f830aee017c03080071ee93d163d19134800f15dc02f806300b6457c42a84b71f0a001c7bf408b867e059a003c57700be07b4044808b00b61e643c78f7d1f160dcc11f8007034e3cca2bbc12300c645b4816916d00c2018c7a28fdc8ae715cc2bb85e2a2e318640ef4f45a2da018c02e8f451e1544e61c0916e9e8b018c8b68f451c2a016c08d81c9232a45c408882dd004a06641bb83e1023644e40ef8625207144e621f90389e8b07b48b680890116046c031805b0336068c0c68f45201a1e643cb902f207240d4312872f0cba08fc34d826509863edc80e83152272138c2a75195817a0b5c08751938cba1a728c8c0250221463e1ba8784a31b0c141f0518b8bf214420e0c809038142ce17e8384a0eb42cc836878f20e942ce3cc8791216546261fc83fb043d461e80791818f3240ea8b5d16b201d45b68c0916ca30b113c0c6848ea30710a40ef518180b6113c247859f00b621540d1904ba0961e3c3cc9018a2ff11340f58057005945f62ab85e286770cb419d83e0a2f71994282847a904f2444413517987e2077a8bbc4b722c945d6336805708ed22a646b88a8a2e724444265171839204528b7c7430f09215625e91648ff304fc1f040078c9a002400380010ad61e6422e8f7d115209843fc8f6d10a6033c0ff47fd8ffa2152061c1b1018545b6091805f00c6016c8168f83089e068c807848f0b3e45ae3c89042919723e44655169817e0442825d0110f22412a244c44f0911457e7c0844f22bd459e08d81dea2cb113c2455163840e00b28aec025033120fe8ae883ea2c31b9c1754809901220fa8afc48b1f01457648b88d8a2b7056c0b0802ca2b30fcc3719116a2af0a2417551558bf216028a9c44f091d45460f68240a29f074c5b2514d8bea14d4286514b8fae1f546cf482991f220a247bc90711ed452636b86e318d9451e2fa850ca28b44c42e051438bee0fe43d951419222229289fd10511b521a648988689013202489ec8d90c3544ee36e8644a273002400380010cb2116c10091379152235c42951358bfa144a899c3f3222d44c64528911119120d643f890d106d1ffe3ff8835036d44be0d681b1022144b6202840f190144ae34681f51f7544a647e8716a24f0a24173512585121b8410482b8a24718e437f49158c621bfa47ec915122e23f2890c4111715447e0b2846f0b11240638b88039006240288ec38d22370f6c177511983de07c41f0511785120af288ac39f19bd444e26e85e2a2230fec37187b4a21f1a3438c510d80e202c400a8110a2170ffc87951099006207c0935107912e44164898834904322740938805900a2082881c20507ee0ada880c89710fb244c43e50ff88a2114c2f150fd927e24f401650fb81ce083c15f50f985fa43de14483f707c143d63e09018a1e70bcc1b150f18cd211e2877c84b10af243c42b4117a1ae10ca08ac115003a045a472c8950859227e48f842d100f201c44f47ed8fda23943174875920621d2438c91710e143b62ab8582a1d7100c874c43121cf0714872c89521c7245c41f50e1838a437e48e884791c2211a86ec9171229436e1fb82b8a1b310c486bc915122e225286ac40121a70fa421880cf113a06e4868c8051075433e06781b9219b049c21ac83512262072219c435077610ca865c5eb07d206da864c6050806070a863c4db0a15431635a83df0bc5) (q (ReplayFast.packedGroup 6 0x4bf618291eaa5f70a4432252f98afa11ea97bc0b905294bd648a869ca5e7196c38e869ca5e3196c34e4f6b8b1e3daa977c52b1b5d4bb62da8b34a5d7107c1f052e98bee1eb2973c88b10654ab63a192aca5cb17d4285415d82ba0522483c03d120d195632a845ca5c716447e152e1879a0e323f9c7f302054b7e02592dd8cbe11da96dc1a91f764b663cc8fb2a5af22c49159288a5ab02ec07552d1904e20b2962c7230d35497613580750161496e57e839f1625494e181814891f323e47d947f390321fca91ec5f90b02177428651a984d61a7a88fc57d21e1447630b81cea217137406150cf8836447248bc3db0719244e3fb885e921f13a422d490d8ce21202484c65b0d35241e27491be920b199423b4903a2464ab242dc10310b608aa47ccfbb049a3e9a478c82900211bd635286f491d701bc92e48e987de433a470c67724b5237e037925291af113496848d5889a48f22bbc1e30aed1f7e3ef91a891a717e488f420383c6080a100c1e304011166222845888bf111422f48d18722442a117c1e5045d08a60f282288907111c241422b83ca08aa3dcc79d0f711efe3ce87be8f771e743dd47bd8f3a1ef2450c4a9258921264508848907b228441e48239142208a43cc8e110f1231647088de9127238446247fb91261fea40ac89310291fde46b87f69167235c45948b9920622e2431c90310c5207e481881e90ff243443f474192261d02432c91310c91fd648987f4916f244c45b46a7922e1a9a445c9171115220e48b888285f723e417d48cf91f22422460c90711811fae48787ea8e8324143a046a791e21a9a317c8eb0c5d2236474862e8b9b23542e6488b919e173243cc8d30b99219646885cc879722341e547f591160f2a17dc87905f50a1e432828680231fd400847f38fe600423f5c7eb00211fde3fb80108ff71fec008527d80d249f2930c06f24c10e2e227838aa4f3128493c434b889e0d2a909c1eb242507fe32981fea433183c90c4ec1807e3b028dbc1ad236d4676228919ca34311348d0518983d646228bdc44d22f545b6226916ca32b01ec8ca4149835e052214ac1ef052908f60f6823c847707b411d44e188a2138210fc1eb043d08760f5821c843307ac10c421b83d6086a11cc1ed047111d6226847488f7113423d430983e20c222b1c4530ac5085e0f58216839f06b40e74477889a11da239c44d08e508fe03f823ea2bf01fc8af51b3883e46ca969c08322a145d62269174a22317f488852d18a0211da967c3db07ae0e12966c5570b414b2e0be802ca593167c160c37522dd0aee15d83d105814b1e25d9164a45f01ac0f2928910ba48ba91dc4a924754b16020923aa58701dc8b25283a4aa120287cc6652505223e20d90f8907720ec1e588e1111d4b0603a826724d921864498860a57f1374288423f83da0e0411f5249a4921a4295ec7ef115d49b60f6926ca4771114326923aa57706f40ef52b9a20e10aa952c44725494ade1b9916ea56b05042f152b3a49a1e02908c57924214ac60f282cb04551176222845c845b079411652af87f20f8292dc1e524fa0b2c92d52ad8f821e02955c11d0125090603f81ed07020902954c05f254e20c494452a383da4a8a953c03301294a962c78482a44f07b41b99226a5470dc491352a180fa454a94fc74323cb19a48f2529d8d524a6e3e086fea533020c8a9527f8b3649fa246c44f0102167c246522d80d648b28cdc5f90b05002e00581029223180c8cd48fb8af206aa47ac91111e9205e48788168deb1bd4430889311f5222648b8889079520c641888f910214a5e09d92958ad601040ab52938e861e02929c58f24a54a46354871d0dc911fe223847ea4a7111c929528f87f20d02929c24b0cfe494c1a992608917113c260848a8b1307b491345858b0a17442c4409980de026223cc44d08f1494e9298482a51b17742ec85a0a5170f6c1725271898e49c2415c90f10554a0e22680512505026692c925303ca026235fc6a50d7d4a2609d8178a4a7494c45952878cbe1332452c8a51222203404a5285889e196c02884b92507142423b528180be0252283c50709f6178a937c65f24dd49fe2ca85e2a4fb19dc240527b809a03aa93cc06324b10de61bc837f07c149de38e926891cf2444473862ea4eb07b411f5273897249c632f86a0a3cb15f419b8766813319f48f240978d521b92000c09700020262937c4b90d3549b61b9823ea4d7111401b845ca4d31aa43815267a20a2102932c29107c1475e8eb88a4a4c700dc923526183ca19fc116525f8226074408c525d888e079433f822d09060d342c58784a4b722cc929822aa4b3111c33d858d0905495e02a81aaa4ab4504457525391ae217a928c5d90a15493e3e091f3249b18e4380524b8c721c1a924d1c511d9491e22286550ad21172922c78324871bf432245a986161d9a2d3c5a70bae16a2920c08322c948fe2ab85a4a47b1d0c3348644a47715ac22e5237a46e05e2878c44d21e148e602691eea4630d749185237a45622c291ac0951027235c409438b80ee12321c4c38907aa0e2a919c65d0d4148c60f2922e90b7216c40cc907103148be339806b0459121e2278486a45b079409d8353045a05e442ec85d245723e4418434b80fa122a0b2c20b02ca0d1e1a583cf068d48a686f81c2a44f020c11f5225830e18542d252238986) (ReplayFast.packedGroup 6 0xf4c1ef82bd0bc206bc2ea81b103d645fca4a802d0a26384c121844f09da194401e8e151386033c4a194971496116c05688ab1b9e2054a445497892a125c70c82711b9d52560d781b1292947760d881ad023244bc161811b23b9525610d81eb0c6a00b2a49c403085d52460d781b11382270c016412f825e44baa47d165291b12ec25c8278a91704bc087548980c6024aa43c23504f546e62fd83f923715216041936aa90703640dc5481846251fe1d7827aa8fb058ca3dc3b503551b4e36386d30c8951e6229844f0b4551de33286630afd51d61ff835f28e710bca38c887113151be35785e2832707bc0f682e4831f063c0c9802ca8db14dc36b85fd0aae11842bf90c723612196301879d0bd62192a35c5570b0151a619f9442a8cf0a3c1755465889a114428554638da21b1432254618eba1d8c322545fa2a61332a2ec6d70a25516e118920d04f60f6c39182e6a8b317aca2854078816501aa2bc5eb28ab5144a29d13f0c35208e41188e2877f023409542a98bba17642d242a585520efc152545187de033c0dc544f8c0618145d0544d882e10943f4544ba1223a8424b90a0812f1c8404b544984620ba2a23c6ab09c1511634082789f5b0f9ca024e699cd23f4c1278faca88719ac10f5441846609d2176c3af046a09d2174c2ed07ae0ba2a1fc6d70a1550f61188388a8771f6ca1cc6fb286150de3b48384a84b1dfca124cbd873e0e6465e5435846250ce96782e6a863108c3e8542f885a435c3dd542d8abe0522a15c3f50f6550a603d8238a84f1bbca115425831a0e1aa11c4110c161ef2a10c68d2099507e30991a6a83b404c3d19016a8370fac0fa83a1064950663ce876f05e647dc3dd54178e92158a9c0c74b2701458607a916090ef21dc16954158cce086243bc84710ed504e11182cca8230f1c18f540f8dde1ee2a06c23105cd502e1798395063d502610c866b0cce1ed2a03c6032745501614082a6a80708dc90654018fee22329ffc6d50d9219129fec40527af181c9eb53fb880a1eea9dac39d238d4ace1c18385031a4aca894d1290e2e171c9da88fea7f317dc1fd860f0fae107c3d987cf0d9a468a9ecc3fb27b14fc607093f0a7ef0a2421182eaa7eb0e7421653f38dde1ef29f8c0db00594fbe17e8344a7db176428853eb8d1a40429f4c66508f14f9e2ee8510a7cb17dc3d853e384420d820e3c4090c1205c43b981c706c6210e4438842a7b317dc9ec53e18cd211da9efc6fb08460b9c03d82eaa7531dbc3dd93a90f354f762ad8148a7b7091c7f053d98fc24eea9ebc76d0f754f5615b93d38cce08729e8c68d0e354f3e10293cb279b1e8c15c53cb840a0d0a9e4c8030e314f1e2ab85a2a78b088c1b053c3873640429e0c76f0d1a1e6a9dfc07b00594ef63779128a7771b643d953b98db64ede07282bca25344a43de53b5916e13ca870c41121c21eea9d9c2bd01821acc27053b187b60ae29d7c5570afd4eb61eb82b8a757171c27953a99002246a43cc87912394e9e20a82eaa74b1dd43dd53a38ede1eea9d0c2f311114e769ce84f0a73f05540dd539d917220e29cdc66b04314e6627085e2920b160c2bf805512094e5e0298216a72b05a49c9c769070d4e4606c8b66a71f08c4172538d8cc20862737c0810911398e40f88449cbf4e34731806f00da397a731d38d1cde01ac731538d80be01840318f78915b0184250867f012a22b4241538b8cc24e26024821aa70f13041c553858cba4de29c1c67f04554abe3b382fd255d4e0609f8308a61f01ec987537f90a6204c003c00701294df605b812d02254dee43982d2a6f31c8c34e52a78c1e1f3a452c037114a491a91dc033254e475c91d46558ade195219dc015017a0cec10e530d80f64c32993c03309564c9a9bbc04f04354dd644a8430a6b719b49ad53738e4a488a9b8c26504394dbe1f0936d8e8e0c229b5c66d00ae4c829b4c23d111e49d21b8c07f06e249d29b3c0530cd60cfc10e536580a211d29b1c59d22a54d86336805708f5467605d919ca6bf225c217535d8c7218c43b352ab806201749554007800e00029adc05708f121464288200a6b3204c95352498cde1c3c92440ed8cb2116c8e084e3052e03b29abc65f0986235a88fc055223d235e02888d6a647099499153418cbe4d02199c33304394d5632e869aa6a702048b253518cb2116a9a2c679006204749a2490f8cb2243a9a7c6770062048c8e9534d82c60d129a5c4db0d694d2617e838690a321440ab53478cf2018409093458596477604991dd04554d0e25e834aa68312e423b533f8cee018c0188123267e120293ec05d24fa4cfe4568090a67b20ac4255249a492120299dc041062a080299cc66b04394cde17e841b070d4cd62e785a4a6670fdc88b533181ca143a997c16321d94cb60c08148a657198410d532980861964993831511561ff410053278ad61172992c58f0932120a991c661264349d411e821d111e086a98fc66d04394c761eb82bca63719b410d531980ee122a98bc13b016a00e495ec447257a4a9298ac049042d4c4e8b98200a62301dc26080b090a320a442845158c4a1542287c50f0ba61452481c7c112054c3e1709150a61b0b8411e530b883a0e1a2b0c5610e960522984d1c509014a9603692a49edf163c7b7530790d60f2a982c58f260706847b6530185fa0d0297fc0fd1941))) (q (ReplayFast.packedGroup 6 0x131c26085811c52168c7158ddf8ad6163c54a8a93013e00b26becdf900d607946f985db0bbe02c403880771bd2168c715858f0cfe35f401d90f91c5a377c24c93169afb37cc2ea85df0b0238a42b584931af947468e894ab8026011400351d19c3206a412191d11c02093470751d1835e06c40f6807523a200b4003844f026652a426580b0a953140c8f654a787a6175437286630f6152960d781b10c7618f4016408b8afa022a428c65706362142a51cae301b22beaa50d0ef2381527e028850123d952761ef83d3036203ac077804f0571526e02680e8a92b01140585491835e06c40f680830059522625c92c4a3b3196402191d92381216e165867910b551a62488090a6ff182c0e2533f80f60462705ce43049e382a6fdc1710eea37ea95ece1909463852952c08304794a8e0d681dea52338041278e18a4e3438c47252478766110a916d29d234523c6478815691bf128446f52098b1e22b28eec67f2459031e00383df0bb60f642ef8ddb018e379c08e8dcf00e601d403b8df705ca38542d1858f035238fe7008df707b20f740d68e0f07060d4c5c880fd18f9031e02d807100fa01ec03c8dcf1c2a38046fb803103ca19fc25088df1c1e031c0d392bd027637ba71bce37095238fa71bce33093e38da71fc4931c7d00ee332804b098a00ea8ebc7290d3947460d781b1089a012c0164dd987be0f646ec51c394da19128d4c3b504e911668eb8458a2ff099434e50fd831a06aa6ecc2e722fd30d601a80311bb1301e029946897b3018c8e8927894cb2034047490f8e3e4a72454c6a923bd1936226844f09a1001e0038e190c9a22a234fce131c2e193e332803a8c9b1e4c8d444e98c9a193c70980571bfd122e10782b68133018c030805f1c2a38049518df6807b06bc0d8863f241100ee27f8476800f376c45485e1035e17540d88007007600b42268e13007a385c28684e9089a384c2ea85df1c4a1e8c70f857f0ad2299201ecddb036206bc003803b005a1134709803d089e385431d863f1152196c1ef83d30e56124c04c82b71bfe1b9432c84e308b6228c4558857238a205434f8dcf24f2122c7108e0f0d3a090c13488eb1c011a7e0d781b1099226fc067813721f9122e0318251012902662278e15089a384c249803d0c7e1a6c2648dcf00c61a74121826f04ca383c700848b0132202c7108857238a23aa245c24b012900ee6ed81eb1bfe00ec1e983df056e18f40f688a90cb6122c1218c3509221a6437284e30d3e385c8e1948d098e38546e78063180e048c40580928d3f12440f58dff098612f47098e150cb2301c451845a89172f646e7869f0916385234fc8a90cb6243c24884990d3e1cac70b490f97b2373c6ed81eb1bfe00ec60388a324e2384c48792471c2e387c2649232980f07b4700806f0cfe07ac6ff81af035a215c8e292a524b2120c6fb8e210b1606641ba834d1c1e09149304bd99bb607ac6ff803b03da38041e983df056e22a4043824700c226545ec80d9019e12444d2892b0a7204e48e184b923ba3852003c007048622a44e1c65b0147270c34e4007a522384c01788a90cb617841ef83d30baa028c38e86a9000e373c0248047056e37fc6f786e50cb215ac271850d08be1324455869f0ffa09cc99d8e0e800f028c454865b0032006c35486450e3a4a44709802f1bb612ac60388551c2a001c993c063095620344059141238a498c92c8e1f0e863882603c0871c26376c2ea85df1c2e470c27493270dca37bc02c8581040e15ac6035327895600bc0298dff121e22ac40a800681474a4470980a31b9e12ac01788a91bb6001c406914124c646a670f87a31c49028e9488e131152196c6ed83df07a617542ef8049008e0adc6f785810ad64c9c39584c9235238741ef83d91c020b9ca448de705962f7c61380a3019e2bca993d2911c26011c6f7856b0bbe17542c080491bb6385c8e184e9180e37fc6f783df07a60f641ee81b1035a028c135827305ce383c1a0810f062a379c08f8afaa52322a46ed83df07a6015c15b8c350096373c32d849108ca130c25c8e171c2a4cfc9488e1c986b196c71287290d352f6632d869f13871ca471248a987be0f4c15e89c31c36376c4548e130096373c5ec84910942526a5ecc04b1b9e01546f780571bfe0a7c01785db0bbe4c9c121825504a2091c5ec8e191c1e3804936915f1c4216946fb92750b22318c0aa83a918694c9e9bf81fe97b3012c6e780571bfe01542ea85df08d2160c5ec825524663862454cddb1c36270c017865111520a7c6ff804900a6373c6f784ab264e22ac40a80cf000e0244121806300c2017c70a8e011bee454c0c69274915317542f084550a26376c70d84ed13860f4c1ef82bd1152014c6f784550baa177ca4848a98baa178422a85131bb6386c27689c3005e0f4c1ef82bd292a01640d38dcf1bfe13b43288e0f04a207fc42988a908b6124424b949ba2ca3852a4acdff008e37bca4a83150352383aa4ac3d307ba5252a4cc05f011d525e2488000a92b30c40d48340a92316042b58c50a3bb19fc8ee548b82220baaa44c1b1035a522a8bfc1b1035a04624e1c3d307be0af42f081af0baa06c470d8ddb138637fc14f917f0a2611344e2802ca2ff37fc14f81af0362524427584ed1c2e384c226802d03da18dc7008477098a130c6e78279048e26524e1cddb1c36) (q (ReplayFast.packedGroup 6 0x19542c78b208cab38dc01d84af1c2d03b632780070132386c07683d900ea0f7c03882e50caa3802327ce1b295643e434f864f102602c43fe844f292206a413b47fd9c361a7c3fe4813a956386c34f80770ffb38dc240464f9c3652ac32791ed036203a4370869a8d3f06c415a80e8890337fc70980430901195670e80711bce0b2c04e8bdc8c9f06c407484e98db603aa267c07b021d127601191e281db196c24e40a39c36028c32d80ed1c3a193c24ec71d0d35120604c8e1b036203ac07484e3052e0ad46ff86590d3d03b670d87fd0c9e133c70b84e90caa385424e8063013206c433b934f23a612046ed811b024222bc87c80e91bce45048b98e13056a03b46ff47fd80621ff46ed469f88b644dc8e0464f899e385c70d84e90caa385424e80a3010e0264266864f018e376c018934f17b23874710871d253a3892327ce1b09d2195470a849d00c602640d887fd0a1203c48f68297056a046c6ff8093101a45cc8e0862923a5133e70d84e90caa385424e80630146196c04c81b10e56193c70984cf006e385403185db0bbe001c063809317b2202c9938e2110ae4714475869d1c0208d403f86738b461e12327c4c30c9d12762488497093a1a7a32ac4e91c36195425884ab1c2e241c70946558caa01f46f383d9089e13a4a4883df05ca380403080a30132386c3398ddb268a204a339c65507b2113c274949107be01f41728e0100c2028c70d80990ffa025440588570ce6204e93b8e1c8cab113c27494911c02018405180991c3606bc0d88007005a1ff494281eb1c2637fc32c84ab012a20348a0917326a247042718e0489d3004c00380511c2612ac0098007009a37bc0278dff00a2384c05180991c3613a449593291c1d13a64098e150026001c01780a30132386c32a8e011c2e217c70e934709d2379a42fc0190036196c42f48138026001c0268def009e37fc0288e13005e006400d8e1b0146196c04c80631026383c495885f1c0238746ec88e11bcd24ae13489c29027204c429d23510a522d609691e890bf1aa438e86450d52006400d83d30baa1bfc9168c349027196499d46558cb61cac25e869a814722d40518e188c9707ac027802c899f140ca5480f102360a5c15a91d91bfd028e05184cf0026014402680991c2637bc2748de700ba48ea274c12d035a47a2267c4e9099e113c05180991c365244325885f0caa24ac4098092925706bc0d8805b00c200b40f58dfc8cab028c274864b10be133c2279491010e02640f982791256024c02e865490bf386c0d8811b01d2217c89b8dec8cab1954049492b9c36204e40691411bd919560d781b100b601840168de5025a24aa325c4cf089e524427480a3013206c407891ed052e046c325857710a6204c049806100ba04b46f2464b9c3606c407882b51bfd13a605187fd1c35133e0518e1b099e1aa404c8e1b0362385403186710c961ff4049880d102645048b988ef10be37b40788051009a13a47098def0d2219543848e1f0f46529a6f6c4e30a06142470b91bf1c25217e04c8e1b052e0ad42bb8dfe8ffb06c442f464b80c6386c0d8811b0c9600bc01b80eb0a12384a325c11b0132386c0d8864b01d652a407484e30a12385c14b82b51c2646fc6ff88ab0ffa15da325c11b0ce202640278dff1c0e014470984e90ce2138c941845a899f028c0438e1b0c96046c70a8e1d00c6133c0178e08899f38740d880eb295203a42848e17099e1b6c6f64e098ce2026470d804f09d237fc9248e170a06381e07782970aee4c244254e05852e03c2325c0a30132386c0d8864b10bf00bc01b80351c2637fc28482b501e1028e051885f1c2930d62ed83d907ba177c3a787a30f9d217e70c885f0062376a42fc4a30ce2031c04c91d28c974af470a8e191c3a19bc8e944b38efe16aa051c4b3000e020c05183d900fa0f7c17280991c36192c42f8e00920f12dc327485f9c3a30d4003805b018e19cc42f8813012622d625a8e188ce719e411582cb1bcd028e1ec800700fa0f7c04182e500b6026470d84b30c96028c70e8e131c02379c70c8ddb095a4d12051c4b70145192e35487210e0512ce1ec800700fa0f7c04182e50102008404c8e1b1c02379c70c8ddb1bee385c339803109664d1c9558e1d101a202c40986a92282215c47789072462384c71088d51c3e192c34887090e021f0471240a389fe45d204cce1b0486028c45a92911c0a35f40038083013222d2702ce1904aa37fa45acb0b1b9d02660518df904864af470a8e19013209543388dff090235f445a80c71bb6205401880909bf3386412b8e0e9afb013c6be4ddf8cb6475a051c65b0486028a6e8ce011bfe091c6e7400b801605e26e6cddf1baa37341268dd09bdb1c3c6bc4de98efe0e326efcddf1c5e093c7024ddf84ae092c7064d7d8cce0ad410d4b0b834206948e894ab0352090c2ed85df1afa2c2c26384c10b46377c70a8df7036206bc03a81ed005a163c53e4ddf8bb6177c2d181a907b20f741c18df71bbe0d4c70a858f013e06bc0d88a1f144600b26efc5df0baa16040d781b11bda38246ef8e069617090c0d494ab1afa37cc92e80b100e201dc7008df70bb6177c2d181a907ba0f641c183df06a60b9470a8de70b1e38fc5854d7d9bd235f492e80750266001a6bece051afa37ce099809b000d37a66f98df9035e176c2ea85df0362) (ReplayFast.packedGroup 6 0x56766378da107f21b5c70f85fd1b82566e3b287b4ab330e64ac9901aa6771b648d283e92675565e06295958bde06e2ac9c7d51b69550616a95412b231b9c3b4945cab1f10840ef558d8ede5502ac5c0510b0156262e187baab0f16242d35585831612142d34e1587aa0f6c70a5583a45238da9cace37272a070aac0d35b2aff17442ee8512aafb0294a85557b83e60d1aabcc3ff2a5955de0d08b2103bd53de0f894f6aaeb0a2421186fb29c955ce1ff92b8aae31bec079556f97de385c5aa5161a84645849bf556d8b9e4fb2ab5d2a3111d55a614683e0a9d3438c43894e91111532630594c8aacf539c094556583064b2aab1c071016155861cc901aaa43548465b555f87ee0f841a0820f23cd44268848844aabb05f49ee555b8a961cdaaacc1710c12555e21590e5a1ca070aaa0c88310e2088c1cb9540aaab0bc444442c7878e0b1c1b05553881a0712aa8c1af05fe43daa85c10d2a15553e107815f068d55360f98340aa9703f420693beaa3737dc0c2951b0479552603d81129f5b3eb4aa3c86b107155161cc8d26aa8703d4590552f874654baaa0d3c5078e0b32a9fcdd91b1954f66ec8d1eaa77376464e5539841e47baa67c785299e46daa9bc0af09a554d680a8fd9058e2222a99c46128d554c64388832a9f34aaca7c552f87322fbaa96d107086154ae2fc94a8a8231a64a085375a1c64dd2a94c4610a1d52ee37d94baaa4f47a488155258d520ae2a91c3f707b60cac15b552181fa2f42a8fcc2b2a2630f2a8ec24122a2546e03d8b20aa334c3c8a8807f039d545e68f8c9d2a263022a8ac27f07c1544e11183971fb154461cc8b92aa1f0f6c1e883df25f5529e26894a709a554361ed83d10685542e085802caa130564016550789fe1342a82d4e507b60f44a80550386021d3aa80c343068a014c10d54ff87fe10c2a7ec9d113a61912553caa715521912a7dc431112e44140d954f985120fdc89382eb26660ae403d949d040a083c99054f785fe00b2a7ac211057153ce30b8183039d53c637e8423035a185c87f94eea9db185ca7654ef87ee43dc88c83010c8953b60cd81cea9d72a14322534f8bf211849a7857ea9d30b341ac81bea9cf201444e54e585ce535c17554e389b6137414a54e180a2135297dd11925f60f82a6fc40307fe2e4a995c04f26551ff608a94b90ff9534620094d0a9bb0ffc9d554dba3b61342a6cc07b24d9535e03d9274a9ab441c21954d384fe0afaa68c3ff18fd533e24e86450052044aa66c1a31641532e18083e0a99303f40e254c79bb23652a62c6330f09530e9928348a9830f8488c828d0c8952261fb9488a97f01fc8a854b9a972328aa5ecdd9181152ee07981dea97303f45de54b7a08a3c6409081a91d0d52d6028847aa967153c82254b180e22c82a57c4d5099601dc8a954ad9812482c9e854ab8a9e482c82254a988c2142aa53c4630a9d526605e8294a923302468f8c9d044608ec7f354898572520e19383e0a8bb185c21287d2a84b1dec3225411846202bc13d53f38ab215fa9e5c28d26954efe30481c4a77b100c0e253ab885e4ea644b93a5a20a37629c7c6fd26954e2e20e83e0a7070a3435a537188020ffc65c888f1a714b7e34c92dea6d70e3c219535182e218240e1534f8bba142a9a2c46102c6161299dcdd91b414ca637382cea64f11842c2532587b60afa98dc32b057d4c5e0f982a4a617034c153530985a621c444a52f985fa4c2a96fc0af257b081413e52ab87ee084494ec28905714a4637c8644867706c419d5285881e4ef2941c40b275124463ce8910a37f17f48df481384c6204a42dc06710b52f662508bd8a4c7103c9f942018cae080292ec65f2911492620f942485db0274176523b8066526291cc5fd28b9438630590e0a46b0fdc9e5523180da4c92353c7a10d4d1d063cf874085f707a417d428783ce0a1a916c3ef1cc538de3058e369c5b102c716521f80de4e0a097c071025d484e2559262a10f19849b849c38f1e421a475c66713850cbe19788ea91c319a447051e3889e52428edc0572635475e138938aa3a7131c96f51d180ae484a8dfc4ff09ee476c3d951378822438c86e860b1c6e070c3b481690b4944862f4851f0c354476a0882a09cc717c4a414e3f8be210bc88394829c7b45d487c82b69c6f10443dd4e3387f2058c3b283449c5f08c49064e2d8c0e4e92715c60f243d38a62fa853b0c4d38961f3842a9c3f17bca284e178c16438c86e81c306ae1eea6ecc5f11bb1385617f8dee9c1b0714731812891e302d401c88f09c13102c8904e07a3321eea702c41b271d37f630b84250f9d37de0c2841d070537ce1ed83cf040a0ae26f7c2e705d602dc9df4ded87ee4ec41a14de58be20344093881b103a438c45b93ab0389376e37191a49bb303440dc4c3588461bec3e64b21884a44724e1c04f056a087a495c4f90a0a178a1b3c12d24710d961b383c106c9241e0e58423022923ae09f936c91c3015497c485f8086196422e481380ea4daa3fece511e1e093c781469f9e023c0c1238e508c9706bc0d8864a8cab1aa437f420186360802076c01322c9028e05180ed1b9d193e1db82748903120471e84a51c65120624984991c6903b66f994ab1c3603b4248864f000e47b434f85090901193e04f80ed9c36176c2ef864f000e031c03b80730b4603b470c8e151bee)))) (q (q (ReplayFast.packedGroup 6 0xfe421183db0602539437e864528c21b743da5317a20a547c1f48dd910d20fe4ad58c550eca033c98b54f38296058c0db81b30bde033c63252cb8c2e53cc59090ff2595565e1fc84232232185c87f9460a95721a488283f918da5474067951f0eca058c98b4f1b9c2a0efc78d959707ee376cad3811b2955565e1fb8e15077e3c6c6ed811b29e2153c905900ea6e30fa46d09371275553c61f48d3729ba367a8e1c6cd0dbe191278dc28907ee046c78d952f22064f3c6f981f106021b8c36687a30dbe1914aa7802901d53c6e1f487e90846554414483f7023610cc707889703be43dc88c910506023764acb94f11e3637cc37186cd0dbe470aa78c61707ee108c88c95510eca058c2fd954f068e43fca85821129e24fda78dc3e90866225c8828dd91136218c144811b2b36302453694c70d1a17bc0dc81b7018a052cad08f1b03bd56861fb95a09e431e8c15f4f1b83e6083c196936104be542c08e8f210ade3c6aacdc28907ee4444371832d271e0afc06281b90bde2a6ca30559787ee0a5c6cf914922221d9419694299b7e565c15f514b818a06e21dfce1522965344a14959b071e242c44b910523720efc6378e1f1b81566ea6883e92a5a46e480d83992a8330f470f8d2caa3b31b470f8dbea8531fa4a1483bfa9a20e3c485889b103e225c88283b507d2547465b8be12a7630ac0678e1f036632ac0a594cf192614a41df551da9a20e3c4858897220a5474a8fc5fd0bf656aaa8ec3e929a20e3c485889710d2441444a83b507f25504a8f8c3d019e387ca02951d1a59547ea68811b2a3e077aaa0c3f917b6033c1408e1f054e547460b551f90e2088c0d18b2101ea5502a8ec6b72b3550a6a6883e90862225c8828869285254ec2fe9554a853547ca6883e908622264400889b1006225c88288952a3a0e6461e8e1f28a20a0469685c5285154763f4811b1c22077c30b84252b6a5464a8e8c3d1c3e0a04a148d2caaab0fe461580cf1c3e06cc655814b0eca4c5e3da83470d6e4c5aa8ec3f92aa950a6a148888aa335474a8c945caaab3f64aaa827704ea1a040d281a1068e3df43a8835d0f3555567ec8e0f1c22046c10595b91d9a03a490780b91e0e0f841629554ab733f6470880cf2b7240441388e75023a048c783871903921b9c7be83592a6956e6340868b04f656de0578c4cab6b32dc63682811c3e2224a148dbeaa3f53441f48431112e441444a83f92a5e384411d8fd92922547c0678e1f28a206cc766814b2b6a1d941a38d7d0bca1ed2adaccab044634b2a67c765264d52465f08bdb0502387c4448c1728530bc4719514b9c2a0fdc8a58d390fd2376c1cc83e91b42504e9d48432a2970fdca14838f076a452c6ed94d107d210ac44b91051bb252428a5d429071e10cc44d8863112e441444a888310e2534408d83e903be37641da838f07ee504c604953b2a7a452c111868d04ba096c0f994cf037206cc2f285ef0296531c3b283490b060bc42ab93c52b631dcc6cc54cf818a047415b827f0599504e2128617035a0ed42fe91110dc643fc3b2833529120aec13f80c501ce06e4a6785ef01ea32ac6969413182d433606890ccab5b0e64a96953cab4f0e6469b5429823650a40ef55a1857e567e3d18346a85353441f48431112e4414a1482052b3e0fa4a9fc431112e4414a9f559f87ee444437187652b3e0afc06295170371567e1ed8341029606dca8bc5ef1b4d50a61f494d10862225c8828dd9112a50a411d9516a85354bc30b81ad07d217f488890ff0eca50a406281b90bde32ac6968c172b3b088c11d8fd8a8531b8c70883f729a20af415d827f041e2224a6794291a4d533e21294f3164205f48f35429a85252ee0e48fd906b23df270ac11b1c2a0bf41d4959f2b6255aca5d8c6f07f256a406780ef03be06147178c2107463b3270ace15071e533cad095a71a7231bc1ff83e91c7e3894883959cab4f56841c787d52ae2537cad655a187ee0a2436c93330572031419a87b50bca0fa40dc910726d5533e70a838f29a2533c4858897220a5684ad654cf9c2a53441c783f72b26569cac9811b299e077aad8d59f1c2a0bf4ad883f91c66569408d81df083e06b40c280f307c22c8437b9498ab63567c70a82fd02360fdc36c95a90f5e56c4ad9c75d0ec65662acfce1505fa0fa4acf956b1c661f546378dc11c3e441444b84310866100c1d18bd3184208c46fb556b823655aaacfc2fd2b3e38cc3ea95a5997231bc6e085ef21a9567e1f482fd02360fdc71987d51972370420085ef0862225c8828dd9036e36840a5911106821d743b182052b33077c99dc1ad1bee10741f0828d093a08f270acd272b320ffc70a933b07f256a4a5d8c6f1b4255d61cc952787d238faa5dc11b29754f7e057854aa6770ffc08d83f727be4cec1cc95a4a7bf0a24ab886fb2aea4f7ca9393f69c2b0ffcacc83e9073210bc44b91051bb2567c08d83f71c1e077c21090f722320c043ea86d9155e368495591172522039c70a55b187f2081436c91f11be656be0af8340ab5b242c1fc91b92b52225c88295ab87d2531c6ec8e1f18a956a636b91a4ab4f4cecad2c3e92571533e1fb811b035a10940798dfd22321bdc36c87af0eba1d8ca675599a9a2566469c83f90faa0fa48dc84311a5a225c2f7910528a254f461e86db2349568e1f48dd8ab430fa46ec959f8faa) (q (ReplayFast.packedGroup 6 0x1b5c2fe87b50eca0fa42028431112e21a4882889521ba438ca7995410d86555471690d529922d946328c67030e16f4adb81aa86cb03ec1f483bf06ca0bf4202879d0862225444b910507f21b5c2fe87b50ec65244a7983410436476c1d18049009e143c73a8ecd0a6e02340678c4c86cb0fe436b85fd0f6a1d94202952f2ae6225c882886907d2303caa0959d2aa904f680b8569201503ee1fc83bf0f6e1b041c783b5075203ec3f48ddb086653c444b889b1132441440188012b8a4f043a887af0d6e482c9e883e9297903ee36083f9077e046c36c958d01f60a2499982b9009e47b4193958f21ed03ee36c83a9076a0e3c1fc8405229610cc44a88971136226487190dd11064414431880107d254f4a5e953b1c5a1dbc11195c129924f143dc836501f60bc40f4813d05f21bc43798175105a56941a487510f361a1c4738dd914d556961c783f903e60cd412c87b5023a17eca7d558d8db21b041d483bf22220cd43b2838f0866225c882889521ba10141f482bb018a53ee0dc86c38b8617bc3dd876f1a591b061df86c107f21edc3f48ddb0d86058c0a583e9080a10c4a7d8897220a17bca6354fb880a5692a7cc7ff112d4cee76f811d1e311b0608d94f90db21b0c0a583bf080a53ec1df86c32b1a0bf436c814b07f256b499d86c1035a06146fb841d03da0f841469369004601eca3081cf0b9e1ed299dc4050866225444b90e3220a0fa417e83f92a765324ad9875d0ec64cec6ec8bb4ab670fe43da85e5036d56b61df86c32b1a0bf41fc811b2b664442accc0c50365563636c814b080a452ca7dd5b5018a0fa4a7d514baa5e058c0a584050866225444b90dd220a0fa48a5876f0f7655ae2e181b6a29734b42f781b68d875634ab583f92b1a0bf41a08205068a1d8c3ae811b2b311b061d1840517c22d5460483e922965322315c6c30c561b02ac6d58d05120fe41df84052b8608141a382b90f461b8c80d83e92b59570eac683bf0f6e046ca9794f92b8557161f4953ca7830fa49e094bca9f34a8c14483f90db24aac15c933303d6083c0ef842121ee0c04196911129f203ac0149290ab1b0fe41df87b72b1a08141a095cb0fd210141fc8ddb2b9e5724ae255cf98fe347c1f48dd92b5a573688391c6ab8b0e64ae2540f8ede503aae5c6d91be557261fc820506820bc406293250dc657240688d1eab930e642198897220a57241f4953aab9310cc44a840507d2220c86e879d11121dbcae3c2c70f714eae1f493aaab1b5634a9783bf0866225c88295c707d206e4a9e85ef22221d9469655c7aa5e57162198897220a225486e840507d21dbcac4d58903715636a9783bf0f6e5634ae1c7e920355636a9780c50db24c946938ca3086607cc44d88632b1a0474607822304b1563644a84052b1a303aae0c897220a2254202958d297956fe363934aab7b058c1a355bb9066387aaa6c0cf112a225c444910510d20bc4a79954d054156e63b486e70f7d4c961fb9325068156d610282baaaf30fa4abc8dd8ab571bf4a7755a5aa5a06daad0c6db0575566e2918d98aae710cc218839907ce30f2a98c27f0541547e2ee85a2a9d3045478354bb81fa3c6278dd0e301fa3856a7485c903890efe08d8e15077e0bf41d48f1b08360fe4719951f2ad652ec6378dcb1b820fa40678e1f254620e41f0886b04fe0a9c35b86bb234a3682a5dc3a905fa0fe408d94baaa3f0efc1d482fd1c2a3c6c1fc811b0fd252ee0ef9149883606b40c28df707c20b5c5904f1b877e0ea417e8e151c664524ad2811b1e360bf41fc81df083e06b407983e10d621c0a8a4ce15077e3c6c1fc8ddb229232e46d094ad87d210049b8d52d1bb1452678d811b2292077a8a5d2671bb145261f4841f07f20ea417e81ad030a37dc0798dfd0c2e44641f08b2104421b9c358827f261a50a410292350bca0d04a30814b13da06dc2009531059d3c6e08d87e903be107c1d482fd07f2046c0d681851bee0f8459080bd2a910efe70a83bf1e360e3c8a591b9229256848a5842323720fe41c79371295a1ecc3d886b70ec60ca405183e10522566c37254ad8bfa52eca8f5429a1fe468a9b8c3e91a6e55cca8e51499c2a0efc78d83f92296376c1c7811b22924a8c9b8514b876a452c1c784331136200c44b91050fd20fe41f48dd92a3e50a4acd95ab0eca1ed435b94acab370e3c2198897220a547c1f488690236077ca79842307f20ed40d68617223243fcacd83e104fe0a441fc94610f6a0d2435b81f305463172a14c3e929e60ed41c7951d29e2307ca678d830d46023434781a91cf9452e3f4914988460a241c784331136200c44b910502360fa48a481df1bb20a241fc83b5035a43dc1948327222252b435b87b5057e17948a5514987d20a5c1fc838f29e245248888765066a50a278dd5451c2a0efc78d95b4ab4334e46378dc107fe0fa4ad055b5a276406aad0c42b220e387a89dd5452275565e1058340a9770fa441c910510d6225c21883c307fe347c61e930b8d764c2a965c20b068d44ee2198897220a22541fc87e90846046c951911907d2547ca7993171c22077cad0913b1c660f841a0954104fe0a3c10583ff2596222416b94baa277185c87f83f90846446418095970d9644eaacbc3db07f21ed49c79596ab43185c87f8433112e44141f494f307f2108c88c959b07c20d141489460ab37) (ReplayFast.packedGroup 6 0x8dc6f38aa90d1a3862097c12f1359133e19d828907ee10542218f2303a61f643f1811b099e37341808df91c3a49d400e80232ba222a499982b901d60cb48884e1da78647fc07a91bb1c3a4fae87092b38ede349a8ddc39b1a4d3c8e1fb820f279a553a6fcc2891bf253926e6c289224e37346fc93c321be38769f58dca9bf30fdc34e92f329e937366e690df07362e4a6e6c39b1a71133eaa8828907ee046c1f080a3018e1adca4e82b901ce07ac2678e011b9d26b634e8dcc899f4f04097c0a30d6e17540d8828905ca04bc038946500590cee0e9833b0fb20fdc1b2c41908850cfe1fb87630dbe1eba19dc3f702360cec4c5898d16ea2f4c5aa833f17a21bbc1b28b9305fa104c7198bc50d1a133c11e9555003a004c888834301d62ed4108936101a21a7477b813c899f0bf4a5892b3031205fc70e94aa86cb2d545ba834d044608ecad6433f96aa0fdc08d87e30db256a422183d708260ae415e8b93041e03ac791801d04710cee4d6833f06762f84610955f183d0cee4d6833f07ee0d9421d957305fa133c65c8aad155e372c07e868d0676524411e955500f60d0ca5e8df886770bf41fb811b29624acc0cd81a1237606240bf834106760d12267c2fd07ee046c20895210442578c07e94c9099e211443a9514abc707b417e83f7023627b465b868d047a555400e801322220d0c0758c9d04220344ac1c69d1da955563b183f728c21a7470c9568aa43182c20882fd070a52c4788c76902d2560a1b2cddb08860ff42098c7f1a72347c69b80fd299203442919108867f0fdc08d87e30db246e4ad484430f5e0f5c1fe841305720af463f8d39041e0cfc9b080fd299247bc77d88491e220d9478449ad869a1024a908be1184253243058847123a55544d589ad07ee1f8c36c84430f5e50ac1eb875d0ec6174c3b787bf0dce578aa90c34d04765482ad9c7e30db21ccaa90c34d1e4656cc1cd876f20324384a90868d20225796a8c8782ab6756cc65c4de58a463792ae7c0d103693c8e1a683f702361f8c36c91a508861ebc1eb875d05720af410791ef2b9e0e6c3c18f22abc71ad432255cf8446573aaf0c6e7284542263b79088abbf49ec00e9150abbb06842d355db8f0657663b7905ca453104430592292845240635b8900abaf0d1c32d81a504f957563b68d32a7872f445c9868d278547d62ef85db0b450da63dc91f506d1574e24a8e9aaba3004c00e83f704220ae415b86e101d5437e20890dea9630bf41c1407380e652c2ae7d4b91e05572e268854aa6774cec74344e989d20adaae4c1a104e957163c287c3278d56ae7288eb902463c32a8ad5150599380634e83f72b5537e67288e011e0d373e6fc8dce9e4732e43b794b91e45570e7288e47023e39ea700c2571e1d0cee108811b0676570c7008f03295603f44c655c3849639441658e8086770cec08755c19e0e3bfc1a98f02ab6f1dbc87055b3844656b61cd8fd89ce7074c08a46c38d8639caad5c2110cba0d0a6f5cdeb1bae04746f1530d847e4c3459055a582960d02acec68b0e3155ceab98c7eab33021c0d548f18ada23c2ac6c609082238b40b89228aae734dc5c98d392abf1034955555597c2307c5f78b551842101c955554d881e4f5aa8cc6330d3953ce19583e0a9e31b9c3e85317a62e3542a5ec2110d39379e08d888f2aa206c405180c7005a1adc073949c899f06c42678de6a377383c8dd8f06a9570fdc1f0955f02be479a8ddc3e100f246ea86fc28905ca449c07a86e721be4dfaa48c07504794f0603a9274a72744140da5317885203ea955c6ef2992437e86f9422a297108cad54d139a6e1a2c689513b884243da735c6d52555242e0ca838691cf1b9c169487780fe169a361ce6b04923aba343c14b2b3117b630b84252a31159e3bf87d289cb1bbc43b43bf85120fe436c87b5066a0ae21b2c79d1a5a347c5c985ed0ace139430585cc81f703ec1f483bf080a0d941c783a91216225444b90dd220a1a1cae2876f0f76170c6ec945118a91a1e07d83bf080a0d941c7890b112e441444a90dd07521edc34387e923721b0a343c5fd080a242c44b9105112a43741fc86d70f6a1d94361436581f60efc202836507d21a1a1b2c0fb07d20efc20283650862225c88288e707f21edc3ce811b29e644ec17e841b068a1d743b187e9234a4a8c36583e104fe5534a7e513b877e03ec1f48365080a10c444b9105112a4374473913b237253ec626c0cf18b9239e1f4840511ce17f434348e787d2101421888e7112a225c87190dd220a21a4a5582fd1c665554a6486ef0d821ee40c2841d2725239e1f484050862225ca5584050862225c4349105112a4374aaa86ef24c61ee42e190d50ede30f21b2c0fb077e0d9447383e9080a1a1e2188687112d239e1f483f9080a17f436b87b50eca10c444a889721ba4414361841b05fa10141fc8431112e441444a90dd0dae17f43da87650f3a239c7178231030a0e143608a6b8ed238da473c3f905fa10c444b910529e60d0420d86d70bfa1ed43b1821b23b6013c91c85e107c209fcaa68c5c8d871b0ca288c5c86cb03ec1f483bf080a10c444b83650d0f44141f494f3262d0d9607d83e9077e101421883f90bfa1b5c3da876506ca1a1c17e85fd112e21a4882889521c60fe4a7995550682532436081851bee098c0d546c196ca387c5e2468787f2))) (q (ReplayFast.packedGroup 6 0x74c07d841507f2372c2fe87b50ea257e4a90860b2c6a033c6368c3d10362f6ab1ac0cf2add57e61fc812f03a603ec20a96352bf23b32b1ac3f90bfa1ed43b19609025e58c40e980fb082a55bcaa095f92c6a560e12b9582ac6b04bc0e980fb082a0fe472386c107b658eaafcc11b2bf2004c0af937707b647a4afb4dcbac1204bc07d811b01de570c76b8ecd2ade0fbc1a888331b961aec5da963d1a3d58261fc87650bf61ed2360c12f01f61b04b1a812b01ea145cb04556f987a0e6c5ed554197de2d5460b92838816385cadd42a587de0d44419883910d60a9c15283c304a255ba40dc68d25051b0640d881d220a1b04aa0963d8822385ab1dc1a52c5158e61fc80fb2c6f10542215635824a206c40e90e3220a1b049bfc41126fd58ce9058db2ac6303ec923c41507f21f8c923562f89921542b16c5f90a2617742c3562b9b6614a46bb5629ac1a01241a0562787fe10aab12c6610cba0d1ab11c6e701ea0ba2b10c6390f09587e2ab961d88c24552b0dc89f0f7958660f781ed05cd585e610939516a9585630987d2ac27404c7d9829f1d99584617582e700f647a2b07c2551ce9064e0888192ac1b0d04a78821aac1701c48f4560985ca57dc03a95aaac0f36d4b01cd272bc22ef26e5cd371b9657845e855fbabf6580ab02c5570bf211842bf56018f160d82af0d0dd2bc21e7420490e321ba4dfcafe80f52c022222b01c41507e2483cacb82eaac0309fc17555ffabf657e2afec40b0c1638dc1ad81c2abf701340278346ab2f0f6c14780e9009a565aafcd20f01d2007414795f7a4ea0b928bec5f922f9570e06780d118a956aeae195ab023a0484769544583e65112afac5fd234a1b2c55355f1a20a514207dc0fb07664c5aaf7c55f0bc5569686b957b87ce10c2a80c22107054ca61109328a6ef53c49bb8340a72b182c20890e321ba4e52a78c3410cd60d129c5c2fd2715139607e84e5299150de1a186672a010f2e13b827d06cb01d48a8424181fa438207dc3f9048204bc1b280fb286e0fbc06782812af6569417895ef0f6a1adc153886d10d64344a2885c529e210041e555ef8502033c1f7811b0bca17f486a80ef1bba53c2a1bc365286d453e2fe914e81f70d9407d514f8dae1ed21b2c3f9048257c465183650fb2453c1f780cf050255ecad282f105fa2aa4444879d0b8a372ca28883910d6501435b86bb0f6a17f46d0514f86ca57c4651812f18da1f64637955f229d44a676687971db50d9609795f119460fe412091b90f5e1ec435b85e50bfa57bc6368c5522520d94637512981a244a2af9d0dd1c6d57c61fc82410fc646e43d795a90d6e328cae895ef87de033c14083512bdb551c15355eb84420e12965c15f259557a6057869904f550062028430844f089c1129400aaf70fbc4198867036655ec15055a587de0d0c1a281f302965692ae3c40721ba220cae38888abcf1da43dc55a5ab4a06caabdc14b2af5578e028920eabbf18540e754f185e20bf444484071a1503ee07d8c88a86f04bc07d8c468483090498b490b85fa242a8ddd1bb05413c6e30a8195039d09060e982409553101c2078d38848357446518241177a1f6420c82810eca0fc407e82d310ce20cc1f780cf06a20a9c1a7c6b723490b4e20690e310e2071416985ff29e10906ae88ca305021d941f8812f2aaa09041a782fd08262aa45e986c117a220cc37790dd10e20b3c3dc8221286d2aa607e828107de033c5548dcb1b8217bc70f88e9106620e4438886b05a61c341534aa9a9922104882955f2a390d3eaaa834f17a61b045e88b9310664374554434f85020fbc78d88331c3e5474aaf8dc084831f8cad484430826046c077955505020fbc0678ecd04820d444198871059a3c6c5e98b930f3a0d3c4444f1ba1c63c6ca648d3886a30fbc70f94c68483555407e8bd317261b043ce876f106622241a783511d963b741208ec4aba304bc62e47f18fe20252adfcf1b106556b61108274ab4b551c150559583360d02ab9c2531fc15556206840f17a5545620c9514aa43033c5b255158fba110aa7dc6f72b7d53d62e785809ca7048c72954bd8446303aa55c0cf1d71503e30b90fea8070fa42178895112e437488294fb037217bc6e051298a46103c3779128a7b710d409553cf87d25652902d205002647ba267c4cf1f764f6c73e44cf899e093c12a8fa6a78715b43cd51bb83e65692700c07100ea0b926fcc18928052abe1ed832d05712a9e6fe8617285104be0979316931b047473a412f87ee046c09783b1040a263420a828908864f3c88182b906021b7c37187a3068e0d9c93d82eb05ca00a4454498d87ee04bc1d882051bce046c70084430fb237e417e923506824f3c3ae87630f4a0f7c0f7828d03360e1c3228aa70f0227b455790ff081e1854955898c9bf304bc08d8df89e4740548098e1d8e1640426fcc3f70762380422182051c3a1b8c3d1950d068e37e48814e1d840a0fdc6f982b91bda0d04146875d0ec6069413a849d22a1380610283b107ee0f541eb841306824f3c8818ddb1bf3577c0d282749bcf1f8c36c93ad088537361fb94890572175419a87b49553101ca0749ad9d0e3f9c1238fc4899f399c1248e6c825f0ecc097433b8c761bfa097cc0f06760a241fb841508863c8c3f195510236133c17e888f0146031c35b949d057207ac108812f1c02) (q (ReplayFast.packedGroup 6 0x1d641904873854e21cc3ec8d65081a2ef26b2d4b9050220146b288410dce2ef48d385ff038921ce6da8281054e55544028873108224641f794c916aa2f4437782cf04420edc87994510b86498a879c79d1066222417882f31726104caf38384854f0a9c62e42d58ea20b526f8c0a5110b013c13a42a7994603ec67682a703a622143ea80f30dce354414083ef080220146b2889701ea10ac5908391030a349a6b2c281100a4dea442c1d32cc222141408805112e55ea442c1d31aa10a9eac182a7194521b602281aa854f074c153886d0802101cb338bf690db0e3c14083ef100a225cab84805819e4414b2c85c528a10a9e14080cf07de4c1c0e9811b110a10042038bf71aca342c6f88185164203d415381b302960c54150886d100a566409242a78502033c1f78833107221c440f886b024e049415082a70e1a021c0f995ad05a137c676681851642483c05b8ddd8026044a442c281019e0fbc212811b110a0c3c41c910510d6225c1508431062a2fdc6f88ddd29d90c3e06783ef28a206cc2e2830e9bbb0a04419964510e259946ee488585020fbc2128e111d9a59644398885112e10c45fb9665164246dc0b481851abe43cc3b98d0aaccb03d490782cd009e0114ad650f3885643cc685530783a603ec9838cd319fa33fc63b83ef080210c486a88950b864374931530783a64c1c65196610502033c1c7966928a2170c2e296591232225c7129664acd35984140838f07d620cc88288971c4a2fdc6b3879d11120bccb33c3af1a153c6e20e8f1aa60f1fa498356659aca498c6b35307a60e3224b31c39f20354c1e14096612cc6598414080cf07d651440d985c520360c3e18a830f260e0a82b31c0cf2cc537c67a18df12c89598e713901b2c8b0facb2256618802103c6b35547a80a551c731565f8e861e0ab2ec5fb0ecd2aa65548c7f081632e2b2dc6b70d764694672565987de441443487f503660c4618882a0a43f08c4867491380de244c90f5433883608c41d59659108e247471b94230ed21b9ca19565987561044305937f038603d40b49651aca23812b2bc11b2305595614d831eaca70b9c1d7965187b638baabec3db060655f4172564f912e5002b26c3031c5d592e2008e24ac93156c2ac8308ac8f0ffc7125645906620e4444886b2c81590e0249442ac830f1c18682a0ac7f05340a887faac7708dc1725639922a0872b1ac30307c158c6330821cac2f039c06f802d22b60c0c0bf93dcac070f0c15055ff9dbe48747e255fb84aa4042afcd0e321ba4e541ed916085ab07cc18f42d185aa0f0c16855298a6e54a2aebd61d0bba46d2a39d47311a157461f685ef02aa06daaddc615030e155cadd516188224582addc7690b494d462049350a63f015c98f55af906e21fc18e484382e218241b188430385565e2159101a2020c7aac1c0fb19d955c62158d5087270e4c663839d1a150e4e1c9839719a555be41a8320aa830af415c9521809e4ce2a8ec027003203aaa8bc04f009a0d02a82c7d52ae153ae2fe854ea86f4facaea8d38a7d71dbc3b98dc6a6ef57cc44a4f1f9dc23a2c08e8f1ea62f0f9c151498d9d9a263478340fba62e0ecc07d52838a9e58cc077921bab863b4a894c3f9286e1ed270bc34500a60d0a6e5cecb06a63b12626c04704e91e5617282eb0676477a097c11b0a9e58cc76940fb81f610541fc812f054b1f64221429daa2e5142097c0fb082a0fe4152812f05fa38bc118819b031a0e149498344825f36d407d83f9054a1054b1881d308860a743d18dcb0d6e028c88c87950d9604bc18094ea825f046c09780fb07f20a9420a963103a6110c14e87a32596372c70b8e332ba231349414e178d6e028c20a95fb2b2e4d1490794cb11520b923cac12f0f2a1b926e5c20d2bad1e561fc86b70146046c09780ef01f61e541ed95d10602570c354878305d60b9c2a78d2701ea372c70b8163068e09949f5921b17a1372e3b78ee28f2b49941a1820d0dc90a766da812f189a58241fc87950bfa1ed43a88dcb05e20cb4ae880fb1c2e44a43ce8411283a3ecc6d3829d053620ec70f53458052006c0744dcb87f2582407d812f0236274c6e58c5d25073b3470bcd2701f6385c894cbc51c3e0fbcb0188329c2f102c70b95bb1b4d372eacb80e903620f824e9c20b2b5d1e560978c5d023604bc07796090f2a3b3240dd5e110651e5608d80ef0f2a3b5c35d8bb51a3e4a0c6ca47959a6e2f44a8e83518816385c41942a5854a0d4407d841507f204bc17e94370f46110a360c60b0822070a1a8c11b025e03ec1fc8415054a1b0417e83512b8617f43da875d0ec6031c93280cf29f90d4608d812f01f60fe420a82a50d820bf4b1d8e332c62074c1a885fd0f6a1d743b180c71d9a391c93294fd2b06305cb0b95ba8d830bf49bb815f033603a4906838703620a3c1bc4351825e046c0778ecd023604bc07783f9054a0bf4b1d8e3303a603ec20a80c71c8e0f8413f86c107de0d4441988392c2e21ac12882a08d8303ec1fc82fd018e499488c812f13a6518489442a59b6a58e4097963103a603ec20a881b0f46313409783f9286e0f6c08d80fb2bfe3b6c76682a50dba1b049a286a30f2a3b52360c12f2ade1b04ac19540854b046c09780fb2bfe3b341fc943707b61adc1528163068e199c37286a92a090a96097956f054a1b0240dc12f2c62) (ReplayFast.packedGroup 6 0x33b45548ca307ca10c444a83e5073e349c0bdc2f3100905de0e981ad025e03ec20e83fb223205dc63b89ed197232241f48503080a225444b90dd220a4f5ca9d95d119624444acb8caa82ef074c9d487e92cc235446da812f01f605dcacc83e52a7d05de67686d90e120f94218889521ba138c1a681bd052e06141d7839f2a9a404c7be862b11e620ac0bd800502ed565e2fe81ad0c2a155c2f184db23614ea60e9812f01f60fec6ed959718ee32e46448c9d07da4ea4281559783a604bcb3083fb1bb603ecacb8cd32b3333949b8c3e926e1565eb3083fb1bb60fb4a9f8d50aafb1a64399557185e60e44acb556f8ed2169aab0d1052ba1550e88395d0a98f4414b27545baba2531aa02c1eb03da09da9f1c11b0052006c53680eb01a23b7a935d4011aa148e67318db4a41f0554ab74f1d840e039c15d4e6399461bbc6d94e0f8226073a521c04501d520163ce876f2b8d04be0978c5c8a071014187c39f085d0a9e36b87ac853b1dbc28142298ee62342097cc0f053a046c0ef812f054e03ec11488052a0a33b41cf80cf1cc60fbc2198897220a51440d985c5029a054469383ff05e60c3c0f3828314862c8407a8127024a58ac2488a830fe2018402f947494870bcc219889511060b0c0b4818703062344a3a867d22a6244c0e494cd1e3a019c1158e0f10b1244e2238912900b08a409783ef054e03ec5058431112a225c86e910528a2170c4028cc719fe1dbc9fd480587de282c2188897220a51442e180cf112a220c86e8421100a09fc1e39239073e282ca01920f148548e611082e70dce1ef46da520fa8ea0d840b4876927d638fe30a923e9487282c69c93d727f656ec6994a0b87fe101469c48858f8250f2097c29d0236077c067812f053a0a9c07d811b1c7e290c4428a0b1412483a442c3af073e2212521ca431482483e20d8231030a0ebc6fb957d28b538fe153829d025e08a471f87e8a20302bc0d54821904210ca844c1852a85398e1f7881d103e4414434889b036610c421983152c0538fe11880cf07de03ec6768a8515020e7c2198897220a06cc0a58185075e37dc59083032a1602940d54229853a3542097cc0f053a04bc1148d511a4e0ffc1f780fb1c7e3394a968e629c7f349c1ff83ef072238fc6c64229853a08a48b34ff58b8a1fd2114c5fd025e0a7415382290dae1eb4a82965f0ea203ec7fa9089071e44041ff9647112e4154676887d07de0bccb2a8804a2030fbc07d8cc71a721e74202830f1c4a41541e3829b2201422607d920f247233fc1cc9088a4730ffc06783ef072238947089013112e0c3c434887d05364472907d663198d3fd6b2f8d0b2bb2359a316c44d08a24d1491c4229825e033c14e82a7058603ec1148dfd0ed2354469383ff2ac20e3ca668e2501ea226c40f8127024a58ac2488ced019e0fbc1ff8e25112e44140d98033112a220c179880511a205341b081e70506017c04a880d10161fbc42b862d045508a614e8db51aa20fbca008895112e437488294510b864acc9fd412f853a046c0ef82a7019e08a4097811b01de031ca82841b046206141d78df7287a50440f883cf07b60c1470282e7039a0d2c37c94290f0217442d1412f823603bc0974fcf87a258427c9c6990e753d1613b964304f522164428ecc9d9f0e7c6b34e0f95061fba6f8c6091b8d08a614e811b0452077a3abc185164108a6153829d019e03ec676822908bf0e7c6a8422999da106c11882c3075e06b42fe84e3069a3b947fa81851bee3e4c1e783db060a01ac8d287b104521b74475850910b24abc7e79063228215940fe81fb08bd140e205839505e6182c71b90e12832246c07a827f110e4f8c17243238d6e0c8a14ec29d181d0c8e3a887b4853b046c1539405053a03bc0e980cf07de1f6420a80fb29da0c8c2818b8319ca33fc663881b1cc5140e06783ef0eae140c1ca953c86471104a7687d90fc60c8c5c1943319fd0c8e1188ecb069a0b0c191815502a20c6418a8edb1d921e8c8e894431dae3b3c05286511c8e018411488592282117c93584e70922154c769429d81f633b40e980cf01f6046c6f88e0f08820a72707c3951a4d219e335804f043d1d5e1ca8d388a0720cc86e90e30f3a0e545c9841122c209fcb22429d83a6046c20a80fb019e37c42fe83ef0fb253b42818d272c0e20cc433887b28a20a742e18db50fb21dbc205941920321d5c3c387a321d9140e707841507ea17f408d81a5009a39d490780e91e0e0a3c09083e1201e0cbc28187b49be31f643f1823107562214a768323062a0c646f88ec91db6137426d94430026044437f82e8864708c41914df1862a0c647648edb23a23d12191c3ef03663afc41c8837034a21ac43f82752c821e5c0f98322910b08c44428e051be2483a442c23107b60a3c71780e903422212a76c4411d994a0e08d9282a80b0a9c1fa8c0f26f71054983c3b7088543ce35b942a90e70edca8a42a7854e3172169c3f50f610a9e153811b05a6077a187c0cf061d159e20f8566861f596444b8e252c8a0c3a169c11b07ea0b4c3f195a901de570c153887299fb104c1d5844290e7046ca5c84e5822a3ae2169c0cf07de0fd415380fb10e62e0c67e8c7701fa0a042728cff0fb21064169965b10ce5012272c40d09c921ce4398ca28eaf0fd43da8751223a0a6ca0e47558eaa1d5c3174d6582aa))))) (q (q (q (ReplayFast.packedGroup 6 0xfec88891250e8e490a442d465030a0ebc4424e1d85e60ffcb13947106c136fe2c7900c9a27081caec4a6dac2e046c53681de8327009c010819294db046c0978177044a108c0d688e701e61bf46fe8d130bda29b41e78ddb27c5344e08d80fb025e05dc1128423035a239c1fd81ad08460a24b034a6d851208c470283af0bda509408583cf0412449476748e787f644623dfc02b0c570fec1f045ed84620ebc6fb4225981e08941fd812e8aef0e44a3943638cd21d9a112d617023608940ef42d18d2a1912112d64102ee04bc07d822519da0fa4168953b073e5352168c1ad084a446430b83e908021efc2188895112e220c8828dd90c5629b42fd839f05a217b468f82f306c615dc47381a9034e27b43a887b50b061b3436f85590c8927b61cf843111322004ab894450f35239e70890f52a690b461cf83e9080210c444b91051bb229b4315887d112a21c4212811b030a0ebc59082d101ea5404ad847bf954e17ec31583e90802441444b830e844b560c0d68177084a446430b964107d204bc07d87bf044a27b463f83912c4e225c88295d1222217f46df8caa844b593cb2087bf29a205dc2f681bd07d2585c097829701f610c444a8897113221c4441910510fa2004ae886e322221d44acc8d13299a03d470e8d2d05e655c419081f3029a054415c822504fe239ca2e4e1d8c2e06b42fe90ff2222109488c8dbe9a27185c0d685fd21fe44443a887d5084a44646899355015e09d40f995711a5a36fe6df91b09a2709dc68981f32ae136fe26d96032ad1344e13d9011015e344a3dfc1ad02ee109488c9641025e593c6df89ed073e10cc44b8185220a1efcae88caa9b7f06b421291190c2e0fa42008431112a225c43891052ba21b8c88885fd0faa1d4487f8185075e1efc1688dbf0f82586c1cf865d1c39593e6ed812ea83b0fb4b274e1da83a387480a47bf875e44443718ddb0ec2586c3df56558cd24abaa69c1f329a5593e90795d0ac8f444437187c1279646c2b22c0270042043aad8c425035a4464b238185164217ec55396450f691a0e37686830e314cf605f84e08aef1da43b9923f1b310d8e0b481872b620d8a112c2f30ea21da48b7879b06c223442c58577044a4cf40ba56478d9a1b7ca1256458ea21e8c3b0831f064207cc0a5964485a32c8407a82d0ac8b1f04a12828d0d6a0afc05f8a4303552a9e21281ad22322a9c3d95501878e0bc4a8082ccac87009400f8112ac83585c6a8561b8f824f2ca1242d1a8ba0b441c4561782ee04bc3ec8c0f08324c1ab03d60707c152e689294b8ac0f00ac14480f31bfa1bf43a58645061244941048025002e03ac15b530787e64c1a553c6cd154d161e2fc85e309f6161a9d0c4072741580eb2485e285a3088437382d0abcf1dfc91f55d981ce0ada0bbc1771b6957563a6855f0611571e1fd86e32a824442addc6d92b5b55043d7417782ee303a6f3c76f26ed05de6f3817722cd5666acc8cd30732331aaccc39f072a342aac4c305070954fe118841b21bd51d6179831ea8cb08c420d912682ef04bc1fd8176a8071014b0d50bb85e651d23cace871dbe048c8224369815e1a6a0bbc177025e0da488b86d90f29336e3b795d48f2b04bc0bb8369222e379c3f486e3023654fa1b4c177084206b46f3812f051203ec08d80c507c2446417887950db24a7466d8209040e42ec015946522ae0b94373929104421d1c3da85cf0bf6073c0b4940308161dbc1b45403998e342c1cf8405280551961038209084206b41449588a1771b64210828904623814181912723de542c39385fd28c91e560d68177084204bc14483e11bce03ec3f48ddb19b61b3436f88eb2b3256ec0d6842107c2046c8f7854f2c661e54028804d1f723d9484b87b1217615bc2fd95acab33108411886ff224d5626ac495992a15570e0d48278ab771bfc8ab5475872251d2ad6c31b19e95666893945b25215626086810b084206b41448209040e03ac016945b297154fe2a79633208952e614482e10c8a1b3c9a5545b860e0f829d4c63d0dfd00ae31f802b06114aae184926b804a005c0754ecf856e290c13a4de782ee04bc0e983f3082a03ec6f38ced05120fb47678f259e4a3fd4419829d2a793fd687190dd22c13c961f68b93176a102c17983950ede376441990dd11061ee41b086e70442449a767c3ed0dc6444488b929d0ea203140f98ecf053a349a767c3ed1726102c17983950ede0c7c43d888121ba4344ac44de7a8662ef23cac74726da1e5400b91ee99b74a743d787b304121d1cb2e4177981e05dc6da4aa987ca140a0bbc17719451efe1c48387046a0f6cb0b82bc82ef05dc09780fb2aaa3b3ca6490e3112a1efc55483ed2992438c44a926a8f7f5554a648847123a2104882860b01fa0fec07d811b1fea1b643f1942b0f5e33f46ed85fb0c5633946638cf52cbe1dbc1db87bf1bce110c373820726c20f5cad982bd0d3247bc66d84571e493fd6aaa92ab1b653b3e0bb811b03be05dc07d8b8307da04bc1fd8ecf0db21f8ca1587af19fa376c2fd875117262f1431582f3072a483a767c17717a21bbc08d94b9022a1c147894aa999a623ce1f484308c570fb4a2d4177981e074c09780fb02ee2aa41fd862b1a7233fc6b38ecf07d20bcc2158897220a37646d086e322221d44ab881f305760ae4062827f1fea06e2315c0fb1aa2) (q (ReplayFast.packedGroup 6 0x1ad25fed021092e40ba5fdcc1517f616b45fe4c158b7216cc60a56938c0646ba24ace7d1cee125473c56918bba174c2c1568f87f21ed2b46d5b11239381e703861aad17180c9fd56898c0610148d751aba35610cab3bc1eb2ced54e61fb82b92a720af2b43c40512215a161ed82fd29c95a0e969827aa76303ac10793b12a2d05762ad815ca3d70c048f5538b835a4e2ab40c6d92c1159fe2f588e8acfb114c31f87830b4159ee1fb820f2a9e2abc1a0567987d206e2b3bc1ef057159d69ad850ea65b1adc05148318abe4cb20bac83102e959ce0c694b0ace3149c29085bb1ad559be73d824b1fbd0d0e32e8661068559b632f8478acd716d42dd8bc2955f0fdc55756698b6a16ec5494dbd8b6a16ec6de566787f251843da56658bfa142ab31c3e92925593e0f5964e838318140e04d418b7e3502b30c0e30059057617f815ca713199c9c4532d85fe4cb2b2ec23f05d1596ea8b80eaa3d71d7c8f5565987aa47aaa60c3f7298154260269508ac9f07b413a564da20a48b2b22c66508e552d633294b4ac830f541e6834896972d2c1d18399169158ce20f877b2b1120fe41f81c2ac5b100c873562ba84a1f4aa41c33129054bae17e92eaac3707240d5561787b60f441a4560787ee084432e82b91bda0f6c0d383489fc3581c7ec8fe104ae39b2b03d6071cfa093473a5607849e092c808560383520d1a6abc5b50b76355aaffc2ff02b20522afac1870b45372e6e58eccabd701e403d94b0ab63231430d4bdf8b762f7aad7c5bb0b7e2c7aac1c07900e206aa8d4c2052351559e30d883f03892e2693881c496972d2c1cd8b889a7f16fc2dd8d3ea78b101c9e255478b762ec2a9ed567086554ee2da85bf17f954d631f8784a2c34374871828908364582a8dc01f0026059a162c40d058953ae91694d9a20e55ea44fc405113e4f5aa5cc63f0c6a1d9aa53c40508062f4a9cfc0d90d76551a986c281059d48760fa8f38a32b476ca0a90f3a43a143a04cc5d521e6026285ec5fb23621ec2705c1552b5e57421afc75928390b168718883111206fc162835e9bbb062411b83888f930e74979436b87c20dac1724577a32a0de21c9d645297219121bdc39317de2fa41c88bf682871c44822412f86f6050a044c3ff0aed00ae08d802b03be04bc12180891bfa03cc98687c88ffb4ce410e86670f5d1f261218fe70f92406c0d489ad1d0e53ac127904c8f93090c122824d1f8a53ac82647bf802a37721b9c1a9099d00ae097824301f60dcc044811b08320fcc22181d3075a068c0d4939f0ffa0a240c987c900561f3c3e685cf0bb61bf43d8942b07c21efc85e47c983260a2415c86b70dbe1b3404c83e10f7e19143a587470f9e173c3d84673802a004c088402b85120fcc20c8243005647fc17295f70f92162400f80131e4a08741f086330bbe19ca015c289048653641738e0b051207ac063911707c2199c3a5802b2489382e121811b009e47a410e801f00fa529c79285512c560f847058e7a8ffb090c08d823b0ff953ae330869ca39743fc8e54de5881a03f46f254b9893a00a408753c986120f82979c1f51f654a0e2688550a437542c381436984ee0da413a4f4f862e0c547a74373825e4f2407d83730726090c1dc901a86e74f2408d81df011246cc08d812f048603ec6fe80f3250653341b981a92a3618c4381810d22a64bcc26794a7282a48748e8962b0aa2143c90d52f38cba4bcca5c94eb0f59546e12182190d3a133aa80cecb1c8e093c76a54b98d464a1e943869ca5070224079841f025e090c94194b9079e0614a8d8df705c22c82a5cc1ad223257d29e4c3f501f604bc12190f51f8a317409781f52b054e7e1fa869d0cba196c3d751c3875a110a85ec6630e8e46c43b3414382863c963a58308908710244214d9f8bf61eca4f6c3ed13d929b60fa8bf693db17bc9cf485d8bf615fa1b6c3151f8908be0bf964c811302246da4173880a4dc2044c0fb19da367c08d81df0236367c95189ed238603ec5368289084205dc1fd83e11e4a02241dc811b0a9e5402044c2c3037a04bc08d834d030a153cb198fa120ee069c0d4836d06d63d9475590bd200204ec044867d02e621741174f259b3e04bc1ce8d509b3f470c1f981d302ee367c20a8443075a0a241f68f249b3f470c0e981771b3e52e46518523025e1bbc1f68dd90d1a4f2441c54b9a9722ed2a80d63320ed53261f6829ca973557c64e4d9fa38605dc6cf83ed1bb220cc87194c9051210547fa94b8a99332dc20794c92973074c5e85473881e5322a22c41b2bf14f8e9cd9415243a47449cb962ca387560c4f68c5d025e07d407d80cf2bfd43d69cd94150f5d3c4675f8ec906363b6a767c2f32839398e1658fe693db090c09748e787ca239c4f64ddb87ca0c82536c705110b398c82d48758722349a422c3e507ce30da1e5ce7d093e39e21c2c28107d61fd2189c66707950b3620d82310822182c7178f1107090a8e43487f506260a8a112c841108a1fd443a82f12bd60b320bbc3fb1bb504be60796170236077c5368225025e05dcb0b95051109239e1108e1c910b03ec08d88851aa20a2421181ad0f7e566447383fb07c243d43e08ecf0a9e58cc1f48433201e410c44b94cd034644141708f832a7a0d747ef50f5835a0a2421183fb07c251749fb91270e96042ca5c8309002e03ac8e191169d9f) (ReplayFast.packedGroup 6 0x5cbc36c8d9f2971383eb9681770c5929f61fd87b28967184c2278453096528661cc8432935346cc53e44b3831a12ca439c21b08521864227844d10e6077cb9a861b2db216ecb8c912f14a921ce0e88dfd1c1e061c0c29534887b06b4a07421b8436075c8ee821b929221ccb9d973d12fe00a40118111087a08f44f389a901fa3c0c10d82232a2a0eb450c443d8fba106437d8c352e4a0ba493683d12a29086e011823d0c6a006c1f9843d04363c0478382451e055cf68b8973b83a628eab9bd10528b121ce43997370d325ce6057864c9c1f008c0148617084a54147075737890228c2439c3f510e55726ae48382ae6b18144bf573381fa25fab98c44f08a657d2b97c3fb0db21eba9ddc3fb27755cb629f91cf8bfa473ab95c6350c7e1d9cb94c5fb2e4f1f8c36c942aae4b1bec17557238db24a72b90c7e323715c7e1fc8344ae3b1fa4015571b85e60e54421c77310855c6622684532e2f17ec2c057159be648d2b82ca4b01b226fab81c1692add5b5e34084d0aba7148430d543f82d243228eec481146244be227844d0a8a5c1230ec61d03b628ea30ecf5f0c3a15047fb912ea39f1144226943ea25f3d7c30e85410bee1f84313860d1bd70fa4548840521b24f5c53e4b0b84e2087230ec1d91292473c5858f5f0992473c7af85350c4a008c8ee861d225e37aa8eec01b23da18728e7c48114a62c2c31a844f089a5c24266506b8f661eb41fc87669fef17dc30787d70c4d2c2e226844f1ebe132c310862509a218741e987b3161602bc4d44f95826a001a7afc48114a53d6e4c780fd13e138d64c980fd13e92a8630685a2953740c47db829f1da1145609b8550892b10548e74481892a12642408515089a407a28ac495093e1204226902115361cbc24895d30a291256240844f089a4072240c493094a5c0c54d84810952124c24a8491089e04dc817872f0aa12a6e24a84910046006cb6b8e35092a06a42db8aa1092a113c22684811eb6423c0d081a51ebe15ac2df8a9a9eb7090c227844d0926127c84e81a1034a09ac7ca8f5b23ba3fda550c44f089a41aa54dc44f089a2a6ca7a8aa0adaf113c22696d6ae2717dcb6ec60d0c4d574e09b84949c6b04dc0584495889a113c24a8bfd092218d434d844d089e1254ae98bfd0e5e5b7224ad5d31c6a5c4c3978494ae27113422796dcae23184c2f14495889e113424a567d8926127c7494e418c6a1a6a42ec44d08a6217271ac6350922113c71a849309521a6c74e4e35889a39da30ec45108a6187241fc605081220fa240ce35089e1134b3e84810c4a124c720567d889e114422684532cfa5b5c30ec6210c3a178a71ac44f08a211342298e350a2e5b5c311861f0902178ab81c44f2059574eb81844f089a5c42256c4ad2ba55c46b878e8f09323a42b87c4a509263a6ab81c4ab2e0559ce1d49672ae1b079c0f487f4a8f351e4551539d81a24e72278c8b909e138e605784d09c6b38d431286211c7138d622690971c6a59f2b85c405085d5c26057869cacfb187c31190fea8f351e4227967d032a264a54ac5b515295c1e531851f15155c1605584ccabeb1854afa4e39889a38e430e90feae07113c22684b10942422aa70c04529c15c0639582ba811f047404754f58aae53d49e356ff97fa12529a6c76526994f862c093e10b055bf628f8d68adf7094c80656f98a3214946c756f7a076094c8074d838c1e15425ffcd83183e1a2c5ff4d838d1a1a3c6c156bf8bee5afaa42c05723c6521256ec0fb15b95bd65318644ade7304c3b68c0c8667014c1994d039af61bbc6bc491383ca244a65ec07d022528b665e8d03072a3322045c0570115288e516876d14455bc69ad853526c15afe1fa96beaddf01d4024826301615bb62a3853b01de1c9c76f56eb8cd25af2b74c6ef122158ae2018605235d195e20d962a840700fc32b8202aa430cd4a9056e787ee43dcab48702adbf173c9e356ddadba5b7c74f56e587ba0f641c156e38b36121ab6bd6d7214a12948474317862e5b862b68be6adbf12ac84756dd8926128474c56d788fa1264b6b56db848a3f9a835d06b0926418ab6cc4a50932423ab6bd09709264292b6ac6770fd95a36a9690caaa87180cb4693fa9ffb550c2154ff79ffa124c7fb56d39cee124c73c51998c0a186c8cc8e36ada317742e9857ead9f18349e356cd8bae189a597d6cd164a146459756cd8a4e14846b75495ad2e5252b65c40b1c0f180c70356c98bf215fab63c5250a562c6ab62d39311b55b0e2fa92510c4d5b061fa87aead7f1f943d856bd8be643b29a6c2fd07524d32b5dc6d70faa1eb2b5cc3f50fc656a2a17c405285d5ade1f2839f113d4d2e365934aad6b1b743b087b4ad6710449eb56b187ca0c3a8fbc79d050247dc93156af87da06da5fecbfd095a128c80e56ad842e004c93a55cf8be2573aa67c163299d50461d79410845f0ebc11752cb876a4b2aaaec15b2ab94e3e148938e840300fc10056ab81024d8ab54c3df01461adc1e982bc9bdf58646f7511d87d64472a0cc40b28310576234815d00595a8e1f496a2a8b706bca2d56a787de06e2b52c01d002603c2b51d2b9037120c60ac8830ad4339ec1238fdead3f501c5c8569d8c0618143008bcead3719a423d56998c061814566555381fa554ab4bc01d002603a241fc83f0c355a562088910a96b1424a5a4c158526))) (q (ReplayFast.packedGroup 6 0xe4e49487690c76076c5428635054a17ac1c94635925a18d434e89f113361a348268441209518ee49481db150a0edc0e982a50bd6279c1c9c1db150a24b431d863f0c6a0e4c4998f5b1c6a257e2958943881e5ba2499c7911e0d24a600d80231286074c4999151047a104c98387d9125a076c542964d0bd62cbc494494383a60cec00d8953128624b40ed8a8512be263c7ad85eb0c0a10340e290e311b2258a152c4190549258e0ed8a85125a263c30290e10c36367c559495f8c7618fc31a833b0036254c1c9895b12be5ccc789495f8dde1f64548495b9e32398c82d4953882a449a4a1c92d0036076c54289f112c614ac2f5919913ea1f64511854f146524ce00d833b004600a4498ca6323fd24b600d80290db25ae43f1972f2e560fcc0eb83b327624c7422149298c362364871801b0676008c014811123fe2524548897f28e6279a398c6032ba5190e3ec91a68c5b0e949a444518d86091c12a9008889b11047dd8e7d04a2404214ac44104f9006e0ed8a850bd6075c9a281d3052a006c28b81db150a11442268643126224a449686050c5a254c346861b11b623748828803245a1c6c4a186b7226918b6498862d2e5a250a321c64303a625fa321c64303a6006c28b81db150a181430d88db220a1cc4499821b12d924cea2889d48e63006c28b81db150a181430d88db220a2364871829503ae51cc499841521c64dfc07a833b00463fd417483db24ea0eb49ca464383a60a5400d851703b62a14321895b12be264a321c1d30e12076c542801b0a2e190c4b6868d0e61257e30294528e63075c31a82950d3a4d143ec8ef9019e2722321c1db150a180c00d85170c36236c88288d903ae074c38487b70c8610543989451075a257a4c9d451132d25b64ed89930c0a515247cc8f912da0914ab949578b762a52398c5eb0c36236446d90dd220a51643984933926651444d9493f881e47da321c9570bd624fc494840d12650a560118643052a104c8a881d703b62a1420b841907fa0edc00d851712ae1f8c70795e90a95255e2f5893f1266255cb748952852b008c0eb9345000e190c1db81d3143a00a431d8295087e0f84178801b0a2e076c54287e30fb217ac49f893112a65a64494895712660fbc20691f6927f24fc4ed8e3511d124fe301861b11b2236c86e910528b2275493189b28c87075c00d81db150a24fc4df87d903a617ac28b8a850c8651e430d46438e5e2a14321854e92bf437439895f912bd190e46e880311b24374397868100464d1428b833b08a21134014913502221adc17482310e36190a525c5eb0c3526fe01181d7076e105419d8029137d28a67fa913c927f0edc20a81d70676008c014893f137f58dc1e881d3291524fe0eb93450036076c228844d0fc61204b9c8553127e26fc89a80cf0f463bdca7649bba1ba4e8a3e6c4190f991cc64ed94071375190e55994071451006e00d81d72a69006e0ed8a850c86294c398903d1496190c31d86350dca1ca4240801b005203c4b828ef4949718ec31a8a4b1f2a1b92525d03d0e63190c19d86b714b61cc42408a4a8e631f8c3984a5b94b61adc19d87e30e6d296e3218e40949726fc52586bb14b5190e321940ead2b0a7c81e568781a23b4a321c7e30c864112519c0290046044c5198f30a0033aac12390009f2b0cec3f187388c87076c5429707225e190c31d86350c7e5bd4290894894c7074c0884a3392fe279c07e894892f35a847dc496d9fb20924808433b867624ee30e8a8486771b9cb92833b0bd65a1c3738f952e4a0cec4b68979127617ac51986031222186c1dd96d89277250cb84893a92f30cecb928f950dce25e24b6c33b2e4a1b9c0eb81d10bd65a1cb4a896c86773e5419d8a5394c61464529433bae7644bc19d573b92923e542908a62ae6b425c85284971d555c9619d821b152125e60e981d712f15c262f49686a8f317fca3c56c783ea3b228e7c6190a953e5619d91cf0e4e383a545c12d000d28c6201957a94471f640bb464d94461dbc3b98aa28a93052c06281b4867718ec37f833b1ebe145c30e8a8509025b1c2a485fd0a7210f451889fb12e5152630e8f5f06765b1c09a81370262008c7ca863b0e06108c2a4864d2e125c94545572da8a648b2b92c6351ebe025c09a8a6313921aec06c8ed6ae13008c00d83fb05120adc99182e4ad8f077c2a785fd08790cee30e8a850bd65b1c7af85170dce0fd42fe833b0fb210f48d286b72e6a186c46e88030e2e2a2aa3cc61d150a180c302860128f15b669d288daa73f0fbc9cf56c783ae18742a78f5eac9b180c30289929ebf503c7af42a587ea0a92a07c44f089a503ab15d109038954d6228844d268a52e62fe850c92f317ac30189110c360eec20888db12524e944bc540fa81e13327adcf5b12a5503e31a844f089a5c2426551dd880623ca6cfc21b165f2a2c295894893f717ac4fd4a1d87ea110a4fdc3e92c5526de597851f2d8d128e2518e90935322e446e487388465c9210dc21b0faa383c531421b8b6a138c10d83e90bd6006c01487d523ba53fc50e8d9f136e03c491680d9220a236c43989a9034e27ec1cf8ee4943b1f542da89a9143949b6b2688da943b086c1f491dd0faa46e4a7f85bb143947763ea821b0bd6225c44e9105118a432c0a58872936f1f546cf89b7073e10bca49840112be54144d94d9f87f6) (q (ReplayFast.packedGroup 6 0x243e2ed85df0b411dd690385db0bbe06b44878b490eea16845a9490f8dce176c2ef922902d216ac6068dfb17d5210e17588a905c9071e0e3832b082a0fc42218843056a567a421c415038e223c87b828921b637cc557804f2222075c8f78367a58e57da0e3c88f082a0a241f894cb22324ccc88182b70cce0d9c42181c7041e199c20a932312a61aa45514843886a16244a941c7882a43dc1f8828908864ccc8818843164606842d381c6908710544879684838f2ff420a83f105120adc881820f21ee0d9c720888f2bee04140ed91192aa22c2c07a82f110862b1c9768add161a2d041cd81c6958f2b1c2da8ac8908710541f88289056e440c10790f706ce223cafb8b2303b6021c88c9551161603d417880fb108649d4941c52b177d49d620a83f1111e43dc999828922060d9cafb82b7041e390408281db065a41c4371854e9087210c3028129103e237452548438a5630446d78d290736210a5fec41507e21f8c2214b23882a0fc414482b7041e440c44783672bee43dc7208105065a4ccc333832b08864a0c2c4927509a64bec3f386db08ee2ff42c28b232b5e59c483852fba4ea134c10786670dc611dc5fe87e5164626dc8384b2381f62c8a93ac72d24e94a0e20a83f122320a2415b93330cce532c21a895286cf0fc4144841529960cac1b3958308b149d6312854f2a0e15421b3d1ff00f6254a195c28907e2105419595232d520f82195c4152aa20a241f88443009a298c1b390db042208149bc841505120d9c86d83f106560f84325931d24ea0394700804d2aa2298c22192fb0c4a527c3939282a63b01f404182e4a5f70a241b390db07e2105419583e10c96175493a85e10a163804108804d09a6058c23c5275882a0a241b390db07e20cac1f081b103ae4ec21b3c6b70146223c20a828925f61b841b382e5263a49d40eb92c697fb2ff4b87967d1d1d4c7697d865b034a4af2226c44d263a094cb07531d9cce095c7d952fb882a1adc051828907e2532c026955114c61aa44f38495025a1b8c8f752eb85d6586458552cd84ee23e44ca52c7803a004c075514d8be611848a685dd0b014a4613193c0a503058cb5e524585fa0ea41a25243880253aa90dc40326ea554a8fbc40307d24362148c2912695479e89b8894a3bf43443e751c98ef219128d8d0d70725469e28b8ff6a3471814aa95163819e57b4a2c4459851211628adc28922ae1166172911708b20ada8a5c3e929f20e4a89ed4e7025526a64d484ee8f97184c3e551358fae44be1fc87b09eeb183c2fb87cf21a21f42486c035048e0184a50822c855b0ab415983e086af0d5c1a98fe486ab3e2c1aa8f748a5b029c04f802c8937126c29691d51219449e3b290eca1ff5354a2850d18f661aa44ea44358d521912047c05d0062023a092c125086a06e285ec50f23a23ee282dc60d2599412e39786a29f2b1e1497587809ebf0144a5a847b0cd21ed232bc6ab0176138200dc01b0cad057600d815c9eb7006ca604e638036599a720c01b29ed38d600d921a9c1f006c85e4def803654226f5c01b2c8d367e00d95969a07006cab24b2f8036490a585c01b2a152ace00d914a9547006ca774a9580364bea548c01b2a1d2a1600d942494c7006c6f7464b8036192a454c01b1151296e00d93fe94ab006c948418f8036063a529c01b22b528ee00d94629467006ca3646d380361b4a50ec01b28c1284e00d93f0940f006c9fc49f5803649124f8c01b23cd279e00d91de93b7006c8d847df80361f7a4eac01b2345191600d8644805b006c0164447888e5b524cdc4eb024614c20bac05f027605d44cd49c980ee4b1a4dfc049161526ce0258474933700d494042d18036593c1684997a39210b24c9c385112d263e6d88ca10dde36ba4c4cd03191d260e20183e90bd625fea9681b892e714ac8d7496380360af415c80b722c5255e00d841b05120bf4447955103625aa4a8b802d2bd658ea49dc4192c2921761ed83d10681187600d80dd2cc112cea5a848186c61ed222cc01b0cce22a2229c01b0c96001a049c03708b2024a227c7432b1110f6b7c96fd1add0ef627185192dfa35e219dc60507d6100c8d7421b877a10ba00dc61d150a006c21e844f08a6086c2da85bb1312260c30985a303365c6210dc61d150a006c24089570c0a0cec10d85eb2e32052c865910511b6186c28b8f5e8903187454286050036086c19d844f08a612cc30985a302d24324871889511b21204a0785171276186a240c48106762864509401b8c3a2a1421e833b089e5934548801b12c612044b985bb0c5a2954419885c92db0ea499b49639bd60cea499c38f2889006e499861d087a006c89781de92930e8c21949338c3a2a142f58932927718742f58a8492670cec30e8a85152210f4b26940f0a2e186c46c90dd2d16238c4038791072524c61f293f492531014abd443d887a24ea42ed0cb02965c6221ec929087a06b419d83e90b6a17ec42e971921fe1d940a58615140e432c868889d0a062a8a496c14b2d1924a60ea8a852e62255a3e6c40511e5193617e93948c7f2254a49463ba3725a043f446358fd205da21ec5fb087918b687190dd21925c0c9fd439387d25c2a19dc01b147500a620f87d08037075c00d89488047104c316401b80360cec01180291262074c49487690676113c1c98441075a068c3e685a70c99) (ReplayFast.packedGroup 6 0xd4087838f024a07440d3892f126a24dc1ff82f32a4e0d7c4a0894b233616d44a6c5571299259620e81ed03e206546f4417192ba00d4087838f075e0ed40d381a902e125662fe96ba82e326444ba8959033a077c4e68965141227dc302955702e226c42dd8a02939b25d44e68a27085e225c88295d10b6a26c450d49cd85e627344c5835f130217ec2c18557130b16d44c249cd85e65c6c1af89b11532272e30285eb085e5a8c44a889d018a438c46281c50c3603d428b8138936317ec2c18557153e2734a938a67264e16fc52b499183b224d449b892505e65c6c1af894d2d7a252a4bac40307fe25a24b7c4012a4d257601a810f033a24e40e8895d12d52586a4793c692bb0e3c0f6801903d60ebc05483b50346069c508827913fa0bccb8d835f147e28f42ab85852336160c9a096de821307b40f78421021125661f283e7136900d608783b50069255606781b28327109488c4035824a046c087838f033a068c0d38035137a27f450882f306be28f44aa81df1482516441990dd280e291c30b81930b6a28fa4aaca1113fa19040ea85f312d65c6c51f860d0aae4f1c91f85810f0645dc7fb403583da07ac0878125035209e40d381a3071e090c4aa811b0032009c074868112b2162c01a89b9144e033c76f8e471d7e3b1431292a909623b4a01aca19112e2264882880112ba25842ab803513a21834b5e85a50ea21da43cd403583da07ac0678e471d923b2c75f8ec5006a0d7409d88510f35258631b864103d61d9c4e58a03019e3c424aed5d11c3e26d24acc11b0032009c07486410f0a257450c8959112a225c871910512c2273470f8a9292c34d442d88a9903aa26024aec9b9143e033c76e85911d8925660f683ff14324eac44a889921c620044ac89cd019e3b2c76e835d1d8925663b993510f361d442db895914d24c9c52c495983aa25d48a6896e92ab043c1c789c50866140eb9b8896832717ec0f6802103d64f1c2ab9165291a1602099c6130f0504961d7810f8c6e07b40f881eb280a593c0d2932f06d206840578125026637dcae483891c5e37ec1e6841f0ed20d040c98bfd0042009c087841f07fa55ec44a90dd0a0626444b287bb073e20ee2e190fe8a0738dc4f98a0d01fa0e7c7834193925e24944aa893507ce38dc86b85028267064c49e813306b316fc4a74133926e0e641ff81a125f604cc7be8171129a105c4a0853b06b1105ea93892e86b3183432085f51c521ca43ed85110f060aa20c9c9c507ce06840d281ed03d604cc0c983ff07323df47128e111f663f647668359112a0a64444419383e207ac0678ecd073e1e5c4fb8edb1dbe1e9c1a04125ac9e02bc0d081eb265e0694043819d0c8207c44de8a2f082e2844092883b03260f3421183410f06291c9f889fc907706740ea85bf14810496508893903da19041aa8783107607545908a4101ea033c1f785eb024920ee4f0893903da0084013896b021e03f4ae04417a65e24e4b2781a103da07c40f58df72b920e24717896b083e1da44f080fd21c2291a1abd3770725067620b819d26ea104c20c83cd0c8207c40f5878306ae0eccaca435783da0ecc1aac83b06ae0d547be435786ba0d5c7ec483ba0320d5c7c54417833a4dd420983cd03e207ac20b899f07620d040d2964e8c9f07b40f58fc52db6406a20bc4170826190420c878303d63f0c7e284390f223eca20bc417048a10ec1d9901a882f190420c84130f0607b47f38fe508721e447ec419da6ea105c0ce841512c225744b2828107d6104c4b493ff12b20ff4179841913221e749fc892503b6262c41d9458833b4dd420a84130832105c0f6802103d6009c4d88a0d13ae28ac4f993ff135e193c1db93f9021e255407e8f011e063c1c1a98eff062a067477d53ff83da07ac11181f51f4d27767818f1706ba3bfa4d8d375082a0084013841703ae043c20984190c8226c43c18437087627749f894bb126d277600c802701d226d449a80fd295526c69ba841513622774209841513be106432081eb0f061dbc1ca93ff03ea26641db93f0a7ff10dc7e653f98152193a9fac6e712b52a76506875915394fc63b793ed872a40629d8c53729514dd60f781f107ea4dd2966c1ed03d64b32099c019004e04cc07453a983da07ac7658e47048e3b229bac3e103ae4dd29d1cfc11fc6091c741410982120b929bccfb31cea091c7ec464f83da07ac32753758032008401380e9000d4cb60f781f107e659dc99683e0a68b1b8c1fd967689d30fcc00c81ef03d6009c2749676a66f435c8e34a15823607b40f78021004e4ea408882ef08362852997c0a92c9d4c761c88432a5f70754492497583aa25d293ac897072545de0109176a167100c20289909eff14d43134ecf8032009c07481772a3938862fb8e290a761b5c9f64dfb83da19040f883830712107c3c04df3a2ca169a6e7c6050c1636d260ed62d08652ff63b481ed03e237dc4ae9249031a275c906824113612d4e1e683829683033c4ca4b238d8a2c8c3e885cf0bb21ecc1e886b496470f341eb87b30ba61ad256eca851efd2b261c88ece958f0294103827495471d949974775963a192e293852516710f7611890b2865714ac62f41c7838e5aa420a955105120fc41ee951714c6110c1958345068208149c2864b1c024c740f58957240e38846e7890f0fb21dd45f887731839)))) (q (q (ReplayFast.packedGroup 6 0x1b0c7d8824f1fad37dea0390d71431251600389449bd707b40f593789bd3082494e4053a3b6014c2c24de38bfa1ed26e5c7390d521cea5fec20f1c810df603a80490cd64c821bbc37d06ee0f825a0c13b00ca1faa3f9c065016a1fca591c30328592ab60419322866719b4199485182762142553c5d90bae46d4343c6872c392a7e32e865b0f592a4e19a9338914b12ac4524a9185620aac1bc4a8d835e284cb544a87a63e143a540d6f71f7129c620d828905ca08dc1fd8a71142606bcb1a4a7187f6106c14496a9231a456a52bc61314ad29beb4a8ed2942b0f9450a4a0d87ca2832533c5f9276129663f08e20887b17ec89343bd877a10f2256c1ad2275129e25384ac94af0634af34a4f8be65b72523c7d5164529161f99636947f17cc9d74a3d87f24d32517c5fd2d69080e18d82028caf0f5c54844fd89fa195a4dfc661137d28ae36793ca944712fc96142a387d60a8a50fd5c50f05089e0f2822686d7106c1b54a1b9bd605da50ac3911c3928361ff95709413057cb3d4a038cb6581a4fbc3e521750c4e32d8312858f101c16349f387f62a9a4e9c3b513a527be3099197052247224f2c61323921f3a4f1c61313c30fd420c864293bf0c143a746438fb2477c32149d7a88a22524e6c7d52b5127162958c1093730c0c0bf920c936b1f5c7ba49af87f61b8c9db49ab81ca56824d2c42307c1064e0c99492934717c4b5149998c6e1a724cad32d0339045e08b942692df0e441798dda92a30fa4201860513f610c408f90e68c9f17ac0b8c3e92d1104961f481552d1902261fd9722800f05c408d800707f6022488c932d2545022608d808908763b3c4ba408987fa022400383fb03de07ac4b78421135e04944a8864f057e1adc3718999134626944ca937113c526969b88a7093474dc45374999948e278452289958c064a124a6c3e92d19193e003811b268a5472092c00701330fec36c96768113001c1fd811b0112106451187d9260e4464a8e80991bc603444d24089800e0fec092896e800f046c00c802701d2001a01ac1ed03d626b40d4864e800f05c4540894d000e17f431b8641006a145c2958527150e293cad486d707f21eb428784610ecd00d64d189ab023626644a683e90bd605c40f6802103d6009cb4489d7024a37f41fc8769136a022459081132a0a00d44ca904506e658bc4d6408982d2061404489b8935751640678839103e04ac04380352752269a4d1c975146d25364ba894d146d25963019456929b25d408d89a3133205c49518007135e26ac88c83f90f561e9c4e28965129a18dc0f580350d3a0ee4b0992cc92cb18dc0f681f103d625946fb9669034e0ebc0d493270d3a133ca9d49c582e225d44d187e8935726bc4ba89aa935f05c454049a382e22a044ba87d5146e2a3420289a293570ff451b89a38bd6434c4e2499f94122a64556899d8bde05541cf914a933325d44b7497b8c0a43aa4b7c17122cd24f61f68dd8800f00d400381a5035225bc4bd893d132307b40f58ec91d960914766497b83d626544d2899d01a63b2475f83151d9925be0f881eb251d001e01a819d0042001c0b8811b03da07bc0f5897b127a077c75f8ec9275226ac4d18995134a1484b3f80f513220f341fc82e5133a266418a896e9323446409283fd133d25ee4bd8990933f26ac4d18995134a26bc1f385e92d25264601a81ed034e066c4c8899f132a26940698dca932324f49d4497b833a05c408d81ed03e2077c0d38df682e326444bd811b1d9e4f644ef81ed03d600d44f2817113992796772864f1681277e4c893d9023625ec767838f006a193c4e6cb411dbd27061d195269377148c4d8d0cd2b45264608d899107f625ec76781ef03d60ada4c8c11b12f63b3c31b81ed03d6043c76f869d16820dce1b988f892f71f9451b87e1150e1f5c0ea87e1216625ec546955f0c1647744f28895137628524c5c40326e125d60f781eb07ea0adc0ce49518a562a1a4a0c9510c0a25d44a0893892eb14842958a6e92a325444f0897512712546302894112ea27bc4f1898513bd25064a88937128226161cc91ab224125d68d180fd221125ae1f485f1036d0d060f881eb07ee0d024b0c78107190e5e1cb842e92bb0d7c88283c126bd25361cf839913ed252e2f790d2927b033c06889c087bb0e9c1ee47ff82961ffa20bc895112e222488282992d4d04ce307813286b3183ca1d4193912a438c86e88e682e306a44d641338fb638a2084c3ff080225d408489de824b06b40c9410f821e0ebc092841706b205c408783b512ea0e3c0d481d9026626144c54133925e2a7c0998a26925f0fa44e54133ae3616d45044125824a04cc08748e7a6fe588ca1141338c6e07b4010864103d60ebc1da81a3034e1d9c2fd85570b02523c32093c70266169a20bc35902e20494087819d0c6e07b4010864103d625ac1d783b50346069c0d481d9142227f43b382792e3617ec51f85570b02105c473861312c1239e50886412bb6291a20bca41082e16fc517441783da19040f58699291a1fa4ae285a686b307440b8c10f076a00d449a892f033a24e40928751021e0e3c31b81ed003219040f5802701d20ebc0d381a9126e1d9c13c83ff02e21a6ca93894111ce58743b9894c82e31a6449e835907fe1f8471084171281049601a8171024a07440ea894e824b043c1da895d02e2) (q (ReplayFast.packedGroup 6 0x286a1aec35d245d22e626d8020805b00b452888b9151a16f42db8a771bde29ec3068a4f1c52145c544868b146e4774547889b10061c6c38c86b70dce1f441e691a49bdf187c3eb8a37151d37ae306923e9bbf0db400c846f0b0137463b291109b3f014487848499092340e2c88e36951b2a345304bc98fc238a2597c477147d2a3601681d914a2251c28e8a8c962f4b440bc4b0b87b20f4c4604add8846230254ec46928d52a660ca877f1c7d271e17e83a9249100b601688b983aa25f227ac8b909e900b654c89c7005a28e254cc9c71fee145c29a854314c2251c546c4450892568c2f8939c950b431c01a49c7951e271c3f28a390c3e28de30584110f3a112c22491dd112a438c86e888b038638dc9eb85ef02d21da453d923f14ed271e5428a37150a298454c8a8d0c161e74225844902ee271c2f792e71c3d2a6654c8177151a046c2fb86270c1a17642eb8a7708c258748da81a52d2e517a54cca61150b2a14546c1d9128d2a1620881db26e228e2424c44b0892173442481c294e3438c4238895123a524c3c893fa94b717d47bf4a5594c22a24291894694a71dfc2d34a41838a438c44a91dc9477112c22485cd109220f40e2811f037128de29a8a60946702ac0d54a1d89ba0db250dc1db1471284e30a93c69423329407e8bbe940f0d7448649fd88460f3c1e8838d0f820bba4fac2090d2a09f24f7c6410035279631e81ce93c703ec58b4997880a1e7414083e7132d278614483cf06060ae488b804f0031277617e971e93b71cc44ead13f127926f620d9434936b4ae40d949a78d96008247ec71911fa508a4cfc5f70f69217e037849324b2495442f499b85c202dcaa449998e561a6a4cac5f713221ecc3d683cd07f219a490192a6932313fcb2249818c36180c30289758b762f224b4c6db2265258e20091ae8e6317a439849618db21cda321c41907ea17f4321495787aa446a4a7c1a30b4d2516295945680030004538494180022a32321c0010c8524e600089e0926f00044f1493580022792492c00113dd248e0008adc8a5b00042964435800210d2490c0012391235600090d0918300044da48bf8002255a428c00112c51876000861c8037000400d415d80020572426c0011cc5203e0008e348fbf00048e547c78002383a3e2c0011bdd1b4e0008a1a8d8700046cf46458002340a320c001165d18f60008b0a8c6f00045424533800250a2274c00114b510e60008a54831f00040c7436d8002294a0f8c001147507be0008a3283db000436941eb800228720f0c001142506760008a06821300044fa40998002235201ac00113b500b600087de804f00044ea40218002191200cc0010059001e02b8a928003001c4a281ed000207ac01088f9048618dc6f580ab0d41001e00383a30001001e00381d7146d001e0108019004e00d4003893912ea4d14075403580020064013819d137a03a449c80cf132100864a286370042000412181f10d4202ac0ec81a303d607b401a89990e5e25e408d849103de377c86d8709075202641c7863d03c219041b68a41124653f41f78109085a549c36188970a6609e488288bf1bf62a64b3c81b7018a032406a814f0a1e1fbc9398e5e86db026401080350002090c0f88ddf0c6e1a8405581d107520e3c2dd8a3707d20424b0489cb130109e60b1834083e300040f681eb06e5026601a843913290086000824303da07ac010899906e500860d481eb034e000401080350fc627f404c89bd03ea3ce40f68fa70486001c49087090c6e00640f08641004e133c7338ddf0e5e1c8c350806100663ef44bc8fbf092202443528679101e205446087551f821d9c4cd834101e24ea2010c1a7006a000412181eb03da06a426789990fc20e3c01a8433112a43740d481a303d607b40008243099e266421483b91bbe1f5401093a303e2267c54e878d2d1507c60f6864103e217ec2c187b50aae0f344b04021885200d4000824303d607b40d484cf1332026431b86a107721cbc6ef8dd10032008432080270f4e1d9c88c841d0836077c1a080f104f10d0653385dd2c390a9e0fa911c84f3046409c42018bfa0a9a01ac0350001043e2b6803f10a100064d382790352069c0d180010402043c31b81ed03d6001c04c869b09223d4c7e28fe71f1a3a1c01f806b241225a4937903884f300044d3810f03da07ac13a932f034a0d04003836d126900064d3810f07f60002100c9a703da07acae194048003269c08796770d6e028c88c81eb03de269c08782b7018a59dc2748e210c6e07b41fe8ec50346069c0d483af04f21ca4a26869b0fd21f1c24884230f8a001c9a287a3124a04d40968001126e2842000c1ed03d627744a080011cc241648218fc3129e3a12000c1ed03d63e9c7368fe3000221341004e6183d60d747c18f6d1cc23e244a7c03f268d25060f68f3d1ea20d74799492589d238844a7894112493b164d3863703da07ac13b872906d113a64d3810f0c6e07b40f581d7076e13a41b4436d83d6406c1b68f529cd30f94b444e2183d607bc4d3810f07f60adc9a281d92a39289e306915292d3269c087829703d63a1c7e291d9205524de1d7838f12d2289c0038937015224ba70ece691c3a400c1238eac9c3b09541248e709bf717ac2f78a9894d30f642ed87d093a30e74a9346c393a2549c534445181b23eb4916424f88a2) (ReplayFast.packedGroup 6 0x13cc2df85bb18b635d46d290ff299e0e7c67544f38bd60fa42958a512cf220e4882881f112e049c21880f507fe2c840c28c3b09e634724ddcd4f13fe077c1f4828907f62cd44dd86e32112441444b843308620ffc692839f271633aa844c5eb2cf2031488b49bb9b164dc44dd83ff01ea1d5c69249ff966a4bbc6d78d4f166a27fc62d85eb21aa32824ffcd4f166a42243a989ff1b1542263718ca10bd60fa4200894d0862052c44b91052cf203142df85bb1aea3694230957f2c3927fe9b889bb211227fa3a9ca0f13f64dc45d94741a95a32a22aac14f0ff618bc3a985550ed61d0245dc17910df48ac00847498c9e31aa279c3e70a5617a406986bb21a244842e384f31176201c4378748a1a30f9c46d88e310d2201c3a4d30b078655ea0a2c749028a158a85dc6df0d9a0082859c60309e9376e3a8814b1bb541669bb8a189ac751144194d099ac61dbc68450039b921dbc69a4fe587324eaa535ca6b18d53f8e1bc874b0f093f6635d87169f630fb40dc4fad8c0a0fa490d4f95a346438c46c86050bd2574a71dd2c723d137d689193c898531c64ac8879a981b53848f74b41818a55b2153c3a1054d2c5e34a8dfb2901278620289e093ff10044ff4ab1a1a6316a547c4011941089e113836092e325c462d4a7b966a03bc5288ede94ef1f74a1c4a738fee2232535c76f187529a63028bba94c3045478c8a5da5fe2eea448c891179d29566ce876f1a39294606880cf18a52026302880923452926295959a947743746d89423177528e62028403179d28861fb82bc8007000c5a047f380061fca3f8c0030fe11d560018754942f000cb1f42278006089a478c00311e1004600180108ff7000c3fd47eb80061faa446c003111918be001862e8fdb000c3f647f780061fda3f7c0030fdd283e201840116e5281621081ad0db60fdc1448e6b2666532c07384392aa24baa500d6891b6127fe1ff8c7c93f35a246e449e1880232d24ecc6e7280526a62008281261238924c3c2f32789260e2908d8a92fb532c7ca49778a5614846cd495192a214ac6344971981a07d467549678c36180c6d8495198d630a44a18c68928f25444c1492796e6257c5e6422588221e74a3980fd050243843b4822491fb511446c48918ede2e42445c68d11f9219686e8a6a909313a44f0483d87f6230218fc5c91112534c18f4819912e28622e6c6b71efd13d620290d924c5112e21c82ea842f10443ce90e321ba57f44444053842e4e6c02942cd85fa0e9c1664449a4da4482222c7e303bd0f161d981c686a317c420889a306a259e2169c3d72729008e42089191c6e1b043b48169004500b63ea93ba800700b42da8a7b05a6000c0e8894685a720640018a771532155c01685bf05a628e450b83e929fe0e641ff88972756441453090cb02965874528430f818a5a8a001c00312f90b4e00181d312f9002605481388007173453b85570bf6000c0048613001e51dc00687b10eb610d453487ca801b184c006400f8c26155c2fd87ad0f661d84006c3cd07a624d4a3787d0801329dc00191b90bf617340168605001a283c2df8a5d0012052ca998a73001e50ac3d98a4907f60e7c76789d8801f003401686b709ea26a45584009801a46e450783ed0bf600b42f58445089611240db8833220a222c44b83c51c7637d4187857d05a62922001c8191092100c2e68a77107a000c8718895061e53fc52b8008800700b430285eb0006186c3ea85cd0c26100c53b85570bf643240b4923f278e1f043bf800f073e0c3c44b9105036e052c2c185810f46026486284db1392272c52a400f8aae17ec01685eb0012286444b9105036e052c2c18765140100262fd8aa313f1000e2018a770aca17342c5802d0bd6003c004800311b2236c47190e3220a201c86481b7061e53fc58b8156909320642e68a770bf624dc51c42ef8cae0bba41ec5fb001a0fa41f6883d0fb22a8c507483d8bf62a8c4ff482f815206aa40cc00d151d173601685b514f5003601685eb001e0034004844b08921e7430188650b9a246442088db0c363eb453b883d28462124208937f0d8238dc0b48769124e501c510817908260eb451e8387105e2814178881907da224451d82c90205249e2258449005a219441e86030bd6236c30d841114ee17ec7d6879d154628041f68a3b03ae251a41eca770bf63eb401685eb089611242e6883d10ca236c4c381d31546259c2df96af12e2052ca9981d712ee1cc449349879f5a00b42da81d3130d29de01685bb14ed3eb651c802d0896112443288970f9913d601685eb088a112435b86d909e93dfe2fd80350f59173601685eb089611243ce86030b993dd603e8b2089eb276406c922d09ea20e27a8c3050c813cce0fa825a9e2302ac230853909a93b761f495589d9f17c406c84032d453b162ae950294d31f4453483cd0a66178c731c6ab0f653986179839506bd397e1fd892103d61b7c10894c2948f1bdc5234e358dbe1ed2710c0352c09383e2ab86170b4937ee052822f013a00620e7c5392bad063e30a818f039d37be146828b27312a364eb957a9507198c3b348d58f8223524d4c445089217a428f89a9224121e65908a1300fa02fc31e81129093112c224887908222122016c02d15052a263ea91b2921710943bf890a946f10948db4a1b8dc644442be9330927317ec49c402d805a))) (q (q (ReplayFast.packedGroup 6 0x297617e8f5a94ab14ac2908d8e94a316ec65649898e0a262485b44a78e5a0af2251d44b094e128c8454a4993e2030a51dc5211b21279621089e49047208c0954a398c2a155c71f8a130eb6178c3c180351e36137c65e4a1da8de28aa500c46d2d9127a64f8910a9307149c2908d688e63180c398861b0a56363a3a7c55d0e9d25de2dd8d9692e3501c6824951831a25b2493c3b5040a0274a2049018b76327a2f3c18b0bcd23f62dd8d4c91231b7c3b3481b8db2445a3f2c5bb1b111d2627086390f051d1e2908d468c9b16ec5ce45e783020062279c48509990a7603e80188483071c27283f504821b64b9784f306aa0a7488b96372a4202221aac41323850a7612082250bce1394b9385fb038e05dc2f58b35053a2cd40e38177044a13cc12085e70f0e1394b9786d907ea0ecc557844307ae0af4963965b047200940cc83551a3a0d5463e8f951721179e27297270b9e071cb978419054a1f3c1d6916e89e7089427282412e4e17ec0e386d902ee17ac1fa8b3519fa4c1c1eb84190572081414ec4f30a420a72279cd1d19c639846c9429d8e922602120cb350c32071c0bb8747296508960e984e4838f139459a87e50fb21f8c0e3822518ce033c6e28c6701f633dc12083ad1b8e074c4b88bcb2866306c34681f5074240447d9932b29d9090669983950f0e34cc9f58441203108960e384e5166a1f8c3ec8241075a104c2f581d3053a14ac6348dc9179a0fbca288833288a0894659429dad3a17aca2b861b18d6254447e8b628483090420a85eb03a60a746348dc91a6a2f341f7881b28a10a76b4e85eb0a56515c5358c6b23322d8a120c5eb12a25144419897703a6249a0e3c4e50fb21f9459a843b0882090414481c703a613cc67b8bcb1b8e0fb47fa829d106634cc49e953f2b8e3662279c1c705121f8c3ec87e507ea13cc2f386e32222571ca328e05045e4ab46ee88508bcf17acb4e87470c36236446d91050bce51145c089db1765179e6ce893d19f513ceb4e82890bd613cc3719117018a179c30d852b179a372467c94c91a69179e2f588d911b64374882898303723fd41f68cfa89e717acb4e87470c3623643a490dd1766295471b8d9c84831394220843b0fc61f643f28b3503a625c4b4e82410bd6179c493834d09e617ac46c88db21c6441448091a301f203dc4f48cb518ea1b04b57813b02f2054443745e792e25a74448897711b213ce279861a8483193488886e312e25a74b048aaf0bce17ac1208a010a5616ec6dd4a018c3623649ca8dbc848325dc46c861b0a5636f46599003048125de87190dd234632d4a038c7c8c9b25c4b4e87470bd625dc30d8a0111b2236c87190dd220a468c49e8cb518ea501c3268c7c8e93236446d90dd220a24f43a48cfa941f21749e683469403366c6ce8943193527fe102910305761e8ca8645e7924e179c5e148918f0e2e4444893ed170127e621b83b126dd263e31b8c3493075a7c5e74977976617a449349719b8e3714658955f179524068d1937f19691d1e52489771b8913ce9778dac89cb13cc48087e109ca1b5c29d96c314b201449ec80e9004a38a42ff81330e8e56a41fc83d107c60f346a78db1166a33ac5dd8aa9112a486c51d8ca10dce298a272c74709ca2cd46a78a3926e2362a272cb3509e624049ec8a5101de0d643a38a5d09c924064808dae92bb0e7c4ae8e1e9203353c4c18b350e8e240451c898f13f20fa462d80cf13fe36c421890d31b4a2eec44a88971136170c87190dd1476441443181c503864fec37381b301ea05a43b4876f0522052c692841b219e487c11096f3006a1a341d18ff504b60f6c1e881f3069225c24ffca391295263e51c911107d210c444a889714764414373898f052207ac01a8ceb2ba23692480c7471a9e13cc30787d7140227fca1891a723721b9c37e8a0f1efe240444d49ff966a353c3a3898309e61f5c0bb8a0115ba0fe44ff8a0f886647741cf8b809403298459a49ff912e441462d8e1f1b4927e659a898f0e0a045452e8f129307260c6d749f387820d7a4c1cd4f09e62cd44f98d8b09e61f5c3078d4f166a148c4c18add28620fec37395a31072200c7ec8c5a8ea71d4c44b49f39b164dc40ea8a3893c308dc8674983966a353c4c18a0f26e1260e6a784f30bee2cd453d89f313c24dc23a3c1d509e5140e1cf8e2489e736b40ef87471a9e2cd428184f28c9f54a453383412d2e2872281c4050bd62ac2279c7470c9e353c2798b351b622734a8283e318b62a3c28184308e8f13cc3278d4f166a1d1c3a081de8e8f17ac3a383fb139a278436b81710a4e35d44a6814b0b760d046d2496787d225fa3a3c3fb139a36c23a0d111011219ac14481ad084218ac3a3843914560082327cd4f0e822cd44c1864e8e93501c66247419a9e13cc3a087491b622596a8281de8e931d243ea8a7a8e9336744f094eb18d51d0659a83fb0db217ac4c1874101120a2488b804f23de21cc4b34741966a1d244c185eb1b160fa450087d513e617ec2dd87408ea74414ad147498ea614845d98fad193513ce2798dac862321a41f2840105020c441c244f3966a13cc3a48d6125de17ac1f489f88e9313cc59a852b1a9e27fc3a489651b6127fe31a852b0bd605c42f5852b12cf3674ad1910511b6259a4ddc1fb03fa29ca493c927179d13ce6d78b351a9e26ec4a38bbb0bd6) (ReplayFast.packedGroup 6 0xfa451c8a3701ea016c44885eb112e226c882881f2cf2432c062814b0bfa444437181870252145c530c5110a1e136c7314129818a04a404381ab066a0aea4f9c32d23f522462f589f31122236c88295a314aa363c64b89431b2122461f48891086210142dd8cae912317ac44b91052b4622424f9c05b138e0fa44f98a3988620ffc20085bb18f527ce44b91052b461f92448c7311b2113c62108289035a0fdc51b89a52aa20434085863d17fa576226bc615084a1f543e780f3067e1bdc490435f8bfa21320caca2b1241016e0ca8b130c32077c0ca835f0aae06b430a83fb0bf6178c02d92250ed214cc26b8b3b14c22f0a26bc557244a2a6436987d5160e2ca44c28b3880b706542f5835f0aae016c57e925b035a18542fd85e307f60f943018b3b146e2a6405f8b072bea48941ff8a1905e612143bc96a3112a225c1b690bb018a21f48e0858286bf06545998afd2ba2441444b925b13e65ac20cac05b032a0d7c44884d7173618142f58a39220a236c278861a947324f4b578d471337052cb0f44d79122065402d84d709e31d1c29581ef1aa5135e0d6819500b60d7c44885570c2a17ec2f183fb0bd61864912853309ae35543f489db03de351a26bc557244a06b430a85fb0bc6135c1fd8a370da6351c68e893d01a251ac41c845509e122460ca88fc86bf33340cac05b032a14ac290835f128e2efc5d781ef19c50d7e02d819513360d7c1cf8891106e441443f8897263a2aa4b5883c1147258146ed961e9473148468c8a99147522462ab81ad2196052cb0f8a5507f617ec36c818711221ecc2c187d514710d7e290852b073e39a488288972d620f04200835f193e36a43a08d889cd317ac30c96792ba203146d48d8907f6061c4e68e689337016c0ca852b0a4217ac6708cef0db6266c44b85bb220a33a4b3c80c52a51266e0ca852b19de0fa4a7f8cc11e364dac4cd940119e146f61fd89cc832b18640ca81de924b19044924e698dc617f40bb91110fd24d7429b85110a1e398e04c82a8832b18540d68619237a065473485571cc539a62f58e690b7636aa0cac615035a016c51b83fb032a155c2fd85e3017e57d491284850da61de4089836d217651ac23480eb222d06561fd91bd0c2a470c0ca877f2366159c3ea85a51562157485d87b526ba1d9c3818de9051255028e1d1c3239316ec69151c3873e0fec1f485eb07fe39841798a1927565a8c44a8897113a3624062887d118a1b8c888861b23831d4418f51bd87d217ac8de968919e146f68da8557153233041ff8399244a4eac3698ce0a36b16ec67451ab87325a8a731c3fb0bf6178c0c392250a661fa436c889114721ed2299ce630a65149e2df8b1c80b7186495d805b0a4e16fc55f452780b6186430a83fb030e56bc2ab85fb0a4e48fc89d8a371e36597c3f487b0a34f16fc5d24ceb99d6186a02dc61900b6077a8bbd5d11999456e07e8c82a29b039c4f4513f8b4a05c62d0818b22c9016e0b8805b0a4f06b436c85fb07f64eec3da87d5030e224451c417182e2149c873c5bb1ae533566ae95d119a905c669f805b112205c24c4c5dd2cc922461fd84210e82022440d8d97236d05c630c805b11220fec36c81710a96444489f965f0efa439c3b380f52276590c3df866b1312059c8fd80c52b060e3c410513f830e48942d3855d06961d9c8db866b275905c602d8891030e0fec36c913f1e3644ec3df85d10bba1ed4878966502e144fe0b891110bfa597c15496651b3e1442448ca370faa224489d499b8d92061c30a877f0ace49241c483cf13352626ac082ba80b718642a8864b030e016c71f8a130aae4b0c89d8a3721ce46dc3f4863308423aac34d8989096a42d202dcd3f0c32016c3f48177112205c4210913b236d22461fd85d10aba1ec444887b2a277061c30a834b0b45016e30c85510c96016c51b4ec18cc21a6a429ca2d0865016e07a83fb030e18540d682971b161de43bf834b2176168c2e885dd0abe1ed4792935d26aa1d9c3358099134a191c7dc91fb2cca016ca8d80732b064b1c251838f07723b0412191c110a654f2325c64b0a5635e2893d0451e3204847434d97809e47ba0b8c5eb2ce216fc0b88d96a23b1484404511b806622b288cc0350f69442659f8b3d12862bca592caef164e250c59250e7946e3c6c3c150d1835e57ba844c55d0d9d365e6a28c95295a35c2657cd971aba52b46575003a1761ed24f4c9e901be00627ecd35b27d20afa7d6cb390a3e2ca27cac3b525bd3cbe3028ac29de71c0c9348d92934b0a244d24ea988065ac2752c72f1fc1383e3bc8dc506123776ab489209b8b18cc3188309237936f630295669b6303f464f4d9d9de63aa408e8f2e9b17362c2d34d93851a0af26c5c34b164135867508ea50e163a8a69ac307285934969008a111e1934762128613039202fc67d8e0f09c2159c9c0956899fb2acc5314cfb8d5e4cf253dc7792176213453d956899d71814671c5bb177133162358058997b065c0c88018995b081486d499b87b6266c15e4ca184120082364c4250d921b5449089350e3e517263ac6f70d6931ae59c86ef15e131a62dd8b08987716ec5994bc395522bf25c0c52d03552b162dd8b3e9563174499a4a8f8b762b1253dc3db26351b3e37086cf004127a64f4801894d71c1c399449d8efa1272533d631263e1342530d0d72d15)) (q (ReplayFast.packedGroup 6 0x1cbcb41815c9bdb473c09f4ceba2a209d2653c389194e0e1a657d1110bfa1b8c878850b218e17742ec87c50b561df40109355052b082414a4ca7860608d44f44ca18c2610ec1f98295257a08240ca890f194d2c8e9698ec095234b1c94747c5a4823b02256c485010904fe02d87e3027d0abe04e9262831f496439482b5052904fe02d843b1de60fcc0c782af095a039c06f80af0bce2c8c09f84b3890a08d4042413f964602bc06f80e70bce06ac4f487c5035e04fcab4838707061df42fe802109662a4434b8e62964702bc06f80e70bce06ac59184852b0a546c266924f040a52d451580991bd92c8e07389e922a209d415587f8895b063c05795aa855f063c0578a55031e3bcc02d95ab018a0abc0e985eb19d6236446d90e3220a06e40da83bb07da052c0d58169031a4b4c8d48b7f0c0a070a157c4cd09a6014434b847a83230644591418f80b610ec779864b055e063c2568045013a06840d289e90abe50b418192c30b4e168c484c6132cbe4442256c3f32586029404e81a1034a27a42af942d0b460f6c2e785d91fb214320c7d5ab018a039c06f818f0bd6179c67581ab11b6052c9c942af80b63bcc1f99285055e2424256804523da10ec1f98a43051602ec0d0918d0b4e1dfc38290bb23e21ad465044ad8342169c3be90bb05760af410484ac92130abc04e82af1de64a1402d843b07e624240228a4323da009414581a1034a0f842d38f25141f0814507490980b6031c77982af0c9610ec1f99151121206840d28caf0f460c4c34d9070995f0aec15e820504120f6c4f88caf0291242610391c312120aea157cef3250a016c1f995ab258e4a3c0c692590b4e1adc15a82af01460de413a528fa2a23b02942d24124db4b0c7605263834a2c8c4f449df8efa277a760c27b1d8209d292cc3f3031a06ac026927b23e200941028166a4ab09ec13a8661258949364f88850a45f36a46778e611a51365e8998d970571329e65785aa97c72f0407e8ca696af2d5c4888be2a413009400b9643031d480eb37900ea3f7410480f8f0d1fbe39ec03388a4a3bf177c65751d980965a6a8e5c07b00e209ea8e1c20704ed470614483f327aa44ca8d8c11522b7074c02d50fb8b9e176428950cd8bb24f1a7adc5df1ab93bce220805a968b2d144048bdc9cd70aec15b86cf07b61d3a734c5eb1b975b1430d47f9835e1fe25abc80916b2103c5ab47398e72372c3834b57a7ea24425a2cb59168a250c5ab4667857a199c15b4e6389a209f49524e5fa49a1c043678d929bb7516c3674d5dabaa0f8268ec0fd0dde2f02657c55d2baa55a40104c7b832227c41bb46d58daa18c46f48a6a98eb12d42548e908253291c010405b80b604a2635c5bb1ab52ff628f894280b729ec02d497192e235525c0c615030e2792094c12911f92b662dd8d5c94f717ec5514a5da2b62e6a509c6132871280e30986cd0dbe2acc4909196832f065c0c889e893e7058cb0f46c989be49fa256c28d0041057626984d10e5a4d8415d805123e104a630c81df0252016c14483f7030e20c430a89e5041e57640ae41298d921da4256861900b6057450992a303be04a4888875d0ec629745fe839918d1203e7f08ad88d930574407861900b6284c0ef81292b5e061c55882a90db614dcac285110d9220c41fb91b713d20f5c87d480f82ba12b430c863489af1c1451544ad8c32016c0ef84d709591b2606f8112895b186402d815d03be284c2128a37030e20c4951812907ee12b43bc86cf2b5e1b24407828d29120af415c80df29e62e02364c7c114560d7a256c425030e27cc6c5415d8c32077c0c3805b1062185453d855702c6168c364842113ca46dc00a8013069614b40ae81ab0b0a0ca425646c994f6016cb408a7b0d9218640ef81870c2a48fc3b481290bd63eb463546c98c32077c02d86c903be28dc0c386150aae168c1fb8c750a9e1efc50191ef1de603ca63ac34b146d31aeaa18b3a97fb2b148d8968a94f704a461d492d87d224b2501c1df030e20c430a92a307ee1fa4a268a37140627cc3bc90bb0f7e47bc5fe87a50ec629ec7ad832d26492ff63df968f0ba2168c24289f1144127ce0c383f728ba2ac4ac292692dce27ccb474a03834e2ff43bc90bb2a720f6c1468f5b1cbe280c6064bfd90625174ac292690f7e27c4a9c4bc3a58e0af254ccc6b16751f2e49087ca832b1f040ca4a1d8aae1684040923e942717e42ab8a1d03bd04a60948a992d02016a364c557244a061c509883107ee28dc36487790f7e01f48fd89f110f2084463a8020953304a454c861903be016c2fc8557143b06b430a8a1d0aae058c91291550132466a407ca3701e6590c3df880e9533186409481df0aae016c30c81ad0c2a46e4b0485fb0fd21b342f1933d146d2816a3e8891815e4b0a094c6190252077a278c40507fe2e5a094c05b025213c4210828907ee06b4a658e6b0872281417584e92a7113c61f4805b09e21cc421881ad112a225c86e91052b461f9488887630eba16ec4488a5d883a29724b9c4550a1d22466d594071a451cc62028401194d13c609484d700b504a60d6805b0c3204a427887e902ee223c39844f182520fa402d8a3709e2295407a87e5219a3762398c3e90bd6224430184050e6225cc46d93a51b1d22466c895791a5504a630c8891025218d251cc3ff080231e2094c05b138e) (ReplayFast.packedGroup 6 0x16ec5f34b47968e2d247308b509c6b199c15d82130e952f0e1f983550e0a106422183b314451b561f98355076e110c1eb84190e0a2d1492586d5178601ec39c95dc978722a45e191509c1f0fcca4484429b8b09c48934d13883224d2511c0c707e61c142a7861308321f3cad5926b1c1d1ce65118738968b492c3c14a4987624af24b4c28d2a49254e209918c921f3c3c73e811d1da903e607c80f70fed013602d87e30099057614491f3061216942ef83e080f70edc13d404d80b60134524815d03a6243c4a9807b23d2456249dc1951275243e02d804d149205741e281d305120fcc17085530dc64444ae39133057219ac68983b7018a037c2f3912323d21d9c04e807d0aae49542d1958308c213342ff814b0a2e39a20aec3c5082a0a241f991ff092a16ac4b486db01ce037c15c8b45043a18cc487823702ba114c1f0490fabee162400f830923e6243c1f04b45851244941198b45087116ae8ff8495078a0a241f985ab122a1b8c89191112b8e44cc15c87671c0a344c1db823301be4a441b68d978bce06aa2d5c49523fe10541f985ab075a08dc92483050606453422c45ab87e610548ff84951b2e0a246e286cf0aba57dc2c4818b0b55365e1448d131b2d37168ff8495078a105414483f322660ae407380df0bce365cafb8589043a007c2d585df1b89365e1449125046619045a2d45b13d1292602d804d082a0a241f980c7149246345a290bb12112d1602d87e31492013402d8495046e47fc1f980c7051210548c684591c0a154c37f89150d9a0ae402793208b57184c3e085aa9493016c3f1805b009a292448485530882031c1e281d3082a0a241f986190c561e8c71d854f14aa19cc8c882b715030c248918953210e41c2524c05b0fc6013402d91ff0aa6031c1e2841505120fcc3159123061249ac22c490985120fcc6cb48498f521b349cc482385c20e22063c0a3018e06d635b949c82bb0c14424404d836a145c484804d00b60fcc30c843b168a074c08a8a810fba17ac0ae8087098a12fc0d281a1149253d406288231301057629b872f08820fcc752844d254a08ec0ae95cb031a4c7c0b181aa9503074c08a854f1c6a06940d0809f014e2a0271ac54f0882444471a844d1fc24d9c87e823a9c6b464c8884a53831a294a692d0bb05792d1602d87e3168933ae2ab9716836b46c40da4ca78b9e49420dac05b0fc606d2524c09f014e031c524874b056e0af49e994cb09d11d2e1ed814913e106d648481b5034a1d2c2958a552c3e16ec6d4474b836a06840d28909013e029c026874b150327a4418942d07b6571a3a5c1b50342016c48480a703a62d1421d8441009a0fcc6758a4323da0a2c2a98705194e18ac2d3874b150217442e785a295032a048c9900299d7068405381d3087611041f980c714921f643828ca70b46173c54091931c6a1a72540ca8109964c7c5519360994f13045408d2527a60ab418090ba9493027c05385dd0abe29225a2c04d00b6074c2f587d9138a2d12524ca490a5906d602d844112120134ad580c5194e33ac07380df03a6179c0d5814b239e14ac9418ca5234617ac93381b4a39f403c9018257254a4a1c81d4cebab56295490192c7047932be3098566994f016cad58441121201344e2900f0f3240ec65392a5047a1a742668463258d329e34e865d0cbe47ea591c55d1255242602d8e73121126fe31987829213493c2a9805b009a074c22087e30d46192c3828d250f4641c22a9c7d900b5095e12b8e7a809b016c739804c896715743c141978dc63c742a88cae827f2174881404d809a02bc02d87e3027e013402d83f30c32074c052809d034206944f48831285a0f6c2a8864b0fb21b8c38282b9137e349209fc13f0bf601342ab8047015e06949f040478096011c2c0404d827e016c21d8ef307e6013425984d70db627d478e8197194e1df47ec8021057a28ac06f87230356521c1b644d7a4c6444426b8034896704fc0268ef300b618643f1855708760fcc07595ab018e1544b02961d065e55a401a40eb81ce037c2f381ab06da03ac2428b2281d74f1c48485a6809b04fc02d8ef30c3233ac3f1843b07e6154c2a785fb14ae0fccad5818d009a47b438284b30356056c07589f1017646343e2c5fb21761ed435a80348aa7154cad585fb031a01348f687c50b4e17ec3be90bb1d821ed41bc828d006901362ab8051009a1602675c13f00b63bcc30c87e3238610ec1f9854f2b5647b43ec85fb0e0a129c93d92c719d600941458205056a0f849b687b4894f17ec2ab85830b021e8c15780352cbe0a3494686b4855f4b4c937827a831f004c947413f831e129c09f8295831a0294157413f894e063c09f805b08763bcc8e7853724c61c143718f1d1456065c653877d00421a5c14a52638c26159c3bf926324d3065c6535263a4d23c728e7c4a7031e04fc02d843b1de618640c685510db61c9c4fa8f1d1456398c65344a7a39e02bc253524f80b618643f18550a39f063c09f805b1de6129c29b8ded03561f6488885fd0dc61c14515884d2a36597c8a885a7097a09ea8e1c013040e33aa6f6c18b030233ac10389e8894f016c3f1813f0c3215420c7c13f00b63bcc30c8ded27be063421d83f30a9e27d40c784a71fb30f6c14683871cc71df401049df8aba277a6f6c13f0c324f7c02d813f1de60fcc30c8ded0a9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20a400842af8c0a2e6a0dac3ff2a4d065e200957a831f3984666415d87f21d8c3d7405b83c2440a026c6ef1aa5011e26f8c14803f016c1f98047009a074c1e2937b148a007a026c05b0fc6016c0238415051201341f981d3078a05741d6818d0bd6065c79785ab232206d437195c7222244cc1189465224a21448e580c5031e1bfc34d8e010ece1abc0d5952b0296145c6e541b58c26159c3bf8822832f011c02d815d078a074c20a828907e6154c097918d217644cc48482b92c223814027963882bb011c02d8553032e0f140e9841505120fcc37185ab2b8e44cc8c888512c2206d40c591230bb605720dac41505120fcc8998df52c21065e2a9805b008e0f140e98415051201341f986190882153c7d68197121219cc8c88e3b0f465aa415b8a810c55065e20a83f323fe125448a912311521164a4e841505120fcc899926b279104be05181b52d51011e02d80472e52106203dc0af0d3201ea075c7072af9011e02d81d3009a0fcc21d81150e0a2bc4023895b06aa0aba023c41901d6016c1f98047254a08ec0c685fb278e169c2ed877d06f242ec1469118808f016c220843b0832155c075804d07e617ec0978aa3032e069402385830f464ce48f888f92c3e1a8a21dc05b0832184c49c4419809a30ea1b2cb33160e398457e4313a36608ea157c0eb04750a56025847a832f016c220804d07e63f840cb8a2f0d39065e30c8196840f17a45fe41978a9e3eb4901412f95be2b4457085eb239a250a075c05b01d60134983841902ee3eb409785e9165104be5788b3b12862ce2075c05b1ce6013409780eb00b60eac20984d7187503ae07580af025e03ac02d8197040e444496991512cbe21da103c44125a60fcca5f8ca10d2e0994253893a832f04bc075805b07e6110421d91c304ea09ec10487d90e0a1b8c51591110042597c0cb8ded0b4d065e24284bd097227a428782ab28b503ae097805b0c320abc075829507e60eac20982070702135c0cb4207a4d2039c103827d26aa39aa075c2af06ca04bc18985531de604bc02d804d0c32292437180eb0eea15449008b3881d744441f987011cbe03ac9ae42af825e016c15783ab052a281a157c05b025e3bcc51182af009a1dd42f585bf16490c4e9aa9110855f0fcc15782770d361b8478e82b907b61b52157c61308760fcc1048205032a477c89f412fa2b6045409780af055d063e3be9588825f016c1f9812f0756104c0c782af062609f434b818d1fb20ae435b90bb01464632253c9690e050c4e11a83f30756104c104820708a631ec7ec895307c20084181801909be030c15a86b524b2295c38242af809a149a0c7c05b07e604bc1d5841304ea09ec104869b031e1c14157831305560ad40c6949d12a6008492c90cd0d690c4e156877d004242ec6c942af875609d4103820907e6104c2428453055e0aac15a895324b24b543e242af855a167c3be8fd91a490ab6ac492cf1a49063e3bf818d071104be8ad8115025e02bc097805b009a0fcc4db8b1d258606840d280a5013a17ac0c785b92212155ca7a874b22ea38f415c418f809a184c9e395ae825f04bc969804d1f5a456c7978ef300b6454403f85eb258e169c0d5861b13fe1da40a588db0fb244140db96af0776381c580412f831e3bcc02d8275040a081c10486190a9e0fcc21d91df055e13349b0812f0e0a129c2fd819b11c2056c25685a70f6a3c9422982ac825f184c2d085a31242062ca52812f1bb90abe02d83f31de609d4104818f040a10ec8ef804d090a0abc22987d90e0a30ec25385fb06da15fc145832f0c55063e0268fad0c32153c5118b1d25a63bcc0c78b450626082454882ba968b11dc251c69b0945288e7798a0784f609d4104869a810b19f4503404d80b601340428a23003e456c1e28a45948a01f433988b52381291652281a307e60d541e284150512169c8c88b44803f291420a828907e612541b883c506aa57dc2c485a7003e2d1679291f507c1288e042805b009a0fcc9bd49618bf211b42c04739863215b46614085809a05dc04246d58342069404e942d13d1021602d81d3009a0214a0f86d50e72145c4b04739809a021402d941f03a61b5439c8a230db256cc26487369447016c1f9804d06aa0214a0f81d30daa0454822933b258e5c9cb9795b30ba2173c42a965f0b411b5608a86190a9e52dc08a86190a9e1b5239cc6191306152c82244b38966169a36aca551e6242dc83b8a1117c634745b78c97082217a43c88e06810b46c404244378d2a0082042c04d00b60fcc1aa808524ee10dc3828b450e0e1c9414682bd0572013c6e291272622577221bc08500b60fcc02683550c32106422181a90766288c37b8d130cba5cba042c05b07e601341aa80850352110c0d084190e0a2d1439c85a6810b016c1f9804d06aa1b5411d81d30dce18645e1808508863f84a8a83fd0bd6449c28b8b56810b186402d804d1786031c042843724960ecc1f983550e0e13a4146956925560af2042c05b0766186402683f306aa2f0c36a823b018e184c20c87cf0dee069c0d18779124213a439d854b168e168c04284d10abe357423589f0968f186402d83f3009a0d545e1861308321f3c3bc84e90e76152c37b89210daa08ec0e980c70b2a121471a80c5233a49ac93f8f250bca0f84155837312722d1c5a48fb11066438c8d18bde9693) (q (ReplayFast.packedGroup 6 0x80e3ac896e806300c46a8416f82d203d42d287c127ed016e2fd83ed07f65abc0dc814b018a160c3d19116806336d46d981d1177a2d2402d8031046a2a04109403180b62d2401882131946349c1cc816f067e1a9c60783130d1a088c34e900882df33b4539816e806346cc20183e9194629fc6d686090862225444b889b1132438c8828863100620049df81c31aba25ac07f81010276031406b814b0fd6212c018839f074633b409fc13f181d016e2018b4907f6080c2118289046a016c4d19663018a226c88b96a9056e199c40186b70f521e8c36689a50426184c50189212baa178c8cb88490dce33ec00a82e5043a4a4413081390a2e270c389405b85125664a979551124e016a11ac28908460fec000812d020e2a2c88b918d2175080e5a482030426184c20183fb0be2328c6938a190732225c44d8899134644144318803100203144b5814b1cbe33b453d85491b4e303c3468223046a4f0c12d86e70ed207cc3e983d507ae3c841a44e5f82960fec7308da70bf6155c2c196a90f464eccb8842139b5a38d46934203969207441018a57138e084c156420388060fa42f88ca314fe36b43048431112a225c44d889921c644144318803100207140e18d5d12d603fc080816d01ae000c4258031073e0e8c6768549181d00c614b8031181e1a3411a8df50596080c12d4b49850a36ca551c55716912a5e1d7965089b3100ca7542858786317209fc205076a04fa0b7c1d129be046c18595991546286473089a3055a225444b8bc5152e035c0658285220a25ac0b78c1701520fa44d1842f01ae032c44b910520363a1c4b595d1034605345e28a9709b23e32551c3e918fe1ae46964a7387f6003c4fbc6cd0f8d05be98e889b10c60e44346822302de096a275c9d300310ab65ba8cab18ee0e7cae891072cc5084e65786e7138e295c1f484010862225c44d9105100635744b580c502960644109823517d2574460b42358d1a13aa109c77f083e0fec1d782ad249208d418282128d735734ae846a7876a406a2a4c3fb076a15220b7c14d13ee28540fc816f0ed61dc453944d982de2a8c91d428589b21bac35c82850d4d38f606c8c469c6b0e643ba4e11a92610bc2008b749c1f18dc97e4e0187462fa26fac5910f350f161e2815680630ebc70880311bdb079c0f4888899ef36e4ae88cf6806302d412183af015239d40188aa3011d083e10780189bd30e8c21648c1a84e0f941cf9336910f0fe4460463fa37606ea1b0d1610c7d086e30584030ede0e6487093fb01ea246c48f82e9110e201c110821b06c10e5e20083969bcf17c420289a301ae032c1c9914b112a438c86e8715aa9a1c526eec5411f2524ce9168833080a24cca934dcd83e21eca6e5c39f2a4d27e6ae8839d257104d6144841507e61f8cb9386d90f8a04d4b9796370baa2424707926b2a820dac4fc499388020e4417989932c9537161c8899785e6265a6c9cde71551263e3ea898e93ff0fb4a0c454993fe15245074d5d8be259e238ac6c126fe38dc09d81010ede22ea275c71509d6443a692c62520d934763b790589a270fec3da96092a812abe557954099fb0fec36f865d0f69330e84884ab1d41328630584f498f7004c08c44198d8210649bf44958faa291c24a4be3883e1f4c994838c82bb1dec31b81f102b924ee14780188def03cc37b8dfd0db25cbc5f18f7f0e8624ec3b34c41a45a310261fd71b160d263e52386fb2872263c2e786d1153e1cca60ad221127618da5fec3a729610b5615c82d50f6924ee335865d12752f9e9168aea97c71f54b978a4703d52c961478b2497bf0f6c1e88344877f223c2d585d5077d2f0e1f281f5262e0f1e1e3831c919f233c0084b778db21cd22a9c55329fd2d5e2928d3a812701740494b498bf651dc00746bb83ea2b821e1c6bb07852b8e1f383e515c52d1e3018d54936f07843e243c387ce53ac1e189b687630ec4b1b4b45a1ba438c36088e702d2561a592c41b23c12ab606c8ab695471fac4054a9d820a2a460838018922f08c448b8e049503108c30994310dfa24d43e7877905120fec50190bb1bd256b2501c3fb08460a24aa88a030baa028cb5486b701c2436c3da8a6304221d743204a0388460a24501933321b603841088cfc94ef1f545094a55880a549a524c41b05120fec3e2800101c2036c08380190ff2064209ac3f52c6e1054144972f01121f1436c8a492a8209bc09a4a498db23732522c001025a1f1251dc61314ed28ae28f8bbe9447101c111930c940f434400c49b7a45a0364af64999a3b64e5c2c0496981a222a24adc603178124ee15d8135826a1cea109c1e121760af415d828d13e2084c01048bfa45a30fa454d22d15d121de06880d915d920a62fd8a9c8e8f1d1c589482397c62cea3bac4091db91136220844c8c97192c3ba481b94aa3eb219cc33929e50df632d899884c7098c1be44f1880613c23e2c3fb1035090600f82408e970a247024701a3c62ab21eec41b07b9031e08d80c6882f0fbc20b46e18806555a316c6030c591b5621092ea8b730fbc8b145ab87ee22fa2cfc3fb0db21ed22b3c401080a100c5bb4553a1ae501a293c7d5148e0fe424a81eb0ba21ebc36881f11242540a26bca3b167512b66a385191a79129e9168c42892b0fe40f587b0831f063c68244599aa6147c6a3443b81ae106609d87f2878b) (ReplayFast.packedGroup 6 0x438c0ac85fd023636b46d38609277e28bc0e1806502da0c8c0a88a7f0ac61fbc406882f075e0864607868d03ea44ac12f94690d4520be0b48a33105e1a8c5ff9010905f05a4417456381fe328a191c4030856225c43e886906463d0c1d78c0e82b305641f4856286472f0c191941a8ac7052c20185630f86058c43a85ef29b206da43acd2d1c6a36e23e1c87519d9158e201842b03f722548718dad26a2349a0acc15907f20f3c2018ced2af60e7c2018dad0c12225487181c302d2107c0d38383253236fa0acc4032af610a4008814b08060fa444a889721c64414ab581c302d207ec20f85fd02c605641d493490ef6235426c85630f6621343e184db21891bde3c6941a870f0e7c70041fb8852100c44a90e307d2052c44b91052ad6070c0b481a7034a071443e8ced073e107c0a5801103f60e1c178830506421d446f186f38d961b7401041fb883e052c2fe811b11aa13643da875106420c9417881fb07064a6473a9015201a128493e44d98d961b7431b42c99b9e0f9c27a8db4850b106c48b413f80220624075813f050a31fc63b9681195616c465885271a3a32e2142c2851b6a1e7420188191a4e0e646f342858faa291cb9781eb19d904fe16486d907f633b46da83a907d2531c142896b1aba0e8c0a580c5027d0b260ae8cec83d34af4146875d05a103ae0c4801101d607a4164443ba77617ec185972f26ba0fec36c86f717262f1410180c505760af42d8866b07ae24d45e542c9a77617ec6d38e611a4d07a618580eb2b32062400881e905910b5643e82d50fe90b261859599059207441f28b9316ea05ec44a8e1085931f5416442d584fe0b520f4c7d529a20f941fd86d9037a268c70880c5112a225c15d82bd220a21f40f9827f2ba207a43ce82171032379c63f41e99a723704a3a85fb0ea2167a075c011031207a40e88bbd2776173c2fd972f0ba21b64201843b01d62aa48f383e506165adca638cf681d703ac6e081f9184110ee9dd85fb06165cbc9ae86d9182903ae185935d01520ebc4fa87670e8648846e080eb0b7a36120f4c011031207a4169c1d1177907a62f8834d07ca0fec36c81bd0806564c3ce860b073e268c708914b0dc2031406580d7112a053415e90e304fe4dfc444806503d21fbc41696b702f10a1620181bd13463844062889505a60af20dac3d507b60c044214189831200441428885036a30f461b83e90de60e6421d8c6f0c16276410d443b94ee1f5463391b9087506d60088285031213640da8a5503a25442499c3e7113e2f2a0dac933073206d4499cd392a0a2e4a1a8c351198d22161859599110a30f44998c6f0de6259e1f294c904360b7c0c94933aa0a29dc5b2971b18cd2216185959914aa0c2cacc8ecf059254145de45af948e30d4a1c85cf004d0626008828507d2263c0e894a70b5e22140c48c3716ca0ea4166849507462f6a0c4c98f03a2529ca93838f083607444c783a312662e0c5aa83f905fa02a4118822f07ba38bc4e9967304ea062400c878108a60a3c8c6488583a20b0c08d8885139e2d941cf8a18910b0e7c4c781d1294e549a432c7510ee317ec87645af931e0744a538c6f0ee233fc51e8dc10b5e270461045af883650441188d852ce616bc6e3477183a231bca538dca892b275c217428580220a1424a877119711fde00c836d10511dc6615840529d518fe44a88971112441443482f10c7d1cfe0fa8bee892b490c62e42c983a22f4a142c7d505921254615828518ee46e42938688850b31fc14280d9245a20cc871935119621b441018caa892b125462e46f383a22d92368ca470faa1b4224ac2c929a21252368caa3025224d4490875b2cb1125652387d5092a0fe422886b703d61eba24ad5992a4d0b263ea91b306c212541648689996217562d88caa892b319c21dc5b118c90b260ae82c886c3291c3ea8f7f006a1b4470781f0859333b42008dca850b07445ba415d948e1f5424a815d244100460088d8c844f0e64201899305e6053450b879f044e1dc431740318be2259a008cd5103a200c4142801105922f441f48c1f080a53ac636888507460d8469b42c983a20b245de42fb87d210143ce8393112e5c3450c42c982360b0c16483e9080a1e7417d952f1032286217dc00106c2041c545839f111e33b2164c3c317b6273c1d18a1884b321945a2401183a2046c21d8aa517a232dc0088c1e83f30fa44fc401187d2182c202879d0862531c44a8897113635744b590e321ba218c06580d70d820714a118e370276019400186f30de20b2416587f70022202c3fa82170e7e223417d81f9073a096c12c8689012110ee0e8811b177a101430583e9086213d444a889713d6438c88286c1038a357421d896a850b00c414285d4910b182c442428594060a1250cc60b07d217c420283932d461b848a5889501ae04ec87187f30389280e0e88bbd07d21ea430588851a4d20661f481e703d228943fa8818850b10140e8828518da2f44a9389332b4d221610d839913b1175601887b70e0a1fa444242d387b60b4a108c3fb05120ae488b84232aa2084453186fd1566175442649ed87da35924b7c3ed13da1d6490749278b62357a3d4c231045e1d2c1d78107020a2b1c00c4203840620d44f642d587f60b52101c15504051a9e34693c28ccf0e7c8e345498fde2992189c15902be0062109d0e31c29))) (q (ReplayFast.packedGroup 6 0x249a2a4c2a303ee02443ea854916ea2f1450985718b622f2a2a4c0910ae229dc2a48c7e8ae3024452387d50ae21b5c29f8959139a0f3437680c50b9634b4b8d8db88b97080c2d88d328ae3062431742a387d607dcacc809105020a8c6ac8b9f1a161d642f7815508120bcc190896f10f622040628e3d1112224c6a585cb0ae21b5c29f8972854756643534285972639845e241f799da074431b80910d1207dc6ac8c891ace2e7c30582a32ba22fdc142883283ef1d3c1cf81f707251d3e6e08cb9073e1d642d882a3283a371c61082f1031a0ebc71746898faa263c8d986888c6f074431b874f1aa20faca6381be8e9f55541f58d671b820e7c7fe463781221f548d98637073e1a9a376d56d0a1e02643e746a7ac96225c88281be8c6f249c6ac462f9b2a16c46cc45c99a16062468f45639ace06246d045558dae14fc19145499cc232aa1d2c7d5148e3dfa1c6cb5525e62e0a142c41105090e1e1188342850b438c86e937f0d8203d40b494492b720a121a1c40507d2064c5b2952717690c8e30e826285331a341d08298863b2fa41798bee86230e9417e83430d390b3e3b1968e84cb09946da42c9a97a328a0acc5570432184c49287790eb60562162c539269d0a8e3ac81552ba220d4a0d409183ae024214cd011271a3eca13dc39b0d4d02b60568539027109963778ca2812335446d9809118b9006e30b86cb0dba136400d8dfd0c821e8c97e409181220b4a131c50f0a2211bc26e8018812302446e7840304f655ec44b9105112a4374871826504c60b0c1f4811b038a070c151879d0f765c343b48a7b12a2369c69385ef02d606dc14c81b88547100c048827b2af6225487181c50386225c882826504c60b0c1f4811b155629ec6e085ef036e06e409d829982a61fca13dc0911b9e099413184030852004413d957b112a225c87190dd220a07140e187bd0f7603d40b486e70ed206fc2d392b30522433c710924084f702446da426584c602442018429002217f413d82652af6225487190dd038a070c07a816905321eec3b4896d1b5a563469342999b8e4d4469c83a905fa25b454b9293225109ee3058df084cb02446768db52d6e36b2131c0910592328a0fed1052d4e06cc2e2831082b3581489f4091812210a4008815903fa089e11386cb0dba2494490823d8eba3b12113d38f06bd07f61f481fd080610a4acc842b112a225c8719105037e184c2ab823d029606dc2e181c302d2089a11ec5570bfa160c4b0875b1249089e91f8779124a08663b08a0083fb17f4657877f0dfa07f417e81eb109a1d3c36e892483fb100cabd8897220a295c0df414f829e22ea0dfcced2ba2369a0acc091085200441f481bf02b107de44b95611b4d056620181f72af622546938159194507de0fe9545080655ec44b88991002226c43188951a4e328c53d8da70bde44140db814f02a621c4871856314fe04043fd82190386172416282f9044e303c3468a2304461bac376825b03ee18ba113c11b048602a41da8322843317bc88281b702a621c453f8219181e1a34511822327861bac376825b06b607dc2aa421982d2052c054947a83fb100c3e1842b112a438c0fe81c50b9233b46938993194507f620187c30856225c43e9105112a220c2fe8a7f19da158cae88d271b4e0bcc2ab8219029605442c1875128ea328c0fe810113261e84113421990fa44140db81b3063a0c842e2829f05320a8a0dfc09107d2271c201957b112a21c48718caf0dce1dfc30981bd043206fc90a8169247e0ab210cc4032af6225c882889510e232bc373877f069a184c2c587b7037a295c0c682ad05020b3c07f810117c6079411082f1071222241c785c90b8a1e7c37081b70372388c09d80d50cfa233c3bb41fba5fa1902048c091080607ecabd41598502084a048c159085200441f48091047a0e3c201826302d255ec44a90e30431098e4ee83f926020bf4a78841f0bfa52c49a488d50c6e4d2c1ef8263035508f61fc840308562254871823d02da070c0b4924512da1d8c417423d912a438c20183a9047a05a410c423d85fa0fe420f82652c1a52c4009823c84cb0fe420f85fd17fa0e9c980934904ca235426c8f22812310a40088091071a0e3c1c380a9046258cc13d82750cc21904148863713790e360b6840307d210ac872840301220fa4215889521c6221444c88011136218c2a48ced1b5a03d41e781690852004420f85fd122e1a340fa8df504b61d4411089fd071a13643d6491781ea0f447028c0e8a93100c1f4842b112a438c44280f50a9233b2442d3bf1b59152620183e908562264400889b10c610a400880910a9236b2417c5fd11aa0a4431b45498bfa05a42a4841f0b6220bc607868d03ea37d412d87510442378c867838d0dba3d4243ac6811e222ffa417c5fd11aa136414887b50ea200d46fa868d182d1526118828511aa0ba2048c091073e33b2048cced08060fa4215889521c6024410cc1c302db18246d6409188060fa4215889521c636b49df840307d210ac0b6856300ca29fc6d683cf1136218c0ac811b043205440a68003101615241d78c0f0d1a07d412f85b7012115262b18a7f02d2107c1c18a33044215246078bff1e651526032811b048602a4191c5491ce908667a183af181e1a3490e938d1e9105b6214801108060fa42158897220a574444d8863112a) (q (ReplayFast.packedGroup 6 0xa167dc9415217908ce287918b08da22e2101c3cf25c1005e00b8013033106560ca8c751985065625284af09623a4a0b6cea1093e3a6a075c05508ed02b600a8c7a8123000444781071281004604883fb002203ac88893b9051a07ac008809101d626ac36c853f2662015c07283fb27720a2c13f91110cd607cc3a891172d7202b410e80a90272074407a933f023201e409f959902da334c6858195173d05b61c983e9112a225c871887d26fe2e0ca3a8b92827f0f5c1ed83af070503ae0eb8d5103a22ef4048801101d604fc1df816d2a5e1f1406280ad080a347410141e981361514279413f9aa204fc169416d8db232b405483b503d25c52075c09100221b64056879d01d61f140628a452b3207440b685fb050a334c6858b9f0ede0fb420582f3046638da142cbbd015a101410182a3015a101400880910db21e741f282f305aa49d2101c9a31a3d05b604880eb03a2004452287c5018a05b41428b831726080c5e24285815a0a14151c35119c90a162e580ac84670b5448c40eb83a208cc5cf80eb176908ce6a8813f827e3632075c0eb170507de2fd875b0b3d00460eb8010837f17ec68941958c1627fa008c0ad0f6e024431a8010815b02b40fb416d9a163564acc828519a502b60e880ad01220fec0b68233177a02441fd80e50dc6445c651809102ee10a43f483fb01ca1b8c88b9111037e58243b195b52a5e349c3ba96631b5a226c6d98da70592303c418819510c61a3412d85bd03e635dc15f85392b0a27c42329330837f0fa4048817708521fa41fd80e50dc644443a894df054656643098d272cc6225444b8ced21c6441443e82f3063e070c0df816903df1b4c91f416d815a537c2148091002205b45e98da11a7217c409f8399061e1f120b6c429002202443ea972f27761d442e785fb287205b409f8d1f1b2a16c45648d990a4e33920b6c0910faa5cbc523843b03d62e0a056c1d101220fec056816d222205dc119842901221fa411a8189995e271c52b818882db10a4048801114920b445448da0815b02441fd81ef04662ef4048817708521fa411a91110ea20c8465880ad147a1752056ccb1196e05b420180e507d231dc156839f1c221b8444a889921c620044428df501ea1a2c43a80ad19250c8604891110ea20a8c51e8dad0b62369a151c16d01ca0fa46d98dad19da0e7c2d886670dc230746d3889901ea20046fa868b10ea02b46bb41ef885200440f782a305a310a409f82d28547291404841ef9b420d843174189a6ba1c0a0a7c5391436575a048cc5d03a202440c496b91aa20e1c5de858b054602440f781890dae5824190814f1a3a34b20a7c09103de0fe40c482a30f3a101436b8819071a0fbc8a7875d0ec614fc68e814f18fe37a4217843917de0e3c148873501520b421c6c3ef0502065c44a8217029d0c8604881ef03121b5cb048da7012207bc0c483a906be0d342c582a307f217bc190838c86bf0fe48a7875d0ec61b5c21c829106bd0e3620283ef13d610c40a7c5ef07de225444b90e3220a4dfc3609679036e019406a80c9029d0e1e1518405012207bc0c486d72c120e341c38cdb2b4a38da1c3c1ef07520e1a1c6c57117890e1e1518405012207bc0c486d72c120e1c6dc876d27ae0d5c48f83a3100e305c0cb82cd19550e1e2f782a3080a0fbc0f783f9064216c465882cd092a0e8c60d4321880a0fbc3ce8281032e531c44a88970c7e06dc87190dd2e1a03540648714854707bc048818907f208ce4e68db484331abc4f341f783ae35420c4c1d71aa2075c0c48d8c83df317467681d703a235440fb83210122155429f838505461b5cacc81ef07720e1c979838d17de259c61041ef87d60864a6f842d112a2ef486e90e30c160d5c47386e10ed2336c119816903de37ca10cc0a90a7e0e14a6f8d3917a638d46e396630aae22546e7821921c6071407a8139018a26d40a5919b0eb600d421c8290854702440fb83210aaa0a8c1c2c6d707490a8e19095991b6a0a8c6da832118fe364c5ba42a38f3a537c1f5842d112e5c3444a90e3113e265c1c28b9305ea0a8a2aac0910b9206245da8d932e36158c3688d9886430744190445f8bf615521c3d1d121e50c861908d5086875a94078836d2b150c8e0829466864318dc190809103ee0d841f585fb294e0e7c1a186d70a7e0e1c1918b55126607d46f4855703de226c4cc8ba910c63ee434784b104bd0c8e29f839f07d6182c1c983570dc2500c44a876902d21b9c871830326fe0c8c07a89e119450e1e04886d70bf6117c65143438c6e0e7c1908ca303122ed4554838706ae0d0c44d8c090442218c0fa878f04b518de190809103ee0d841f585fb1ace2f4c65c8563294e0e7c20d86d70a7e117c61081f50856225444b90e310d2373c0e281c301ea05a41818323013608dc09c82e5018a54c222fc53f01520ebc118822f290209d419186950026087a190c45f03ee0c846a84549879e2d4a181c30302b64f72190c09106c236d43ce955505020d341f5889f2c96225444b90e311125c3417a8bbd05470fac9bf81fd0d82040407f80d5117507de0eb81f6850b0bcc4b741f799da07441f581f72b320a8c1428d591ace2e7c685875902aa0bcc3b783212be621ea142c2a303ee0a142a485cb9552364c44b95611a59152669c8e611b810a8e04887d5054615246ac8c891426) (ReplayFast.packedGroup 6 0x2f9c595417383a605cc18c83b5084218540c391b7106227940af80a52c3505ce0e9831910ea074c53d887b0bd605cc0d4832909ae1d1c2028c3b0a42434c6274329871e0fc453d85eb084246dc0e9848b06520cd46348ac508161dbc703433581ea0fe441087b10f6a1ca48fe432987f210840d68329066a0f8416b897882e721ec21091b7021a042c189883114f6061c0e981ab0a5a56bc36d830f02e634fa12bc25720750fc653d85eb106210848db810d02160c4c07a81870c2a0fe40e986190a2e152c1f8852d035622043968ab10ed2223c63496cb1589223e1fc872d071e145c410472d8f621cb43da482194f617ac0c38ab10ed21754aa1882110ee25da442c5bb1889122e2458ad7159e2b5452a8ae091030e3c28b83f903a610840d68329066a0f8416b83730bd6122c2dd8ada89172204245861a9103236c4719105100e51642198bd690f70d7c43ac1d30c321fa443a881b296521d630c88718fd20fe42fe91a50f621b2c0f54855959a51445b448358296190a417c841220a190a40cc28f020a137406e80c29013180453447c388461f043bc87c28ff717e4b6496d10a161fae2ac81ec8fcb17449f347c38cae53923d0c65705c91e7e8e689c515bd1b4e10686408ccf57dc33383db1c2d199e49d95f68c870fbc2f581b68c7f1a5c01040939e323a1c049902a8417082c626885c8ae30f6c18082e78c820b9a293c421035a49940f5834489675974a2e41759eca3e8480081751d55122e3018c1287e321541d8c4b30b450d3e1f883b086430a241fb848a810302048a942c9851e442a04bc7d92371007e2e585710592007c2e584f3012e0ecc1f881d72d722cd42f595152d3a0c84aa9911d108257c4629432196c60c845d942c9812e13cc2e5801f05920d3c0eb81c70b7646e46dd434f8bd618fc0eb8b3485930fc45e681d700472cd40e3824116c64e7c164834f1765007e2e586430cce075c04b84f3003e1e7c1d987e32e42149c01145e98d32134a011c4e301de17a488e8ac50da603649168ee510664414b1e802318d11e7e0eb97210a4e007c3cf88db220a48b4353479f8bd226042908a8e8ccf13cc32185e90cce447430285cb14f6075c00f879f0b762cf23cfd12111b6441445446678b96190c279809703ae007c3cf8667156e4e7c56546678bd2199c5b3895f16d1199e2909457273e199a3cfc01f0fb21dde27180ef0c3228ac2a78ef501a24e4455b8f2f0891190e32185cb2d725c843f246438b96075c32184f314f617ac2dd8da90c7e2cca321c5cb09e6025c0eb86428ddf1bbc5e04643975e5ae43218a7b0bd62a3c4af87758b762f1a321cbaf003e190c5ea8acd16d214ac2f59459220a29ec3a7c8db1301190e30986428ddf1bbc5df474da486316a398c39907462faa38ac5bb18b11b6e2dd85bf1ad51b4e2dd8aea8d5f16fc69e46a78b762d82344c0ab1b2d15561f4894d13f610c40a583bd0aaa2252333c60317a918fe29588088b9713cc2e5863f1a9e103430285eb07d225342188895112e438c88281c5219259e407f8101027600e4333856502ae209453c87ea8ccf16ec6d2463f8b961754279840d0c0a17ac1f4894d0862225444b90e3220a0714864967901fe040409d803914f616ec1e24637815604e21e2ca75078918d628f8b568c5f310469d45d594f623f22e5c0971776025c53d8ce28b930fa485945ada5062b0a279c4f318e115c60eb82408ac7057c0d54555a1c650fc51944f3812e13cc5b786050aaa075cb9096b90b6a16ec1208af319320c8461345558c0a075c2da855514f6071c8dc455594a216d42dd824115e6251461344f3812e158c2d685550ae216d42dd8ca9072628f465a8d1d18f905ae30290e32c7a43240e296a3229605ac27945b990661e44af945ad8b6a16ec5b98a7b16e105761c9815c8b27011c0104563812e15542b185930b6a32ca2c9c6050b6a15c42df85bb192232a4a678a3d1936261463e45718b6a321a2b1c5b516e5155653d890089e700e43f9427987f256a204bc279012e074c641427984f2025c0e98ccc86131d34184449581a2033c618443b9f1a40e42c9905c84f3074413c43bf87ee0ed4507427983a609e21c9c7d5237109e604b82790632007c0e98527146e03d41c6c5eb070f2c4c6a98c430a5623a213cc1d104f10e0e2da8d4086a31db46844279812e074c589827906a2355213ccb131aaa09e400f96811aad09e6301827918861394a2b85bf0e8e16ec69e89f31a990d462f5835084f3180c621828128ae16e42d685b30e8e1adc6a682791a790d464af8d5286431484a2b409783a2025a169c399197d0b4627a8cee857f039436d9675135505761fc815c812f0b4404b8c7082bb1d948dc914f0fd1025e04b82d115e1025e168815d085218641698097184a0c8421485eb21a643fca2b8a39071e180415f409787f21f544e68096864314ac65242d3984a17ac16942d186422bf4190815d05a10c8619084290b6a16ec2728a7b16650c86190815d8b6a090204bcdfd01e6109407783f9035a05745238527298a25f40f594990f5e55dc04b95aa86430c842f585bb21aa3162190c42914f60c662da84e4861f16fc2dd8d7e85a71cc486942d18bd6435461942c9850216e215fc90b09c90ab629f80e50db62a1c4d542a39e960c5418c8fbd28864142146c5f91bbd)))) (q (q (ReplayFast.packedGroup 6 0x18540c3923f0aae168c2fc8349035a597cb0296c924fe44ec961850709ee56aa1c9caed0a42315a1afc5eb00922bb462b8c3913aa186a1a7c16108de21b491e434983a22cea197c87716610c4630d852b1a510b36b24832f22a909667c1858f2059095e2908d8882cb16ec0b285bb03a201245998c590bd643fc1cf8ce8844f0fa44ae4217809230ca0b9c77f00fd05960e98d4c82bb57445808e1f187101fe1d7943c802f005cb52915d01e101ce028956c80930c2c02485b5003d0126024807f04ae01cc51e8a7b04b20fa4214861902ca0e4c0ae82170b6a154c5c8416584ae01cc51e8a7b2c1246e43b283f90bf605cc21481630c32059411342598b6a2d8a12bc07f009205cc0eb8b9a82e705cc039831123710836054947c80ff01cc51e807f00e605ccb0483930f0e47ac0f8407f80e628f40b9820d00e601fc0eb81630c3217ec1fc876523725824113c7e9084616142c191db0cca175c2ef85592c2e0d2432087d32c423f8c37289571032234c0838e40841b01cc03f861902cb0ed40eb81630eca46e4b048e3302ca56f45ef87e907aa0c0417f820d0c82210c1918a9082e729ec03940978892351a03fc0730092186403f972103bd01fe0398605009218640b9918300fe01cc1da87652b7a38cc180820d2c12269c0398a7b2372071c46c90e326a2236c882807f076a1d940b18bdf1c660f5451e8227012e3412113cff504ad05ce5258157299e192a0abc81b1495040e17e8e2e80e71c540ab8103009205ccb358a7700e613c41af9547042e48b4a93883321ba1e44b45407387f20ea416d92450eba0bf4a7893011bf2106c039421789e22e5caba8bb682e7491c32641578092040c30c8157085259ac3ba83c32a8e089c43841578092040c2f5864d2cd6075c20a834f151e01fc0ab945104b2180c419894521ba501c5ca415780922f5402485eb1742075c42a8acd220a14ac3a741038b7605cc0ab821707de0fe44a381e7059e181453890c902d20b341af830f0db6040c68d430f880648b42dc9526859b01fc1668c68842f055c1f781730b760fe40f38217059f251c201830f167e02ac4e583a307320cc4a0882ce842f1edc1f7804905860d340b58895050d079e3ea85ae82e7055c9238d57248e17520b5c5eb128e100c0b581e7042d055e0b982c3061616ec06a410381560ea416d81aa81ab251c2f584030c0a55ec4a68895112e438c88290c9038a5a9c032813b01aa03240ab8103102e20920b9c1730b760fbc2f583b31ab6370c0eb8415167a01fca2882cd1066578469743b38c0a251459981d71a990d3e3ec81d7069e01fa0b9c30b02e616ec20185eb0c0a55ec4a68895112e438c88290c9038a5a9c09d806501aa03241e241738c0a16ec0b986050766075c6ad8d570892089c6a443b3962a0ecc03f4173a8ae14ac08d817318d60ece3ec834e86334904316428789e210c212cc2312ce501fe03f825902c658243b293892c05096661d817380fe0fe4143817306320ecc19a840b0b76316430294570a560962205c6050b6a16ec63189451b750c662dd8d4d128e05ce1fc807f010e012435385eb02e6033ca2c864d10720ecc19a881f0b5a04aa038c07111690a1e17e83a9050d09666d49459147620cc12c8daa850f0b6cb1440f981f20a1a0b9c42906320e8c0b943f181a2033c5ae41738c9a1a9c87f8a8e80ff01fc1d98172866316ec60c42cf8b7634c210ac5bb1a0d01fe024861922f2077c20a84430c32012410a917905b6066c198807f059e0c441f88fe10d3a18cc3b1865b0f062ac4b4743f18b12169c1d887832cbe173c1809128862316d40e342158c3201248bc81df082a110c30c804903be012430c917900fe0cc418882152c4a1a72188c41505fa37e4922930129e21d74039407f8c3201248bc82cf066201fc0b182db063217ac3cf898111b243746098e370ede16ec5f6407f859e0cc40d58049062201fc53d8169063217ac3cf8981107e23645f890e30d810c662dd8b5080ff1864024917900fd0c460d5861922f20bf46fc8a3d260206348ed81df0622454c18c43358fc658da198c619009245e4198963703bd0cc630c844480ff005cb0683d505fe01fa18cc4d117f50b6e17e8df902ea0c4a167c0490c320a940ef407f802e0664b06958300fe4a2a10acfe1089a08542c494da84af22fc69042158c3215443258257201d05f6302895a82eb06c459241738c3201240ef407388a62a52024c1d102e605d403981a903a61864abb810b06260fe42058049014a0cd418c404987f2042c039842129ae58a4720857100921d8c1a3417582e605f4a6681732a0a05f421081ad0c32042c0868313064e061c113833501de153c40d817528ba362c91286fd05b615740109483198905d619a8a7b044e061c086810b0626122c1da94d7037a1de410a80591f7205d489d84732c8a174416741758b16124423587c302e90c9e0e9831882fb0fe424583f109ae2c840be818303360c9c198945d0dfa07ac293834706021b4a198cb2107f2588419881eb25950cc621081ad0c8a0a3c4be432796420fe421086670ec61d7432084b2842b10840d68331064e085454a44d782160434189961a89170bf40c283a91bf22c84b0d810b0625102e17e914887e3061c2b1833590622e020b9c3f902e60bf41d48df927160a3c18985268653) (q (ReplayFast.packedGroup 6 0x16d40b582ef08e2118429c80dd09ba1432177c5bf1af105ae6598cf90a423722084c0d5088a0494084856302d616d41778c4b18b60f16055853908c213342ab86132c3e11c4242815b067706c41e242ef8a4a27ea0b5c3e90c0a309427a8c608213049422285eb146227ec44b8517220a59e4062810902d5093e2fd858282d718dc1de41098bd628c444b91052cf2031444a90e3219205a4201894d029627ec292851707d2181426b95d7247a13d423685b51af635d42ab86130b4a1de449086cb04650356222812501aa093c62f84030b6a11240b581091a52295c6e58d9a8213108c1f484030c0a0d341c8931d0dc2549c44b81691b3644142ab8613219616940a585bf0ed21de46758d6f142a119c110810905dd05ae22485eb0586100c08d816b1a5216bc0c68a970ae216fc554830f0676002c44a45af880653ac6cd416b88060e440b595271b4515c66d189d11845093e06a8445024a112412785eb080605642b88539073e5a8c062892d2bad15c62da85bf1b01093e22483e90806093c0558531873e272a127c5b5103211242fc82c3009218642df8d811b0e155c0b58d15031a0c0c54b87e9051a30043518999013608dc12740d5888a04942b2853101aa158e1f484030c0a46b48908c4e81ab17ac16184030c0a046c06a83c31462253444a889702a20534871910521920714b3c8a5f0fe514c622281250586206426b85b518b611c4295c5bf1895135e2f584030c0a159408d80d5146227ec4a68895112e145c292814b02a20534871910521920714b3c80c50fe6575c52644718156118429c961f099a12141b64445824a11c42228387821a16d41c3894d1776266c8d34471824a04340248471170a10942da8bcd0bd605645ea839f0b7e452c4cd8baa88e31114092810d08a6135c08684710a4f05642da8bba88e3101423844d787d217acabd894d112e052c8829679018a135cb0f91a689af20248d785170a4a575c2da8ba6894704345d74471821a2f02235c0c5039d114e0868b5e859f10cc1cf840a854704343264125824a23f210bd0e321ba340c3604125854611ac0928471042d04962018453024a128c16785210a56046c187840309ad0b3e20182cf0a4e14ae6e58c988a4f490c6c444a38bd61c2420186050236138c25185212d6e5ac42df84b389662252290c5210f3a0fa42f584030c0a065ca638895129a06e487190dd1bda05440a680c9219207143dd8591020221bc94445219b8a05aa26bc4d7112a5ac226bc2c30bd61c24201860521c6437486487bb0b225ac42df84b3913a002cad8416b87d24c740b588948947138c09283e90e12100c302811b059e327c0cb8895112e27ec4a690e303fa0714064810114ea285c461848b8b7e14c2167c1e707d20b3a005c3e921c605ac20186052192002c0e2446b8546114c2358471824a3162235c2a308a604946d4812507d217ac518889713f6441428b85250372031431b8d72824b100c092400b80ca14c445e88171056002a229c049236911362da8cf2889301246774445821a10965df8baf07862d7a205c10d05090e1e2008b6e869310145e04307821a2dbc5dc840102490a8e0868ce2850b01245bf4225844a3114ae88c2c844b48b43218d4902aa332a0f3c87307a2079a0d6cc4517ea07d4142418382ce06bc95a41658546404a086c1d3021a0d2421281d102ca06b42058a37030e155c90487bf10f217ecb88410d888a074407783490c2e05942fd9505030604342348453044a03d4224863d039203cca2e955d06060c1c50f89c92c360e3c40d80490bd60e1c2198897220a11347d88969165223a4627444d99de33841e18c32864f129c6a342258c2e114c5908645051e030cb48815789be00d2086c16506925414193810d0aae44ea086c34902ca11142fd81832a0a0744193844928ba0434085836d02ae012cab1863d08ee08bca62415783a208943008327088a586c1c7815711c6201c21983828893185c0d68cfb0bc6156c2ac863d08e21902193c44503a2206c30c854f01de0d240248a372aee2c841128185034618040ab88e3100e112478f85b31459060e0e884450c320d24a82854f02ca17ec1938183021604341b68ceb0b021134a2f4183946e060c590432782ca0744235810b021a0db4675832688d705940e88349088a1864a82854f1036012451b9577164208940c2819b010218042c281570ec21d6c46d88e30c824414403945d298a128c429862e88a7056c0cd89e4889b156c296418383060684a2f444996262bf498e8b068817074419343c58bf2178c26e828c8693074c0b285b503a2139422283c502ca17ec2da81d109ca155c30a8187247e1da422283490c0601242f584492bbe3c6c20583fd2cbe1d1c3dd858315c61ffc48c44498c2a061c91f81ad0aae168c2fd927f227601f405f84e106da18e4414878306060062222c1d302ca07442da83b309c9102e0c395df07fa381a1d9c5570c2a061c0d6917d09b600d4b0296c9227624acaef83cd1bc50d260e981d1076616d4272816506920f1630a8187247e155c2d181ad0bf649fc1e28f1b060644ec03e80bf0fed0f1630a8187247e06b42ab85a30bf649fc077965f0f06160c2bf86330c72058423b89c909c212dc05f95aa8767074c0b281d10b6a13942ab83b31e3644ec3619604876705942da81d109ca) (ReplayFast.packedGroup 6 0x4060808abe832f2dec8958b4c81f3438c208937f01f222220b5c9db189d05661c9835e82631c542dd8003021a2ee409881592d72181412b945682b316ec098810d177218144a28da8826316ec07f8b32825b1bbc5b74101975a2eac301894481ff075c00140dd97462eb41038b6c8193335c2798cdd040e337a050c3c70541026e1e68fce8007000c08681011736026c07f80a080f316d46684003821a040403c8b9b000603d46aa937f0192210204dc0790202043415780a1000603d402482a3044a20cc871937f038a3554204840d1906263c10a4079821a18640ef80dd020202840018049013614fc07a86d700160e14096845f00f201f46aa83832ade4382096c5eb024a04b41f68d5526fe4384420876906a244140c081b9168248fa096c5bf1991026e06e8101021a0abc050800301ea012404d812d020a0714420910522ee353204dc53f0262026c56c41318bfa1b5c2f5937f21c2210442387691a7e355c4429105123a5a9ca1180c50dce1444287873509724a32083c5bb199d0416208840d191502862f58101021a0abc05084590c36236c064d105064d02860cb81011aa6028408080030192145c0b580ab0b76353423084cd078a4a82064c0a101ba040408682af0bd6000c07a80491b7a186c0e083fd0776102420688db02d244140dc81b7018a052c08281cf020e032429c80ab2ba2341c0d68231075e5204b19813f0d2e0b9a064c1010191041e27995d11909041606e85eb000603d46de8101081a028408282ef02b20e0a082c0dd0bd6000c07a8dbd0776040408682af0c36236c88281b9018a10342048049199a57446428d07026206b40548231075e3b02050c101000603d41c681011aa603742f58101000603d40248ccd014205ac6218d5526fe2104417910502960554b53846b1a99028606e8101021a0abc2f5800301ea012430c8dbd0c3607042088409081a236c0b48c491a1a322c8828105020e5a9c66a836d018a0c0c0e780190fd202842378ceb0bd603d46de84111a8a10346458107091204c4b9a40dd820203720cbc10d22e105fe857909109da3bba080c10d0c32077c1f4800301ea25ec229810d0202000c0bf8197175e490c5b74197821a04140838b5f021a0a140cb8a77131e2e3c1ff83912a4e16d45d94197821a0a141f48049234e052406c8bb70b76154cb5b8bb1171a2ecc1b68125105200620bfc10d02021092096c53f0dae1f5452389cd12b20f3409686ec81371bec04d412582fe0c0a080c10108160e1c1834101821a2d7c086804902022dfc1678897220a57442938bb8820317ac086804916fe2f04202957b112e441486596792ba2052c06291a7039e2ee204dc6d70faa1cda049c0a9290100260b4807e8007043430c81df0012026c0018093024a03fe02486d106c233346a7971b1a0903260248ccc8137000c086809b019201246aa879d1736104462183ef1906351c6668a35094e0a0406c88331072222487190dd10d60bd417b937f1c6e508c150810101fe19d437889ba81930024001809b1aaa17ac086944f024a351c2538833220a16d486e88db1a9e508c4b8861b0aae44dc373841b0a2e12b4a3380ab0272173c1a1409b8006024c092800b0d5d025e9eb8d4e801714fc23085f90dae2a141624009821a2e6c001c093024a002400580970136000c06485b50da21d32064cc2509e6100c6e54003989e0fa40f384030c0a1c2408d8049032e27ec4a68895112e338452f815121c607f486481c50192000c45e848a83cf16d43688c9a8137002c04d810d16de490c5af409b8012128a04bc00b0012025c055810d0ace0c3c1f4809b0a62079a04dc09b00923382187c049175e052406c8b5e83cf012427992431865025e005810d0ace00242f591a70c0a025c04d81e70c36146464792431895079e47188072d61026e64b8d910a42313a04bc049012d002e04981e70126026c0048545015604e40628491021a01240a484030016064e1f285308017012408681490c0a0b0c384811b0bd659e4419910511b6186c0058c33061e33c2005cce70b6a002a0a4c5eb2cf2441444b8b7f01ab2aa45e0409b8012026c0a4852b07d2100c2df8dcb1ae216d41cf8aa901aa35b20a4c049029216fc61741498b7e337c1878cd6813704348d34009812604941c28008812f16fc66c4009812604940048097021a159c29f8049013602ac23084d50d3224bc1cf83a317c904261cf8cf081371c24024809b021216fc66c8521189504262df8d7a813717ac30284e3023613cc04d85b50b7e12cc554409b8b7e325204bc125012600240868567234e25340a583410fd65872004c0930a7e049440c809b012e17ac302853f1032002488288db0c360fa444b949310660b0c2718709023601242da85bf0016445206ac8950632064a04dc8190a7e04348d380978156118423884cd25321fec17486f9006900262f590cb2cf2052c06280090272026c05081a100320c0c2ad814907aa0f6cafb409381aa354c049810901aa025a049c0d5024a024c2da86af078a353a177c5bf1901024e2fc84e30aca046c30c86af092202ac230853909aa1fa454f869d0486024a04bcc430c0a025a0b5c5251a79042606a80dd821a2e6a06ac10918be049422280d50212012406e816b0b6a16fc6bc83c51b5d037606e816b994a490c6c740dd8bf2))) (q (ReplayFast.packedGroup 6 0x75c00585b5003e333400584f301ae032c2da801f081a181403280ab00060fa4497838f01ba33840728539027203d487440dd881a138c2aa40d781ae002e0eb80dd0232019400581930b7602ac0708d4d00060704072814e838302ac070840d0c0a17ac22c861b1b7a236446d80f521c644140e18fb12d5e05a4062814b027216d46a78613278e12dc675411983ae019408c80dc8327013400141198156320c070c403032503760eb80cb001601940e885b516de2e6c2dd8bb90bd61004b588897220a5abc0a588b710fa22541cf96a3018a0fb400181cf07f617ec5dd8baf28d6295c2ab8a2b12c611545c785830b8e13bc17987510d6e0c7a065c00300160194026c5450541002e0eb800b000618643f480cb009a13cc2da801f199a18142f583e901ba34044b1851f02ee339a06ec60505a10136065810501ba355400580cb020a037430c87e9000604142f5817708b224440268c8281bb019405581928197002c06584f301ba16d42e540dd83a22e145bc85c9170d032e06e81190196103c070411983a2159a06ec00b0c321fa400181770bd603745a384590c36236486e80cb0f7a0134070c1d116d50376b58889521ba03740e88bc081bb180c3de81d10259032e0e88ba08017075c070800b0b6a007c666400b81ba019406580e10382000c36c83fb037a151405585eb001607bc06282bd057604e41459361023207a42dd844c838306f42f580032d0217ec2cf81c1018a33340f7c3e92cf2531c67840e180ca02ac0658105032616ec2da8d4d0006019418581bd0bd617ec2cf81c1018a038406d8fb11aaa20cc86e8d4f12e238dc09287692b0a00620e0c6d907f6151405582bd057604e41458119002601f42f493388197075c06580d781ae03762da801e81af07445bf40cb819607445cd40cb8616000c36c83fb0195002e1fd85450016453c156935d0d321c1c5bb40cb80ca151400180ab03a2052406282bd057604e41458119002601f42f48a6681931f042d2406580ca16fc06580d70192181400182890bd608d40d689af077a186c471880703ae28b4b318d3c8197075c2df80cb0b6a007c66c40cb8b7e34f406585bb07da000c06b86050b7e01942f58ea9073e16d444e86e1118a05a430d8d750c2635cc0f783bc81af019400185bf005a17ec87340cb8b7e03260e88ba480cb075c00180c903a216fc06586190fd201946a28bad0806035c05487a9125e0e6468b40d79b0e1a8ca108c0280cb032c30c87e90b7e000c06481d1051201945d280d7135e17ac06e8d1d0ede18d48cc40dd8bd6343c28f84111c0e1dbc68840d7800607445d2828908361ea48b090df01ae225411b851f12824da4ae38d3b1552335a032c00303a2350c5d583e90aa6101468a809100c903260eb85bf1af616fc89680cb0c321fa4001811b01ba16d400f806502ee17ac2da801f0c0603241f681c1128613d431a41c1990232341cf82fa80cb350c66e806502ee35ba06ec0cb0c321fa42df8003038207440bb80dc838307445d540d78c0617ac51440cb83ae16fc00180cb03a20a242f587c5148a26bc06280d71a8a2eb468b84032355035e70485eb01ae344468e876f095a381a06bcb991bee2e2a065c1d70b7e35ec2df81d100061b6406580e50a7e07040fb8232819744b45d28d3d1ad216d400f8cd900cb34742f585b507d2180c3ce839f15525a8c8a586e11712225406580d7029a01949448ded10dd0a861fd86d9148e1f5401687af0e76173c32e869903d60084aa0874307ae1f3a146c1e9136d0a161d485aa84c71b640df421187ca4ed20d6c423035a55441088a9d0d6e1b7c0da80a321ed095e19d828c844b0ea416d42158bf2098a103c3ed1c15079e1ed8aae8203176408041c18a7e0afa082c403020906b6070832082d70fd419a4135ad7204d20acc4f318ed007e185801e828f051c18441318c1629c2086c3fb2b7504062e9853281ff123c502404987ee283a011c7d71329000e09885fb0006008c02489370b6a316a024c1010046043407f860502b20124574816b1865043600196b90b7e03fc098810d004601242da8c3316be18142f58ae90656312c30d88db220a316c4cd96ae820304345af8023826217ec00183f500461f8c0804023835a03fc01185eb0c0a206ca2b861b11b644149168b28835b000cb5c80ff004617ac09881ad0c0a000c02481c103ce36dc2da8b39019e5164a2b8cef1b5e20cc41c8837220a581487190dd10d621fc46d87512346501c1538311194a50cc3cf41e78bf224dc2da8dae838303fc01183ef0bd604c40d68605000601244a281e7038216d457e8b352c3e052c0cd81b7106620dc88290e321ba21fc46d937f1c6e508ca0386f70c3603d43b486e715322c1c90f879e83cf17e449b92ec8383008c302894501fe2cea0d6c0ff0b7e008c3028003163a2514a2b8d792d72260a0cbca6f1f71008e098802300060fd43f185fb02031ec4a15875b03e1008e0868bbf0262008c07f8003021a17ac08087d91272175c2ff85ad0eee251430d8ac111b658748828834820303fc086895b128a2b0a011c10101fe000c098810d127217fc2d6802328ae2b2a011c00307ea04c42fd81010fb203fc08685ad1272360c2ff89370092065c9bd81ad0b6a008a0cbc3f50d4650240cb868b2169040608680ff0b7e04020d6c9451571) (q (ReplayFast.packedGroup 6 0x41220ddc5f70021034e0fa829881430ffc98e839105e65a8c44a85c51111014e2d6805301420e0a029c5ad00a602862f890fe80a70a5c2d680d3038217c4050815507ee014c08d829709c603bc0e080d31d9102861f580a1037516b608d84ee88b3033c06c8458865f0a5c067832e80ab0154597440f8cf24ac202aca3f00aa5af2181c52301a23b0a17bc5ad0606103c17b45ad880a100417743db82b257441ed44b38ad612ca2b8ce6107b5102e2b885ef081516ae1f482ef06be1ae41ea42f5ab460bd2212c383084a39841fb40e18ede0384a1783930b3f170c869457187d2568c0db8563871a05542054555877a0c1ca8984448aa7012c92b453fa34211d402581aa8a730c6418f8335061e574400fd107003d14ce22481f908110e5e1f2839728e2261a298ca2f0eb627ba297d59d0e321a343f842fb822e0bea295d06f0a56420c388907a8a5741bc295870f20f114ae386906e82db05b425884af09323a720b6c16d096a128485042499fe2092416745278bee33f2000c0010e0a42fa292c3a921f90f7e1ef8dee8a434fa423a90f11bc5105e0ec8b38840f0e4417982070bde105c98e451f8bee44d228cc5f7225d050e82a81432099143613587a089e75b4c25584a120390f2e1e584a1096a40ba04bc0971aa90e9e2cc87490bc50b6e16d93ee82070e9c08140a1907220dc435887f0141122e3b783d488d7482c14641078916041c245839901f611aa277c4e7029e0e7c11244e781f605d209fc41b046206142f69651027e0c14085940d162e10e2105c20b0526006226bc4c7009611e2259c4a9114244c4229400f8aae17dc3068b0b001e2a8c2f186ab001a1f1a000c001247109960008264863b000418e449b8002126a256c0012e39129e0008bfe80570004015437b80020dea251c0011415122e000959888e30004a68446b80022c3222fc0010a5d11660008b2c88a700042e0444d800231fa224c001198d11160008d1e884b0004685440d800234e2205c0011b2910260008d2c87ef00046ac43db800232aa1eac0011b810f1e0008b92878b00045c143bd8002352a1c9c001186d0e360008ce4870f000467a43838002334a1afc00119fd0d460008c3c8687000462a43418002311a19dc00118c90cd60008be8866300045f0432b80022f6a190c00116a90c7e0008bee863300045fb431180023082187c001182d0c260008c08860f000464e43038002322217bc0011acd0bd60008da085e300045a142ef800232e2173c00118dd0b161f78954857f0afc16282491f1e163c83342d184a609347d742cfa00e3f54122907c858b3fa42c78f76857f3dbc7e342af8fb646ca156c66122fd0a8e0008c0e8543000462e428d800236ca120c0011b4d00460008010846f00046c642358002328a112c00119d9083e00081d900210826230952b0f4615fa0fbc7c1008e24820f7c1ef138641f43c890c083df1d443c689c30f2e41fa0f6c50126c907a60008cd30eb235620e7ce75201e048c76641c582423c1a0e0c001188e29b46694193a022402c2548192835b00042b584e71b29064e000901120163d0c450856b228905f6000884482f700046bb40c98c2603220bac001166d05be9c18020829f00046a8414980022ef2098c40515190466118965281f7000407d41078002278a070c39502f503760008d26812b124404a40cb8002032a06bc001286d035620092712a95032e39f8c3c815700046da40918d762bb203cc4611c710196b5c81de80070fdc1d48175044a0bf49808df9041d000600085b50482000a02dc50922150136a1c85d90b9e30d43bd86fb03da53ec39985130cbe248a00fc3e52c4d002e36e86cb124100060eb801f0006002c14480650bd60fec4d78001084606b4026823500b611640488cbb00f2102441f861315023d6c0b78dbc8123007c2f586050016000c0008065009a0a244d7805b08b2186c46e880311b621f488288d9110608d421183fb07da3ec406296a9056e445c4d281f30d6e0bc46a98d0508120e54a058dbd01ea4fdc17286e704425804389405b8006002c000823500ca06b400f80ab0806038406a40018006002c14489af01ae000402d801f0c0a17ac04884590c36236486e8d05280e2b62048c0650156007c201892f0732000402d91c88003016c065801f0c0a000c005806501561ea4048800101ea041c1f48403125e07141d181310661035e02d80cb0006002c14489af003e01940558089148a4d8406b8f9501ba355c418828c81bb100c398892e81af041c20180d5925e0e6466040cb803e019405585bb01c2353402dc0650006002c1fd86190bf6016c3f489f70f65007e0eb80030016074400f80cb16f218640d6863b0c99032e00f80030016074406a80cb003e000c00581d101ae0fa45c7855312e9035e0e8809116fd032e00f80030016074403280cb01ab06b45bf40cb8c32016c3f491b916fd007e0e8801f1735016e1448545011207dc13182090d3210e45bb401f803e002c00181d1046a16ec2f585b517762e3c5dc8a810aae4c74883805a803f000c0058289135e0c2c0e88619003e1fa40658baf02fa4484471880701a9032e00183fb0b760e7c1f6830b0016074414480650bd62f545e384052d6e154c8a585fb2d462f345ca814b0f66031441487a927a9007e001800b03a21f1406281488017) (ReplayFast.packedGroup 6 0xe7c71288971136441440f8803036604ac0938d79149a05440a6805d01ee14ba14dc27f0a2e03e4211817b06b2183c172840304f22ce43eb88870fa22be437386fd0a06225c44d91051006574438b85cd163d09fe0bd8ff701f109e6625817b01f2108c41e40f99af603360668d7902f64f6407c8405189653ac6b440f982f603e43f082790a7600b4145842909ca5adc66c40f99af2033614d828b163a0b54202879d07d210c444a889721c643746f69105174a182caaf82ab277a070ca1180f70dd20b9c6b98e1f0bde07e46259679036e3364066813b04fe57f407c42e7851605ec214828285ab2fe416a82e582f607545d242d587d20aac30584050f9a225487190dd277a070c71b942301ea05a43b486e7243e347468842ab8c1613d4647429b83aa05ea145c1d902f50a0e305841121c6437436087bb2d6605a43b48deb09c909fe1428d1080e711cc23c80731c5108ee2e896cc84731254a51422387e22ab4560421381a2033c6284207961e2b9458d845115dd0806929852c83fb52b464741e788060e6410988e4837f11dcb75847480cb119c032417da1e219a404c857309b611da08cc41b023105ae10781de82bb0fd41aa40c783ae031c0be8158818f05743ec80ab02ba1f8c0b581fd03ae06fc0e9814902ea0a3414484131fea20cc12183f32b8e031c4a983e12176242489981e723fe03143da86e70bca3ec41c68523111507f60e9814903fa1f8c0ae41fd83ae05d414681fd2abe08d20fec1d703a60eb417894e902d60d7c1d081bf83a605f4065831102d6075c0ba815d064206fc19a8331082a0a247fa88332b8e24f418440cb819608d405581d303ae05d40ae8149037f557c0c3c7e30519032e0e980cb015650cc0a440cb83ae032a0bec7d902b905ae0eb84e682bb0574015870907e60d5400f415d83ae05d20acc175019612b409ac709003d032e0e9814901ba032cadb80aa81c3110480740cb82ea03f411a8175003e1c2425680fb082a0894a6480aa80cb1f048f58640805b1f84b89401f8b8a046c1468065005a03ec07083fb0db2007c3f19729026a5b040e9810d047609fc1eb8443034e06a406583ed02b211241c68335078a088c06880fd1d96481478140cb82360564065815d0892111420483c701a2055407e8ebf240a3bea0aec2231e7a158c1118e03023603446ec8ecb1066548490293a10d3e03f41e240cb863e032c1844159889a15c40ac401f8b8a03ec00f804f87da0fa41c1401f8b8a019401680fb009e0dec19a831f06120c6400f8dd8809f019414685c5005a03ec1bd811b01c21b6402782bb0f8a05ac98f823b0772404c80584ed0aa9013e1bd86d907f64b1c935804f01120ae411c828b14860ee49bc404f86f61b641fd931f009e0aac99c821d0ffa06fc31987d502ce1e0c1dc8f432032402c80b856f02b905ae1dc8ecc81c303ec08d82a301ae0dec0be80a101de116407096c7262a4e34b56950081c30d041a894dd0685035e15080fb08b2046c07787e307ea43d415196c70449032e20383212b7e3762050c38d00a60e4a03dc0cb089100b614685c500ca00b4b5c9166805b17f403d9505005a038203dc0fb2d720ee405082e706f6128c03d818701ae1d0488885392cbe10cc299823b112a225c88283db04463fcc7bb835b07d220142d540d789460dec08d817d054210ac44a889721ba44142dd828303f901ee25196b907720dec08d84e501ae1e1c03d8e3102fa0a840b58335061e081c18f416bad720ee41bd816b1f9a4c54b56939b232a3a94100416b83ea227c1af40a185ce5ae407d837b02361b5c1d283b30772128c27280d70f0e414c718807b02fa193c9f1842b1f9a2254150817b053e0a6c7718889292a0c740468e8c80f75ae41bd87410866225486e80dd1c5a0d7c1778397062101962e2828d00f6019407d96b902d654143a0817d0542046c27780a101ae0ecc21284a3085e225c88282839c3e0576245840881435ae40b595050e8205f415084210586046c277824305aa088417384a3085a225444b90dd110644140fe835f081a057406788d1014206cc1ea813b04fe0a0c0a883b305ca244c3c392a1206d0b9eb5c814e82fb05f41f6838285ab053c150811b09de128c216889521ba07f41af8a15081907f62cf87ba82d75ae436b85fd01c200b48888751029e03ec1f482f7023613bc06e8225085a225c1798a0d05aa07cc1e482bb018a0282070d6b9023613bc07d80e10faa0e140798dfd139a256421286e70e860f8c3a8847108561e1444b8a37220a03d41ed89a906a20e4c564833a81c30bdc08d84ef029e03ec219817d112e03841af82ef03fa0b9a070c433112a03ec0be80dd01c208d2032c5c502360a34032807b8b8a0a342e380fb0236077c3f183f5076e05ac152844307ae174cb9486d9057a5cbc963935d22a21c1c03d955a8ba7046c07784590236045475c85bf8b7e052222cc11b08b1171e2e385c48b9303ec11245c783a6171c2e4814e8b974eac11b45c9846e03743a9931c8b8f046c0e984ef01f611241c6838307fe4eaa2e2c01102e9170606083e088b3034422c83428b7f03f411a45bb82ba0f52178c2f101fa0bba1f2c3e503fb033c0fe45b9a01a16d62c78f7c8b6703ec49e838284330a3ca3380c305ca245489182188b5f1a6c13e45ad8c661e0214cd0470e1a))))) (q (q (q (ReplayFast.packedGroup 6 0x32c05e80fb05be0b6425b89c90106019410f80db23f20b1c3138199035607349b081670306050426d915301921bfa0e6c9c9035612dc8fc82c70c4e0b7c041836d0aea08f48a980c90431066633680570e02490406580fb05b20b7c032821f01b6020c8a98597047a462415e40db817a032c02b9241096e521413089c9010605d409c80db03c2454c15887f90d110196336805723c62724a4282612482032c0a387090e0202f411880fb05be0b6495e83390356083cb5582df05b212dc041817523f2189c0cc91530bce0864885806508f506660ea808301d208f401285970331051e0e6866d00ae1c048f19241290a098406580fb05be0b644e48083028e0ce40d585c5047a165c8a9414785be0b64a428231017a032c02b91e3010619b410f82b107c2051c11e8175051a0784a2d844a847b478c8fc82c703b2141c96a85e2839b19b402b9241019602f425b89c9027205d459c91f9058e044e3f0862681f712dc39a81cb082e0a3205ec0cb00ae490425b8701017a0b8407d873503960a3459c8a9d0106032c0ec8112839748041728298822700940ba81d5022103ee95080fb26c21414a4280bd05ae0b74065805723c6098433689c9020e072c2eb8113039a087c1598dda839b0bfc19c942c8397141427c85e30aba1b3c8e883390355042e8a982c721a102f607d9361290a098402b91e30cda4b4c08585fd039613e4950927f017a185497c85e32112087a05ed2a101f64d840e585fd022a4cfc05e89af00ae478c9b084f924fe474411e86f2839719b492080fb26c2042c2fe84b725424b4c041937d03931f94ab685110b4a136c731410ba5a6020c8c241078b2e167449540fb81f615d408380570196042c0ad8113a3c6020c00c8a9d017e05d416385e28217020c02b91e3020e03ec2be948504c21c0492f808322a602fc93f81ee81f7521413089c90356015c8f181070106072407d810b022503eea42826100ae490404180fb25a62a740c09152820f015c92080cb290a098404185f30af205d40838a9d22a606045194107a90a09849208579019617cc0ba92d301f728cc0c692a08197015c8f19241096e5214130866d1392020c08d82c12b56041c23d80fb01964b4c0928019017e0bbc0e588fb03990bbe02b81070cda11ec4e49241096e0b0408595aa839f0acc1bb41cd8bc6073408a40cba3c6020c08581cb0356056c2bc836d0c7a02fc8a992112e220b1c06581de8397066c0e481130be6031c0ef41138b064d8c089410b8aae4a8207dc1070cda015c23d91e31392490425b9485058256ac08d808323a251f407d81c9058e042c089d1690ae5042e94092a0820f19b402b91e31392490425b82c12b56046c041810723a203ec8fc82c70216178c8a984db09ba45a401080190226072c0e48d3505ae0ce2085c057248212dc33689c90582041c8e880fb23f20b1cad585dd02164344950410b820e474402b89c9248212dc16095ab290a09840418019039e072c0e4810b22a64b4c2ca9348839f015c8f189c9248212dc16095ab0106006405e810723a25214130811b039e0ce416e811485cf39ec73e870f1d01073ead581ab0b2e4a82083c05723c6490423089c9096e521413082c1039e56ac1028107004a02f405f816705ce1b8c3f242e7896e56ac08d808305ce0bbc2ce81aa85df24ac2f188510bea0fccb0d81de820f272425b95ab0236020c08881130462041a173c4b7254256aa160c11b00ae478c04182c1016e006417382ef0a0e467c8a942ef8abe4a82173c11b23dd0b96900870f0e22413a16acf0f1cfa048481d42c78106289a160d48504c2015c4e49241096e071438082c10f3239f2160d48504c2015c4e49241096e07143809181290a098402b89c9248212dc0e2870102421e6478741c5a01e071473a42ab865e315a0b6cf1f02da394c75d429d8aae4a342f1429b8eb64fca14bc69d03290a2e13a869c84ff18fc13e4195832a13540074279801e1a8c0ca42078a36003a0fed011201e1c3c80a41bb8022139a0d9c1bb0bee139a0c3d17526b613dc8be417b8d3254da083c1d503a6041a0b6c121023e39220a8c3f90fc256a20a6c4d302da003a09fc3af027d04ceb7f800e81f3115c00740f7817e0a7203dc0fb01f2031c1c980f700f503e61d0807b83a603ec03d80c7065501ee19a829701f20e5403d40f9866a0c3418a818701f21f6418840f986420cd41f5838f0c1624fc19880cf0642358c0d940f783ea0892066d49b0b0d01763068557149e46fc67540238c1a2f22007c023001e34f2011c1db02f5003e0bd81d9019a35ec214817b01ee017420083e90862226c40180f91a220e647fb85170d06225444188970fae389c80d8ded001e1adc38b93d10e361bac342878f058e069c3fa81a903463d4c17c8e871f1a223402f9358801f145c3eb85f70c1e1eb43d981a7079a48647a987cf0dce45bc38c858b001e12cc011902a81f33fdc28b87d70bee183c8d98e2b0052139437387190e2e1adc3cc87ad20360b047c6858f090e40e202ec05d191d03de07c817b01ee04cc6bc40f780ba0a2c07b8aef08020334593817b16721f6c58d84290bee4f6457282072a4e1adc1cf87b307f22be207bc05d03fa35a202ec17b01f2108c4438cd901f2108c0bd860f0fae1f44373828b04f20a6c067827f06b2145c172840307ce) (q (ReplayFast.packedGroup 6 0x4a7c2be84c31f6607643b381d51f72237c1b48ff707f23e9ca4b965f0aee048478043c787b60e061e3819b00c63ce4019809507b60e047e0879707490f6e0318f390066025440591c507b50e061ba8087033e3ed404c847d029a202c42b865f00c60e04b10858b06d2099a1d2c1a31f650e061a6838107490da63a1880b238a3f1416d858b25261f6c1b4869c87e73fdc94943c7833e3ed426183c707d718947e243db9eda163c16d43cb84762a821e3cfbb25b2099c2c781a31ed9099e1ba819f1f6a018c04382671f660f1c26183c98f323eea1e3c47d029a197c16d88b111960b943cb8565076e3f02133cfc500c6067c7da837504ce3f041dcc3b90ada0f160d38f3887730b9446391c505b5099e23e8669076e159417288c7238a0b7433886770cfe3eec7df8fa70986099c9c243b78e860ee21bac47d1f8616343c88fc51f660dd4008894f038d0dd67e1858d0f223ecc7e2847d129e07640e3419f88fa021c22a84cd076e150c1ba8fc30b1a49e445887911f8a232c7d981c705ca169c2b5819f1e710dd623e808708aa134426683b70a8200dc0318dff06ea090c34b88a5012a3f0440588110e864714465802106d222b416e82e51f4e19dc2b28fbf0ece1aa435885f707f241ac1bc920686d3162c2c787851eda0ebc1c0836886eb11f4043845509a2464c34e8fc10ad2484c45388cb06e90ede23e808708aa134401b8063076e228c45388ab238a232c40a9279012a3f0c12183c50d3a464c7e0856906eb0b943cb858b0b1e3ecca6283751ed90f1623e808708aa13448e292791f86090c26680630e4a1cac7df8fbd0cee194435282dd0b16163c7b6823f1f4e079412584471f661cf48c743b788fa021c22a84d124263f0426683b704860e5c8c943b983761d9a1dbd2131f8211f4043845509a2133401b8063012a202c8e283b9076e3f1427182df0ca21e8c7de43b98e4a1cac7df8fbd0cee194416e85b105c10ede008854e874b49847d342efa3aa0bba1d0d24104e90e5e3978fc4872b0a0c44a405980b200620bfc20702fd099e133826902990e162a0802c86ef076c0ba435ba9c64bdc2884351a3b64b946be9146866b0b0419a43438fae05da19cc9df0de50cd610c871a8663197c962420988c208242bf84db006906be0d881af0a590cbe2e892c315410c8e56a835715c10c86025831d08e90c7e18f829b04c2425218fd08d01fe428a18ec5f327c10c6607f909a828318340a093c6861b4084130902e85ff0aac80e42f9912e4414ad1823685e7163c1c58fb685e3124434842ef8922117a172c49108a50b86248845c85bf124422d42dd8922120a16dc49108fd003e255800e85b312a4007408d811a003a16bc51d001d0b262de800e858314a400742b58962003a159c5b7001d0ac6250800e8557127c007429b8932003a14cc497001d0986249800e847b12d4007421f895e003a10dc68f001d0866345800e809b1f74026420d90ee0aaa0fdd5a30b6507861d482da82e706340b941018bc204020e7c5fb0535019e033840e839b06cc42641458b3205120a8c151037506d632f84d6833314640dd41838a3e06ea0c0c887037505c60d9968e82cb0c2c0b241678dc621220a3c65f01d505062f9860d1bd6155cb5e858122ca004c0be410b801e13cc8b683ca81ff129400740fba47e155c0b840f1838e50ac27240e58aae287491f818104ad036e48181fa819700ac0ba40c38b1e16347c540bd9f02164481b405b89a2053429a88e0804b2d3c07e8bdc802f015c33680832482272425b80bd002e4b4c012813900b611ec061812503c1030e00b92d323a219b402b805b08f60094a428083230a083202dc05723c6490425b80bd1392009409c808301ca18748e8805b0abe454a02dc5072d5657fa012c66d00ae1c048f19241096e032c01280c9010602f40ba91f9058e005c969805b08f6030c355802122a613844ef877d01821d7c15481cf043d030e06185e281931cd40e58b3880b747e48a980650042136c86880190526016c023406593be1df43a282a909ba32f2012c01700ca1c0c3368065019605d4163805723f2490425b8627002e0092032c065019605d4163866d00ae47e48f19241096e189c00b92d3017a5214130808309b651bc8a9855f24fe165c4f491d12692107c3f0870480cb032c0ba82c70cda015c8fc91e3248212dc3138017010611ec032946f0187155c8a940658e0600963ed8706802f02f40658057248212dca42866d139208c403280c9004a005c0ba91f9058e189c38f87d70ca9005e336805708f6074409c88eb056a08340b1843d002d00963368057248212dc06580bd00ca032423d948504c22724012813911d60ad40da80c3096e272409c81d108f608c400b947c818712dc09c91e309fa03c419183cd018648442b9834481871674a3e402580ae490425b80cb017a01940648025056a03ba012c0cb02ea0b1c336805723f2490425b8627017a0194064847b290a08c4130870101b60a3c06186ab0042009407f91ea804b0a3ca338423274e015c01286d502ea1f8459c81fd01f60e5457b8b0104362aea07dcb03073e2bd206dc0cb02ea0b1c336805723f2478c92084b7017a0194064847b010600642ad94470bc503264e480830a1213e42828139059205d4085801880cb051c384866d00ae1c04920948504c2) (ReplayFast.packedGroup 6 0x1862f98557278e03dc2f1405180a20ad407f8e7680a339ec007901e8087016c0f1804300a2090c1398269012a019c05682b1001e40dc0308fdd203a19f49ab937320723b4481987a320622a6c32981ff0d4a2434425876b0fd902b604a82c91cda39e4742885f0f1a39dc7438e8326ae4dcc7238e81015a1e8c73f40ad8cfe01bc0f1865303fe1a944258857088e1dac1164067812a016c0f1837d025239b473c8e7f00de19fc13086531cee197c9ab93732446391c74087090e5e0a7c0ff86a51096213c42b844711ee019c115822d0e7a1afc72882c3069a1e0c27180f3015a11da094c2b1001e4074911872f2071025604a8e7b056240b204ac29b056a39e2047ce87056a4112039d5ab027205d2028c1a900a20ad4158902d209640e2028ce7905360142030d0350f1a40da021c04324e64b0c03082b5001e407c825902a80c339dc07f80519cf6412c743404380b6090c139826900a239b40308e7701fe010c32c8e7b26863944039869b0c62196c32e8e7f1d061e347428e87011e4a6c740408f83c619e403386a510b221843aa931280e709cc3978e8680c349bc384806121f239fc1a58e5100c63a041988e8680c719e403382cb0de90186030926f05660d2c723865f1ca256ac09c80b502ea2cd442d8e8106621c74527807280c349bc9ab934326e61cac7238e511d0239fc0ff90ef00cd01461348243056a003c03180511fb63f7c397926e80a3090c1348063001e0ad402d81e300a2407c3979355204e1e34814869b0cb6408c31993431c2609a416480611e12090c1da83af23e64094174867900ce0b2c35288610eaa31ca030c72f0d3618cc9aa96d1075e1e142fd927e80a3016c937865f06621c243978729207e40f4352865300c2014423b84e306963c34033885911ea1af2030c05b1da601841a58f0c80c7003c15a805b205641147f3926f26ae4d0c9b9872b1dbe3c64030c08f101a202c8b9885703fe019c827405b833e399c01b823d056a003c7dd8fb91f6a0e5c9114037806e067c733805f00c2018c7b68fa71f6e016c7d9915f1f761e3c125405b833e399c0308fa700c63edc02f8f6d0f2e1e447e091391f8500de0cf8e6702f23eec01b82f31f6900de22a8037012a3f0c3c68fc11f8a05e47dd8129033e399c02d828b1f6e071c25e826705522ac43d1850a806f00dc04a8fc31f8a1e447d981791f76067c733805b1f6e12e425e8fb51f72099c11f8485051605d4091812108d63b24780872923d2069c7de8e3f035a3ce2145c037002108fe0948011038d00de04a8fc31f8a05e47dd8129033e399c11f856505ca231c46691c5102a49e47db84b91f6a00dc13394691bd6046c0e3423f82f23eec04a8fc30f1a3f0432e87911f6608fc7db84b91f6a099c0d38f6d1f861e347e08fc5025237fc79c82db0c46187c0ec88c9038e209c15492970e8a16a2133c0951f861e441d24095833e399c177826702f23eec094819f1cce37fc25c84bd1f6a00dc45280951f82204432e87431196008417285650ad60edc3b38f391fee17dc1fc83372526597c1c2927f05161acc1bc42678486067c73382ef02f23eec094819f1cce12e47da82671f82484c2b48369914e232c172426782f23eec25e919304ce3fdc1c2929284cf05e47dd87430cba00840cf8e6709723ed401b8129076e159417288c922820b8432886c51f7905e60cf86810f321e3c7d98fc306d2099c3cc8fb306d204a40bc84b71f6a12cc1e241798f263f043c78fc30f323ecc1b492c91eda1d0c3408129033e399c0ca91e50cd23ce4019813b012a202c408882b119605e4172834d0aca597c7fb83b686d3067c1778e6684cf090c13342f389720bbe02d8fb68497123c7e1423f833e016c733419f8496067c26392da833f092c0cf84c125b5067e7db824b05e6132c0cf867b0cee19fc7e18fbf1f4e09ac9608fb30f2e3f049c28fc4833f092c1798fb71f6a067c7dc81a11eda48c445888cb047e0b6e2b582e480d301a417782da833f067c12593051f6e13041e442f38496132496d424ba5863edc1558fbb05363ee41cb92c31f6e092c14d85151f71092e9618fb705563eec1308fb523a606d42fc829b1f7213dc01d8dff0a7a0a9412580f0854b18348be424ba606162c17941298252092a0cfc1a91f6504a61598129054a13049828fb682530acc2c58369033e3db42c78fb7098212f47338129034e3ecc3cb83f31f810a9615283699f864b8c3c883a51ed90a96159824b1cce162c09481a71f661e5c0088fc109de0a94949424b85663eec3c7824b1f85099e91384ce8497067c7b68fbb0b161e4c7e287991f824ab47d9916f256e3efc1a68fa70cde06a43d1806b099e3ef411686490e16215c47682f0847f069479c419f8342067c7334129833e3db402f805b1f6e12e47da8037097a3ee404381ab047e04a47e0921311562054a34812125423c02094c743252619740949192847f090c1d788a522de3f020cfc05b1f6e067c246405b80b60ac20cfc05b091e3eda02dc37500b6090c0cf858f047e3db20cfc47d010e099c0cf83eb029908fe11f8fa704960e920cfc26700b6090c0cf8fc12326076c0ec838509c9067e0cf87971f65067e03183b880b70f1c02d81a71f65016e02d87971f81016e0cf8fb5078e0e047b6858f04ce0dd4031847d010e37fc334874300b6))) (q (ReplayFast.packedGroup 6 0x264c228826915f9092e0e88af083f34f6416541e983b60b2a0e9c0d915d107462a38010838327d4029917511ae5c0413e413f827e03fc16c903a827f407c10f902081af035c0e9801a81af074c055814f01ae07442778175080a172a06bc1d102ea13bc273804f095a04fc1d980d709c904fe09f81d103a605d40c2c01b09590556303840521b24fea09fc24b0236074c044c709003e053c16584e7009e022411284ef05ee10ac44b91052ba20902044c4e703be0b2c09f808902aa0d7c1ea83112ba207e41ce8837078221fc4f641558112077c09f818509ce05d4027840509de10ac44a889711364374882886910fa218cad1840b0e821b5c0f495d103820cec0aa883b27f507a61c38e1f07250706ae8830f0676033c15341558ed21d446f182030442055470f82c5070e0c3c3c5831b04b5055619d8759072502260ef813f09ce0e0c1fb95d1106e21fc1fb84e70706055402784ef03d20c940f9808903810b2e384801f00ce006a124c2491f9505ce0b980432589030e766900f023e3c1a05ec0c301790aa62fa92be85170b0416b8d8e84d705d406380ef08b23b4a108c4ed053e313a09bc2a920c1033614590948087033432f8697026e010c135924103b9010e09b80430d2a1a5c93682108553003c7454211819a197c34b901f04c240b209bc13704221a5c961865f2056098481c4137855204dc3128174826f04dc108c2a90b8a1a5c16592410cbe189410842cb80861a5434b8ec08533394478482991e150aa634a86970236154431282a8817f02fc05b851285531a5434b811b0aa2196c32e92e883bb077474882b12115010e330869700850a8e93f84868517003c75341dd9cf60a6481640cd8d2a0334146865f0cba1a5c0ee8487147e0b246d441dd83ba197c34b829b2039077634b80fe819b1a5c160865d019a0774b5f817483bb03340ee8010819b1a5c16085c50d2e081c160851703b22c4c32f865b0cba03342fb8cfd02e24ba43eb8ae715f62cc44948897220a5744b5b8329147e03c2066c65f0cb61974653898925ca143c2f084dd222205c4b4b80cd15fa45945998759063d060e3b2818281d703ac908826384c600748b242739b2244dc5d7417f843205fa119c6f3046509a635b914284cf17042f142638c6211b427041ff83fe17442f981fb03bd07fe8b681ff212e0ad474c41ff81fe003c75541fba2763c6a0b9c7230d45036e0c98799209901e635184a72099006e2e2811b09de006c0a782f90865006e0a783e9002205d427384ef04c60a34219889711364414401807901b607ec65781730dce1c6400d84a683f7004427282b300370044277814f02ea098c2198897220a139c11295d1048201e401583e908c2006c9c781790f4e14c42eb868721f505e6888858503f60a8200dc01109de053c2198897220a139c11295d1048201e400d81de81b717f4015828d0a2e0b0411295d10482295c2308aa70412262426c86dd0f46036c8cb4079802213bc0a7817504c610cc44b91050bfa00ac14684e702f21b8c03c851705820894ae88241031354ac2ee820880f30044131817502f244440c484e50ea20a3427784e7029e08d421988991002226c4018897220a2254871954b044a052461481ff2ba202043408219054601e41204179802213bc0a7817509ce05e2131c14f002205d427384ef04c646f40bcc235054205e4112426380222592125c1d102e908fea1982a2845b219c20a8231089e3d1413a865d2c161432040c0811eea454a108d02b20720a6474341f5829a1894079c0f3056207d20ffc68d185107ee0a582c483eb3a7c11e90a882f3592c1f2889682df086485a4135861a0b6417f412f9f1a163c81c412b8cca093c14a412780a6152a086c1a90329035e384801f029e227c1b080aa814307d402d405380a615040638545025e05d429b80d680a7150429b82370a8a1504029814f09ce05d41c7804f2825014e2a08537046e15042a2817501a215042a284e7025e05d429b810d024e028418480530655049e1a08053077902862a0854509ce14dc0978175021a0284077839d1d9904362a08545025e14dc28b82a3021a053c27381750256207c09380f50b7e04d40b78897220a07ec11b416f9262089209ac4710eae0bda095c839113607ec1c68211060d04362a285410a6e04bc27381750a2e0a240868127103a44140fd83bd04c6102a086c5410a6e08dc07a85410a8a139c027812f02ea14dc28b8dd91072207c0958087021a0dec4c6958f02f104362a2854109ce0a2407a812f0836455c393810c825f150438485450a6e04bc09a801f09de05d422c80ef075e3b3209ac135075604bc34c85450a8205d429b80ef08b23b543cc8ecc826b04bc2a2854102ea14dc09a87dd01de116476f41358a8215140ac412f8a82031c2a2854109ce1504384801f026a151405781ff0a6e04bc34c9411083a0ebcb2187bf13ea472c00c89f1017e05bc39083fb249905be0b7822b860a18aa0b7c4e902dd04d62a0854502ea013c0ff8537026a504478d875709ca0bdc0a78431112a225c86e910527ae0bd209ac541026907fe2a2854103bd06b67428121208505e6077828906cd04e6725823d1ddd04a675782d91d3103de07b8f2d05363ca207bc21f05563c9a079ceaf05563a7a056c2ab05b23b9a04acee905b23bba033c7e302b9) (q (ReplayFast.packedGroup 6 0x4ba2039c6f325d100a6094823d001e427200ec18d003a00a4039860d149e0f2c31392c303b217d40d9916503fe004ca8d81bf032901ce039802982ba00760c6801d0b4e00a40a681d30e5205cc00889df01c210dc3f180731542177435a83d10435038600e8029029a1a84065c65f00a101ee15a829b01fe3a3a014c18d003a169c3b48a53002206a401480a900f60754b67825b03b61f840e9907101aa0b040658ac316260d5c59d40d599de36dc6a9899d1b51032e160925a8187043c7dc40ada0ce06d482f407b805202a40ba80d7035200740c6801113be01ec05681150b7e3c3414d8f0a815b04641188723087209dc336813480f7004414681d3058241c2014c029015a075c0d480c701ae05d4886949509ce030c98a807b00b502b603980298352063400e96cf03b202b403a80b10aa600a2056c549004e00a63f086a3026900769619241031a00741c483ad005201ce06b816a80530634920801d00e606541018deb00524592039c18d248200741c483af24e6014200ed2410b3616541a59165003a01740ca81fb00e607640568507258d02b63bf81fb00e6076c0ec81950ed256aca3f80ad071e0ea4048931f06e502b6a3f880e81230c8c55a401d8b2a07ec8b2834b0b3649040e9801d00e701cc0b581d7018e5a5a00ec62300221ca400e80132cda0142012c2b501fe3a5a00ec18d0b0628fc0d381470cbe5b9428381c88023063400e80110c1a18940128deb278e4b0c8b2801301121f849aa4089832a05f402ec05d1c8608f46e9405d856a087c6ea4025803a0044312860d031a1f8401285a70b4a49042ae838907520ebc0d487670cd209e2012c01d0f4e00443f0862526aa00949619165032a00a60098520804b007400887e126aa1df43d387a30fae18940ed802503aa0634550814d0bba0694013824b2cca4d743b386ff0cd600a407792c71c76011407b80b128ca208c1648bb91b622ce457f8b1511822bca014c2bb059200a41098b3902fe2ca2014c0ad012a0a6c776402780961482012c1d90023004406b81df09ce00942ab812502ea035c00e818d018e0eb4013828d0aa20b04070826b0f460d3ca218fb900f60bb412b8215194e578c11685bf1e19009e3f1801c804b00749ae87a50f4600943f18937051a15449aa86ff039500960ba80890309007600e80d7004a0eb40ef801d0021009600e80250022032c0338088804b007406b818d004a49042d393c70efa173c008802707ea077a012c01d031a0e242a4877d004a4f1c2e7802780221ecc0f880ca804b06341c496e50a924b0c0d5857b020100760c6860d003a17cc0ec8a4f247e4f1c3be924122ca004c01285490f6607e4379854c804b155c0d3805d0639007601481d5031a03541d483ad075e4d7491981d9003a169c04c8132803b17dc919935d0c1a49048b28013267200742d282030aba2a0c3d9401da2ca00741a592410bee0e3c30691b306de009c24e83d107a60fec93f969709c238a448a82eb00b6133c0488025121e08f4728409196722b445698ab50122045c56a40d5805206340d5911f01aa04cc0ca92410c420e248b2951b067a52c41ec8101820249fa06ac0d504460df41e542238cba49048b283892a361a6c3be826881ab183406a91652286546a06ac65d0b4e168c3be85d120d500a6306818d065e189c96185a72d9e1df40148a9f06fa41aa014c18d2586169c3be96cf065e00a4379906b0cd204d2014c18d03524b0c2d3877d2d9e0764306832f0c4e07548d9854d0a7e09a40f881f927b24d741e780ef14d638bc886827d044603540148ae881ab03541f8427d815a3be2134c3f903f1096e1d481d9034a49141a383cd2dde59ca125c3a905fa18344e3818d0a4a491498094f103b21894b7794b1071248341eb877d0f46008401687052586547c35a421b8efa07e63f081f8841b3e6c2c890ac83d31db457041e7a11e0b6485481d38d46010c34d41c1872a2aa2093c01b03aa088a014c02901b2049a014c1d10036049c10680d500522c4468e8b0503821c9c39281d31c0a0a3c6fd41d383a2014c56b821b209907060e880d5024e006c106802916222b9c68e8b050836512456b802903a22c4402982e92dde06a40d282eb10ba1f2457d412781aa074459481d1003600a406a8b3b1626104401840d5809a145c014808701aa049c62193db1ab9049e28b8029010e03542f893db2d4d03566a38c4f227a28c2026c0d1019e313a014c1db03a25ae4093401b80520d64384801f03a200a41ac81270df606f400d87dd06aa0f4404d804c805307a40e881e709ca18241658053090e074c0de81150a76145c12d84030052325c1f480fd01aa58ac706838f019e021c0468c4f180a070414c40298a2e0b2c29d81e903a607440f384e504b6183c3ed824b01a2568c41990e326a231e401493d92dd9092e28b824a84b706f412d41e783a607a40de82cb0a76145c15781e704b729746a385f111d24f6462141e78806079c1258fe518f1092e07e89b083cf346464b83e901fa079c14093d9189d07e62fb8dcc83a70b2c30787db03a61b9c3e883cd03a214ec59493d903d207445898af105961f6c0e885f70f661adc2288ae883a70744165860f0a761f6c0fc802916524f640e881d32dd907e60e882cb0a7607a43ed8b2903f203bc0e996ed1bc2092c5898b0715d2) (ReplayFast.packedGroup 6 0x17e012803d805a074a013c1fb004e34ac6aa8dab02023182013c6c121c6211c44a891d1c6e1dbc8ee8d04804b075c06a812902d61eac09b800b007a017c013802503de1e5c06e41ef807a4b0c02fc03d01aa002c0a6819500ba017a01ec0d5007a03540eb81a50342029c379855d1a6a059c01681d70bce00642d184852586074c9f4819482cf04a40d89112826f075c06a81290f4605aa06ac1d701aa059c0be8d47041e05f40b38b13041e05f4016816703c2002c06881ef026e03ba0f7cef10f2e3b8209bc1d702fa059c0fd8d5500e604dc666893d106644dc2ae90ba83c3351c58985231aa5059e0b38073005a05e40eb813303f605ac3d187ab03de363c0eb91dd112a09cc6c885571a3a557c6c48d19192e26740f08ce083df059c4c5807282cf083c016817d03f62ca459c83c315d21b340eb813302d61e8c039800b026e059c97881ef03a618fc880855d029625ac4199105226e225c7548b0083df083c0cd818d0ee20d920b3c1ef0ed22cec92d8356826f1b7c36681d7026605ac3d587a3005a002c53d954f08f6059c14b81a5026e0d120b3c6df0016075c099816b0f461b3491a813786020082083c25703420532039c07302f207ec5e0410187fe252a06ac7a3026605aa039c17d02f22e6c0bc820f158600b40bc81d7026605ac3d18bbf080a1adc1f4937128022ebc44b889b0dc644144018b5f066a387cb028bb8807300e420c4025804a087c18c405fa7d2041c2a94059826e03fc15a8e88801700b400581d3001606a40ca820f01aa017c02e866503ae24ac2ae843500e62ce2005c05f035200f40d481a303ae017c0d3865b0d3a09bc1d780590b4e002c1d840598d6e028c93784850de604a40eb855d1a6a178c26e84fd00b1035602f8129034606a40bc820f0d6e075c0fd86cb0dba059c06a869d0146074c31f83b10aba12142f1916909fa56aa06ac1a703ae017c094816b0f461dc43d581fb035205e40be820f032a053427c8509020200f4290805d24fe19cc06a8d9d0272030408e878d1d4d035616080d4807b05340ca81d708ca1214379803d1645059e0eb805f025200440b5410180be06a40ca84f903ae04a40b587ab0f461b8c0d386b7076a0994b0b96410146532c37940c19e5a08f472a405f841e05e40d481a7034603040eb813302d61eac3d187710cca11ec9b08f5f03f61adc05181010dca1aa435686732b56017c175836b2c820d9202fca9920ae016c76c8e811e9a3c4c7c481e300be0c6c09d88f082031adc051866508f600540eb813302d642ec2ae8166818306a40d181d7026605ac3d581a7041e1adc0ca865b25e20ebc1da826f014604042f186ab09fa138437280c1056d0406978824303ae04cc0b587a30ee2157485d80ef06ca09f4917828102023382140c52301a20c0c7dc810f1d8d09f676d904102463a0a080cd891cc2346206ec10105360372080d06104c2419200fc101003d03de07b801e8383070400f4127824e007a13cc2a9003d09de293801e84d75b3c00f42698796007a132c351003d096e1c2801e84af2a8400f424b863a007a124c321003d091e152801e84830d0c00f423f858e007a0a0c141003d08ee141801e8047008c00f4237a7ca007a11aca5b003d08c611d801e837f06fc00f402d805a007a02ac055003d08b6692801e8453377400f4225907a007a111cadd003d086e4cf801e842b37ac00f4213949e007a103d05b003d080e52c801e83ff28fc00f41fb9fee007a0fcd6ed003d07d6b61801e83e35bc400f41dfa7b2007a0cec19d003d076e8fc801e83b3485c00f41d78c1a007a0eac5f3003d07463f0801e83971f6c00f41bb8c1e007a0d9c7d7003d0616308801e82ff1f9c00f417d83b6007a0bcc1d5003d05d629d801e82e714d400f416b8c4e007a0aec625003d0566311801e829f188400f41498c3e007a099c5f7003d04a62fa801e824b0b246a440dd81fe417a06bc01f0c4a00a2069c23d05b239da039c073047a0b9a064c76d02a9031e1a9824d17d5030e7cf8f63018642e205fc28b01922ca2055c2bf04a609147bd408183ea007a030c01f0c1a0182033c92101c9013e00992dc803f007c2e2402b9fb6091c73b401f80561c2400f802b00ce046c0ef802b0e12035c00f402b817e035c0a4804f005602fc3ec83ad018e1724185828d01020a84055943301a608fa040c235009e00ac3ec80bf01ae0a3408d82c301fa045404040bf809e00ac3ec811b02b1020638282651e25013e0a7811b037610a402784ef0866225c8828dd9046e17f408d81bb085200ac09284ef086622644008897220a2254441965701ae089406e95d104820ecc0e380810ee608a4159816908c22c840bc82cd0ea21e8caae879b017e14b4b6b4125885212b208ccf150242410203ec07d22d1045e77d81211e8d044e0908f011e1e3c5477d8eff04aa043a080c5f7022503de2af8aa081c31a4c3948723008e1f7a066d02b001e3a1a064c20705162ce2049c24905a20b3a03cd5ab019101ce73e82b52075009685882d92129007601280cc80231e8c19c400180220074000807301ae05ac21f81d70a96453c2a840738002189400e400180e6076400e807303a2074c00e807303a20a3410c801d00e607448d98001012601e2039c01d0022277c07b807301c2153207bc0d70aa2019c0ef40e183e2)))) (q (q (ReplayFast.packedGroup 6 0x13140f282570ba209ac0da858b00d60d4c3cc8f5d02764a2441687970fde429c01f91d914c23f4402cc0df23b50126107801d000a011c0d4900c808f012c03b84bb0161010638882f0803704ec91b82dc800b001400d92c2806f0d4c5f5401b803606a400284c1034a162c0c9401b800a006c3cc84c12041006e00287990035009607480ef0176599200dc58b0342007426080a7097e002c00d81a51e91006e2b584b300820b944649141104e0b8432386590ca23e8c02c8fd2800b00740d081a50b16006c05380250996057401b8047009215ac259804105ca23248a0882705c2191c32c80051f2e3f4402cc059252d0016020856b05ca23248a082e10cb2191c31488c7238a209c25982dd000a01b494a8f7300b30c2c10e40498f323da2023c01b004a132c0ae909d0f3200de00d8025099605740d481a50b1642047ac84b320c500960d080f7003614b405382570bbe17742e885a7003a06a40d2817d041e075c264800b02d6142c07080250d3a464cb18804714a609dc077803725ea01247a7816520160844766404981de08e46778ed71da61c3476c40478036007426481a10b4e095c2e881d702d6177c07b852d0bba03840fd95e4803706840d28ceb003a06a40bc817d000204d412b85d103ae1a8c023816b07621a8400d865d17722d2c09e404783ae072c1d840438092098416c90a8803b02bc023801d0086057402c81d3009209840f34059803a010c0ae81a50352162c98c80da803b02bc04e9165014a02bc02c801d0076057409481a104d643c43d64059815e000405281a1112209ac2d3847903f626fa023c0230039010e005801d015e06840eb89892586168a00ec01d02ba02bc000809d014a06840eb80590086074c395872522ca03dc1d88019008e1f2a02cc01d02ba02bc000809d034206a4107805903be03bc01e812722ca075c1d84059815e083c2a6801c8093423c155909c807b3b943cc8ef8806703f464b4027841e153200ec1a5015e02940df8ceb000206a40be8033004e017c01e801d027d00f6675812500b2418401e804880bf02bc019802d051501661cf82d28067069405780a5037e083c5948033005a02fa019c1a519d602bc00081a902fa083c019906105922c241cc8b1480ab47dca1140338152009c05780f909c626cc005803301de2bac0cb80d923ae0252019c0a9015e0004584800b00aa0aec0198a4280ab09b4138820515fe01241c883771629012616c906c806702e40058048804f138c054800b004e09c401982bb148602e4024c3fb057100ce05780a909c60b5c0779686804f02bc04e84e313660b5c0199165004d00ce05784e313660b5c04e909104c24594850402785560b64845401d804a00d400e80ed2cd900760198025004e1a84000800b003a32b48d4828925a5007601280270d4200cc02483b500b24d4c0d58c070f2e0072024c3b5074100ce98c8024804f032c0d481a52c4900960eb805500be009432f96250352068c26682690762072c0e9402580aa002c0fd80252cbe05c2012c00b03f600b40eb85a1046205c43d3855d0bbe17442d3818b0342068c0b4928d02f2083c02f8055106200d42c580490d3a090c03381d30c7e195c35a86e7006609d49878027004a2b0a013c1c5004e2e6c9148d54804f009c1cc8b8e80671334196936107c2138c171807322d60184034803280e740343c8903680673bec7858f171ca200cc5ec4067884e454413a832d07c2082c31f835b021501260b887a7141227c40248a2100320a5c06f8f5e80c30ab419683e105c607143c881ad1dfa3c1472c911b1e55017e02a803502be002c0eb820f034a066c12b82690b4e17442ee85df0aba47cc1d881cb03a6133432f81f70fbe11ec18993832d2e1f9202ac8310016075c000818d0752095c13485a70ba217742ef8055034a133432f87df03a21a740b887a701160bb413a831305260de202ac3a9031a20c40eb96250a4a440429680e10d3900d6016801183aa075c008805f034a066c0b0923f04d600d40e9805d011249fc0ca826300a900d602f819b04d6075c91f816102b6058c0d281a70022084c0ea81790aae083c005848506da06c401a819511c2119c0fb806124fe137c05d821b00421bfc1f189df00ce05b40398d8f01a23bda039c1d720e20784291828704e62252033c067167100d60d881d5268207fc364803480bf0044109855700161dc4b8b866900be11a40399341040e09ac0c685e703ee597a039c5572e2e017c234877103ae041c2428073013252942b984df003206440fd965e80e71dc42ab971700be11a40eb82150bce06c40ab857280cf496c295405f8aae00440e9824b01da041a008c55703ae0044b0f87712e2e074c23780e5020e4b0c04440118426155c0ea8209033609ac0eb81a50aae083c00581d300ba0d2c0ca824708da141c26d802100ce448c03c400b83ae00b406a81370016155cb0296c90ee2074c49581a500b9002e06a8073005a002c0be820f03f61b8c008802595d22ce459d8b130c160fa468e84f5160e04c4578401181aa1b8c039817d002205a40c680268023017c01280d50dba1b2c37181fb03ae04a40b58073005a002c0bc817d041e1adc34e863f220202bc00883b10aba052c24281670b4a0c4c05181110fbe13f40b680dd226e20cc44a87cd058a310a06ec1091aa9) (q (ReplayFast.packedGroup 6 0x2ba4589806704061b5c0a896970c9e454c045809303d22b4c1cf809081270f9c1d1889f0b622cfa045c06900a605ea033c06902fa014c0bc81fb1676019c561406982fa01a2036c095043e03fc7754069801a00d6107802d85661392011c1290a2100560308780801b008c016825b0116005400680690da2013401a40698da20054006820f15d22ca406c803584b6005400682130002075c0fc80932cbe03ea00ac17f02ba00d2006c1d50aae00b412d91750002083c0eb83df001a093c0cd85a322ca01a496383d3056d00360eb855703aa0f7c1099175223e19a412588d7002a0adc1e9800d00da0a741d381408127155c0ea802d04b6093c48281470e65022e23a801322ca096c016916d13660202016c25b0116001406b802c8117001412d802d0e5e0332044c005032901ee0be803480f3046474140759b3a047c0918e5880df01bc03a817d02f22e6a03ac40500de05e45619371175d01be0be806f0822018c0ef80751a8e313c869957b0bde225411d8d8880eb01bc03181df02fa0b5c12d84e5042e20ccad1832680df0ddc031806796522c4c20881df29d62ba2031c51702fa07840bc81fb00c6019c1f4806f0c1601d459491dd21d6225444b811f047644149e78d8880eb182c1f484f50a460f0c17d8af115d20e6492d8073850a2c1a037cac30a462eba033cb3b0a463642031c17d03c205e46c78b3913162efa030c5590e86093a020ce7b04aa40ea007c00f0082057415890aa8083057475a400f8082018407f800f1d4501860ae8041001e3ad2020c063208e01040308e1b090e4594009966d048e13dc109926f02fe00d2020c06321320184020817503a50106037804080c3018c0208e1b00c24264033806f856a424a033c20f0a9a1cbc84f4061890e075c030404180c63a54756865f008204a432f8e1b090e4594920834b03ae004c7388e5708f2091c27b84fb1d4605ac726811f24ba49cc05a8eb10486216a031ce1b0d0208f474a820f043e3a8c3c98eb3223e3974036812909ee019c92090531ce2018c2c581d7030e178c70e859706ba3992036c669008101aeb71806700d3121c030c06122ca004c0df4067825213dc151406381e239bc2c88e6480c303ac8d0405f81a640840078e7c80b30574005804f841e0acc0e340498092013c8b24049807e121c2ab81d703aa01742f18263008303b423b403fa2da26cc23a80ed029900de15980f0803b01ec0ee401b82fa139200cc1d70bce16640b34005803a00140d0820f008e09ac00d80f70a5a0064020803704ae15742ef81b50b4e00fc9e0949106fe0a3cb2a87990f2e429a01fc7991ff1006e00c8041006e00140d0820f003a011c13581b500960694000935b21e24f047d48ffb1ef23fe479f8253021d00660208037000a0684107801d008e09ac0da804b0352069400c804900364d6c878834705563eac80383150ada33a200dc58b034a0684002820f003a011c13581b5006e010400c8049007e095c2ae80f70b4e05f4262852d04d202cc3cc8fff1ef6006c33b91f32009006e09d806d003648c445788b111960b941cc839b1342054c3f740498f323d0201fc0190342083c00e8005008e095c2ae85d104d603dc0d481a500021524262852d001600fc9808480807f19b48ed936101be072200cc0410342083c00e8005008e095c2ae85df0b4e09ac0da80f7009606944098075278252441bf8019069a0a3c05996550f32162c01f87971ecd00fe01f87971fa900fe01f87971f4900fe036813b007d006e036801a80830684107801d000a011c07b80410a5a02cc01b82570bbe09ac0da8455035206942c58049015a3fb47aa8f8f10264f0409d806d1f920d3401fd28903c600fc43740498342083c00e8005008e03dc020852d006e095c2ae85df0b4e09ac0d480491fd24f04a48837f051e59543c9906880930684107801d000a011c02084c5001603dc296803704ae15742ef85a704d606a40d2858b0ce201249e0834d00b247643c990731f223d5c918806d25ad0166a48828f06fe118c9578793202d01262628f771fd63fbc03687110f263fc48ec84e30935010601b80050342083c00e804704d606d40d4800127823fa41558fec806f0684107801d000a011c13581b50352012401b804105360aac1169080808300dc024867f00de07940d0820f003a001402382570aba174413581b501ee169c0d481a50b16131429682dd001609a445788b111960b9402080591f1d01062c5867f00de0b7445988ef098a08840da879300be476414a9361210a41c404986470081017e03784e308c609e405b80df23b6017c84290710e22126a02fc2210ece1e9c980920703fa3c1c80988f900c6405202cc0b3036a3d5409d856d0fde41f401f91d914c201647e44037809219fc03781a1041e0074002804704d606d40d2858b006e0b74458922b0f32017c1a992891e91017e023826b036a3e1201bc049000a0684107801d008e09ac0da804b0352069400082ab26b643c41a380371e6e3dcc7d28315048a5b8201bc34704420d4c01b824501261ce479d4049800a0684107801d008e09ac0da804b03520694024805f00024d6c878834700c2031c7ae8fd1214e091408740619e6a3e5c7b88f99049a0c5a02fc049000a0684107801d008e09ac0da80f7034a1314296800b00be1e647cb405f8166) (ReplayFast.packedGroup 6 0x1394024958d082217fc87190dd277e070ca118e3701ea05a40258b068093083c0eb84e50092477410b889480971b9c3b48149219e4a6421d40498092353410781d70b621392024c20f03ae1394ac68d05082206ec2ff8a3d199a0fb404b823b123a20cc423893d0386351c0b48047808e0524007404782e62a9a021c1b104cd00ee0ae81a1001d00de11e8ea68053083c2a680488037027406b401582e6005a007c00f002a02749618042802b083c0078f8d0052069411880050492006c094816b071606ec2c78037041a00540da4037a14a087c8544029801e001401d814f006d003e047809d001e03cc023806b0051011e6eb823d1c89003e04e8029041e3e3402385910036075c2d3923f03e226440f6800f2482012c3c78eae809708f47eb8ef92012194c14f8084808f3adc11e90c280831b34102827f0b5d00b60eb8234802f001c31982432a32053414b8465002e133c094823f253216248f18064802f001c3198243052e476ca8c814d002e11947f08a932221007e6ce80751d7a048472740078006001c00f802d001a007432f82430d3900b600f8243001a05cc351402b857e00ac129824d1ed63ea2015c02b015609142c78ff880573f442c78f72803f001c001801e804300346a9401f829a05cc040400780ae00b42318243008e007c006802b000e05cc094802109b6133c0388510805b015c00f8243001a00ac0b98068805712e497881d8803f0034107805702e600ac003801f00de065428484fb08c25384121804b0252133c11f929901061624952837121a2279445a81a70a4a0d8c02d8041005a018457480a115f90186089806105a900b659c8cef005a0c6c03c402b80ae12e400f800702e604a4121802b0042431c363869c80e3002c94c402b89724c640b9802b28be00be1079696805705cc32e865b0d2612e4b3281f500e24c6426e864700be162c271802f00b64e8c015856906d20b7a038c4dd04864a9402f80e30366378c97a81790135017e10780e8803f015c0b9812900be007c36790c704ee008200fc007003e01be0d48005253223e200fc05f003e015a02fc243008e001c02b84b90252039c06f84fb00be4a64267405f83ae12145034007848601c48ed805700de017c003911080e3090c02b817300de043402f406f82e604a425c86610042136c8638d7d2971017e02b817300be12ec034405f80ae05cc0ca80171fc1015e243800500ae017c920824326321a84330806f209626b2037c0572632014202bc24324e6090c0239241099e490412180471fc2015c9ad8a9306661dc424340618e2239fa023c20f008d012e025805b04a2094c73e404b80b657ec73a401d899a0072019c033175d00b608b8e5a803f05cc0ca401382ba3b7a001c1a1005a02bc10780950a2e01bc0098069008e05f400284e5035e06a4030801f033e204c001401f8f3216d4b7d4003803e06a4030802d015e004c04a851700de01a447c804b263e476c4dc8002803f06a4030802d015e05f4107800509ca004c04a851700de01a402381a1017a05e4053809f035e06949e088f9263e476c33681db00c61184025807700e245a48c88511282e007c0dd878680ef27a4174856115661e22025c00d041e00b405780950a2e01bc009806900962ce40bc81a914220454783824d1e05018601680af041e025428b806f00d2011c0be81a1000a028c272402d841e05f4002802c8027025428b806f00c201dc00980a70112122409a4061801a3044025c20f008e012c04a851700de02a403081af04323862054c1d502b245ec0a1406180de02540d0817d041e001427280bd034a04bc0a480a30e221c3c054858f1f123e1c33286a900421f7c03084f9052902a60d290312066199435492ad0fbe177427c812a80ef025428b806f00d201bc10780b100ee04d2052d1dd220e4f3a04ac095035201bc8c384bf041e05f40d0800509ca16e40d08095035201bc8c384bf02fa083c00284e50f32028e817858f1f090256037820f02fa001427280950716028c817858f03423e12051c00507160aac0ae9038812b0014037903b05560e2c816406f841e05f40378095013b00340e940958b164e1c26480950342096204ac1a1098e1324057858b270e069405e80950cb653142d681bb00c626240b3820080c7083c0068062812b003434e406f800a1392034c195000a52ba00cc06902c2075c00c406983ae33ac237801980320392033c4030691009e006802680a703445db4049832a01240a6401f925611ea006c06900a607ec006809d02fa351c04a801f00d2019c08d805301a201bc0e881df01de3bd200fc17d1aa900360be800d013a007c2088d54803f01a40be809500ce05e408d81df0dae193c2d88b9c801b007c41990dd013a05f40068096803f0274051809500ce0fbc70f809d00d205f4029801f154e3532051c09500ce046c034817d03be1b5c32785b118890276034809500ce077c1f48053003e05e4051809d16d202945ac83a3129243fc44b85ef0be244145dc8aa7176d02960e88069012a019c08d8053015e1a6411491270f2a1b5c606409d813a0252051c09507d20324034809500ce0fa4029840323ba4dc444b8d91220a31845538e1f1b5502761f480c8812b0034049c17d0123083c2724067841e019a045c17d1625019e006806900a605f40ef81fb02f2))) (q (q (ReplayFast.packedGroup 6 0x3182007c0d108c2022c0e786f2801b001c0028009000605cc00b801108c2517c01781cf04650026003804d012a018c0094005800a009c004850102ba003a004c005004e001c0ae8009013600ec035400982ba009c01a809d007a068c01640058032001c00280090a1e00bc01280450039002604a804d013a01b2002c009000a01e2004c12903aa00fa002c09d02b206f400c8005001a02040d992410566024403d801726b6034c01484cf0b2a1f942cb90751b3e069c0044005800a00d200cc059026601e401384ff001f003c0d0801a802f001c035802100de026c05240099f72030c004878b006d00267b08f9d021e42c2003c007002e01840be80210012016c1fd82370d6e1b3400c8c830446007c88280c703d6333200fc17d1aaa00840318919108223fc71b86c127a21da43b7816917e601fc682401788060124201817d000e477444b91050046007c00b95d1033a362468c80391c6a0242011c0070106477444d88030012018c099805b03320cfc03c86b70eba009c9e88c05015e0ed4020400983660024201817d000e005c00f8023050a01246c88d1d1a31008e1f48403009236440418ca1192d007e0248ce0802f100c754839f112e02fc8828d912ba2035c6c4400982fa001c0308021036635540598c83051200246828285083633340638ff5106500260be8021000e01840d98d55012e17c43b7958d1c6e032c48c891b220a20047d880b5199a052c53d83bf1a9a09ec5f9400782ee05f400f8007004206cc37183fb1aaa022c0598d4d190616c40658005002a2fcc94e953f040a063a003c177000e007c004806f07d206cc025860b1a3a267405e8069010a0a1403240098dc6022a003c17d003e05cc8ee88950012118400880d5000e02bc0ca81cf02e618fc3678070800f11840b98017000e0904609401780ae52ba004c02302ee477444d8863003e05cc0048c0b07461a3402a8007002e097c12e8057000a06a40d0809f03e6088406591530055002601191dd112a437487183e9001201746d540098c164fec3b784f50d821da46918009193d008e0bb91dd112e441400f8173279e03142d880cb0016076413c84650bce01dc888401f82ee06f400f8005009d007e88886e30366057409480510a1e008c3f284db013a020402980290132007c025876d0ede032c000806880a3057402891111b3e0044027403b80760274069816e803b459400e403b82ba05cc0948079013a00ea02ec1b3011203440d0809d00e60202014c19500ba034c01480a70172136c0298139018202340478d60808f119406c85e68087011c0214029808e178a006c00d00510056006801480a7083c03e403180a600c2019c0330061005e006801681b3011c0b34025841e009206bc20f03810136026803081ab083c11d40d3858200c2068c0470469033e006812c803f007c01840cd844e00c2065c20f038d031e49e8030817f4eac01840bda43600c205dd0d3006102e60238506816f568c01840b5ab9e00c2059d55f006102c670f8030815b376401840ab808e44da054c20f120d029e023892a8147003493740a1808e169204dc0cf0061025e0688030812b083c077408f801a1bfa046c11d0061021e0068bd4810b00346774083801a363a03cc04702d5004e0098ed2803337940184011801a004400c815d01110156018800d010e00540464049a6e200c60be820f00622c4a01cc1b314e500c60bc820f07d210a403c805500922ca40188431112a225c882896b01062cec107800d21ba438c59c879d1bda00e203cc00d041e2ce40248b2907860fa457483fb033a08940d981fb07fa08dc02d85170cc61adc36680790862226c40187170dce1f2c59a8afd187e2b0a03cc00d041e06cc0248b2916720f0c574805b07f608dc36681ea809301e40b981fb009100ee039803a80f3012403c81b3011101e604e80791cde06840404079800a4d4c00681d3010101ce9a98088807700ec040404982f2083c0248079085201cc561823b0382225457e89291ba20212045c12902e60622044c047046a003a024c0730092083c03c8b33133a2bf2024c20f02f22b0c006820f00e62ce4024860b00f20fa427a8af123ee38dc3b489511a3a2c1a042c20f15d101ce1078b3a8093083c59d820f00f205e459a8ac316660124b59820f15862cd448c891d123e441442388072ba224a49a88afd00e62ba2024c00d041e0122041c20f158501e6107808a805b00b4007404183be010201cd427007101de0948a60802305f40084075801a2efa038c129218d01be0068da880d7003462f4069801a34a2032c00d194901860be8d4680b704cc53e4057801a546202ac20f00aa10442018b1880ab083c55e84051599011e0be8046809700346db4047830a06ec0238bc1041e012c0eb876d09c9012e107804b07d206ec0c2804703ae13940aa8bc0809706140238b9a80932a6402a4047841e012c0dd800d008e012454c9423123e201c02b40498092012e1078047009606140dd81050bfe208c520404b83763552023c1bb0096011c2018d54808f06ec0258d55041e012c0dd8b3b041e0fa40eb81bb009613942ff91dd26e243ac44a889701ea3644871910526a2070c0b4805b18c2387c0238daa80b706ec695841b0bb60a243a58c130456001a025c20f009622540248057a3ba2c4a025c20f03ae) (ReplayFast.packedGroup 4 0x5f400480070eda2e8400b8897220a02dc0078bb6801300240be8003173500260018009019e000c00486e700220eec20284f1002a225c88280ad176e004c5e7800102e601ec0058291177207340064011800600740438017112e226402483e9220a20045db8013179e00445c38a7b177217bc9e780b1036e031400d40118006005c0098bcf112e4414ae88011177100763e6817d0006225486e93fd01221eec2e188991002225c882801900920fa405d81b7037203145d7801b8006052c5af801b02e6000410c8b8f07324f0c3cd88651771006e144800b07f60af200cc00300e90026004801791e60056001894907fa1014278856716b210cc1d7822f073e2e1c17e83dd020637e451e814502660fe402184ea8013019c44a90dd0f720022009c0030566003e00785b117710036ae88b868013000c5e04007801201ec0034009800605e41648bb8800f0acc0494005912e441405b400382fa001c002800900060054006800f0026310c5f98d4d016220cc02e90e321ba355430584110166508c360937f0f76320c373816901ea1da43b7921f1a09004e003800500120fa48ee8895002e225c882805d0025005e86e90e3080605cc30580c928461b043dd80910dce05a43b4800b0156169c2ae87e51312028ca70805f08c6164a009cdab0162)) (q (ReplayFast.packedGroup 3 0x2a40198f188013000c000800503062ebc003c003003200041e180b7009244141fe8897044a10cc1cf8b5a800b0174000c17d00062e6c003800102e6001420288f3000e00040b98897220a02dc0018bae800b05f40018ba1176e001400b400180062f040be800300121dbc3b6809100022e3a003c00302fa2e6c0be8003001a024403d8bb9001e101400880070006025c5d7400782fa000c0078405001a024403d8bb90016001c0048769002203143f282790a1e028423285e680230fa42f7897e801f05f40018007001a02445d0801700f6002c44b8bb9220a57449e78b87018a00c40b880770fca011c287400d8006) (ReplayFast.packedGroup 1 0xbc800302fa2e6c00080050092001c1fe8180800b000c0048bb90bde0014000800b189e02ec06683fd03022df2005c001036600141fd82250446)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42416 : (runProg 6 (evenMask 217) (s42416,get4 s42416 0) p42416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h60 h64 h76 h80 h88 h103 h108 h115 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u124 := (R u60 Z3052 60)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s42416 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3333,(R Z7611 u64 64),(R u1 Z3 1)⟩,⟨Z907,(R (R Z4439 u39 39) u103 103),Z907,Z907⟩,⟨(R u29 Z1555 29),Z5378,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),(R (R Z6402 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3569,(R Z7722 u64 64),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),(R (R Z4630 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1788 u39 39),Z5532,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2628,(R (R Z6825 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z317,Z3829,Z317,Z317⟩,⟨(R u93 Z1287 93),Z4837,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1963,Z5649,Z1963,Z1963⟩,⟨(R Z2835 u115 115),(R (R Z7083 u24 24) u88 88),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R u76 Z542 76),Z4226,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1406,Z5241,Z1406,Z1406⟩,⟨(R Z2184 u108 108),Z5775,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3046 u115 115) u124 124),(R (R Z7334 u24 24) u88 88),(R (R Z3046 u115 115) u124 124),(R (R Z3046 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3397,(R (R Z7646 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z936,Z4491,Z936,Z936⟩,⟨(R u93 Z1593 93),Z5411,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2476 80),(R (R Z6486 u24 24) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u76 Z178 76),Z3620,Z7770,(R u76 Z178 76)⟩,⟨(R Z1116 u24 24),Z4676,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 Z1827 44),(R (R Z5560 u39 39) u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2678 u115 115) u124 124),Z6857,(R (R Z2678 u115 115) u124 124),(R (R Z2678 u115 115) u124 124)⟩⟩,⟨⟨Z360,Z3931,Z360,Z360⟩,⟨Z1330,Z4862,Z1330,Z1330⟩,⟨Z2045,Z5679,Z2045,Z2045⟩,⟨Z2869,Z7125,Z2869,Z2869⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4269,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u60 Z1428 60),Z5267,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2236 u108 108),Z5810,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7376 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,(R (R Z7664 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R Z988 u115 115),Z4534,(R Z988 u115 115),(R Z988 u115 115)⟩,⟨(R u80 Z1651 80),Z5454,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2519 113),(R Z6598 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3691,Z7840,(R u65 Z239 65)⟩,⟨(R Z1147 u88 88),Z4775,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1854,(R (R Z5590 u39 39) u103 103),Z1854,Z1854⟩,⟨(R Z2758 u62 62),Z6907,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4014,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,Z4889,Z1354,Z1354⟩,⟨Z2073,Z5711,Z2073,Z2073⟩,⟨Z2916,Z7221,Z2916,Z2916⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4334,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5291 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5846,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3242,(R (R Z7509 u24 24) u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3506,Z7689,(R u1 Z91 1)⟩,⟨Z1017,(R (R Z4591 u39 39) u103 103),Z1017,Z1017⟩,⟨Z1749,(R (R Z5487 u39 39) u103 103),Z1749,Z1749⟩,⟨(R u113 Z2552 113),(R (R Z6767 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z285,Z3763,Z285,Z285⟩,⟨Z1193,Z4798,Z1193,Z1193⟩,⟨(R Z1920 u103 103),(R (R Z5617 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2779,Z6984,Z2779,Z2779⟩⟩,⟨⟨(R u76 Z500 76),Z4198,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1382,Z5215,Z1382,Z1382⟩,⟨(R u109 Z2128 109),Z5739,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u126 Z2989 126),Z7266,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z830,Z4378,Z830,Z830⟩,⟨(R (R u93 Z1499 93) u125 125),Z5335,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2326 109),Z6087,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u126 Z3304 126),(R (R Z7572 u24 24) u88 88),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3341,(R Z7622 u64 64),(R u1 Z11 1)⟩,⟨Z922,Z4450,Z922,Z922⟩,⟨(R u29 Z1565 29),Z5385,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),Z6414,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z147,Z3589,(R Z7732 u64 64),Z147⟩,⟨(R u93 Z1070 93),(R (R Z4635 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1813 u103 103),Z5537,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2644,Z6829,Z2644,Z2644⟩⟩,⟨⟨Z334,Z3855,Z334,Z334⟩,⟨Z1304,Z4842,Z1304,Z1304⟩,⟨Z1969,Z5657,Z1969,Z1969⟩,⟨Z2840,(R (R Z7108 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u76 Z546 76),Z4232,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1410,Z5247,Z1410,Z1410⟩,⟨(R Z2188 u108 108),(R (R Z5789 u39 39) u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3051 u115 115),(R (R Z7339 u24 24) u88 88),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,(R (R Z7650 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z957,Z4500,Z957,Z957⟩,⟨Z1606,Z5425,Z1606,Z1606⟩,⟨(R u49 Z2490 49),Z6494,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u76 Z184 76),Z3639,(R Z7786 u64 64),(R u76 Z184 76)⟩,⟨(R Z1121 u24 24),Z4696,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u44 Z1832 44),Z5566,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2708 113),Z6861,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3984,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1337,(R (R Z4868 u39 39) u103 103),Z1337,Z1337⟩,⟨Z2049,(R (R Z5683 u39 39) u103 103),Z2049,Z2049⟩,⟨Z2877,Z7139,Z2877,Z2877⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4284 u39 39) u103 103),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u76 Z1442 76),Z5272,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2240 u108 108),(R (R Z5819 u39 39) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 Z3198 126),Z7492,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,(R (R Z7674 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z993,Z4551,Z993,Z993⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5463,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),Z6720,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3726,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1164,Z4779,Z1164,Z1164⟩,⟨Z1863,Z5598,Z1863,Z1863⟩,⟨Z2764,(R (R Z6947 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z455,(R (R Z4020 u39 39) u103 103),Z455,Z455⟩,⟨Z1358,Z5196,Z1358,Z1358⟩,⟨(R Z2077 u103 103),Z5718,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u113 Z2933 113),(R (R Z7232 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4340 u39 39) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1481 29),Z5297,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2304 45),Z5859,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3254,Z7516,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3528,Z7702,(R u1 Z101 1)⟩,⟨Z1024,Z4602,Z1024,Z1024⟩,⟨Z1753,Z5495,Z1753,Z1753⟩,⟨(R u113 Z2556 113),Z6801,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3773,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1197 u88 88),(R (R Z4805 u39 39) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1937,(R (R Z5625 u39 39) u103 103),Z1937,Z1937⟩,⟨Z2789,Z6993,Z2789,Z2789⟩⟩,⟨⟨Z512,Z4206,Z512,Z512⟩,⟨Z1386,Z5221,Z1386,Z1386⟩,⟨(R u44 Z2150 44),(R (R Z5753 u39 39) u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2999,(R Z7282 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4397,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5347,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2331 45),Z6126,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3315 u124 124),Z7579,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3355,(R (R Z7637 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z927,Z4470,Z927,Z927⟩,⟨(R u29 Z1569 29),(R (R Z5393 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2412 109),(R (R Z6451 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z163 u12 12),Z3596,Z7742,(R Z163 u12 12)⟩,⟨(R u93 Z1083 93),(R (R Z4648 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1818,Z5545,Z1818,Z1818⟩,⟨Z2651,Z6840,Z2651,Z2651⟩⟩,⟨⟨(R Z348 u103 103),Z3868,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1315,Z4850,Z1315,Z1315⟩,⟨Z1974,(R (R Z5664 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2852,(R (R Z7113 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨Z554,Z4250,Z554,Z554⟩,⟨Z1414,Z5252,Z1414,Z1414⟩,⟨(R u44 Z2199 44),(R (R Z5795 u39 39) u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z7350,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3427,(R (R Z7655 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z967,Z4516,Z967,Z967⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5434,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z6527,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z190,Z3647,Z7805,Z190⟩,⟨Z1138,Z4719,Z1138,Z1138⟩,⟨(R u44 Z1836 44),Z5572,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2720 113),Z6874,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3992,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1344,Z4875,Z1344,Z1344⟩,⟨(R Z2053 u39 39),Z5692,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2887,(R Z7151 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4314,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1450,Z5278,Z1450,Z1450⟩,⟨(R u60 (R u44 Z2245 44) 60),(R (R Z5827 u39 39) u103 103),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7500 u64 64),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3493,(R (R Z7679 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z1003,(R (R Z4559 u39 39) u103 103),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5474,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z6736 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3735,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1171 u24 24),Z4785,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1868 u108 108),Z5602,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 Z2771 126),(R (R Z6973 u24 24) u88 88),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u14 Z476 14),Z4034,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1363,Z5201,Z1363,Z1363⟩,⟨(R Z2081 u103 103),(R (R Z5727 u39 39) u103 103),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2946,(R (R Z7236 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4350,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1486 93),Z5303,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),Z5986,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3261 u125 125),Z7533,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,Z7708,(R u65 Z115 65)⟩,⟨Z1031,Z4618,Z1031,Z1031⟩,⟨Z1758,(R (R Z5513 u39 39) u103 103),Z1758,Z1758⟩,⟨(R u49 Z2578 49),Z6813,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3801,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1254,(R (R Z4818 u39 39) u103 103),Z1254,Z1254⟩,⟨Z1946,(R (R Z5631 u39 39) u103 103),Z1946,Z1946⟩,⟨Z2802,Z7013,Z2802,Z2802⟩⟩,⟨⟨Z531,Z4215,Z531,Z531⟩,⟨Z1394,Z5228,Z1394,Z1394⟩,⟨Z2161,Z5760,Z2161,Z2161⟩,⟨(R u60 Z3008 60),Z7311,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4408,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),Z5362,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6187 u24 24) u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3320,Z7585,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R (R Z7641 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z931,(R (R Z4484 u39 39) u103 103),Z931,Z931⟩,⟨(R u93 Z1583 93),Z5402,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2435,(R (R Z6470 u24 24) u88 88),Z2435,Z2435⟩⟩,⟨⟨(R Z167 u12 12),Z3616,Z7754,(R Z167 u12 12)⟩,⟨Z1101,Z4654,Z1101,Z1101⟩,⟨(R u44 Z1823 44),Z5552,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2673,(R Z6847 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R Z352 u103 103),Z3882,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1323,Z4858,Z1323,Z1323⟩,⟨Z2041,(R (R Z5672 u39 39) u103 103),Z2041,Z2041⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z7117 u24 24) u64 64) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z564,Z4258,Z564,Z564⟩,⟨(R u60 Z1420 60),Z5258,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2231,Z5802,Z2231,Z2231⟩,⟨(R u60 (R u44 Z3072 44) 60),Z7367,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3455,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u1 Z40 1)⟩,⟨Z983,(R (R Z4523 u39 39) u103 103),Z983,Z983⟩,⟨Z1639,Z5442,Z1639,Z1639⟩,⟨(R u113 Z2515 113),(R Z6566 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3675,Z7815,(R u65 Z226 65)⟩,⟨(R Z1143 u88 88),Z4770,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1847,Z5580,Z1847,Z1847⟩,⟨Z2737,(R (R Z6889 u24 24) u88 88),Z2737,Z2737⟩⟩,⟨⟨(R Z402 u88 88),Z4006,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1350,(R (R Z4879 u39 39) u103 103),Z1350,Z1350⟩,⟨Z2069,Z5701,Z2069,Z2069⟩,⟨(R Z2891 u88 88),(R (R Z7203 u24 24) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4322,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R Z1461 u124 124),(R (R Z5285 u39 39) u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u44 Z2253 44),Z5838,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3233 u64 64),(R (R Z7504 u24 24) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3500,(R (R Z7683 u24 24) u88 88),Z87⟩,⟨(R Z1010 u24 24),Z4570,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1734,(R (R Z5481 u39 39) u103 103),Z1734,Z1734⟩,⟨(R u49 Z2532 49),Z6746,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3758,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1187,(R (R Z4791 u39 39) u103 103),Z1187,Z1187⟩,⟨(R u45 Z1879 45),(R (R Z5609 u39 39) u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u126 Z2775 126),(R (R Z6978 u24 24) u88 88),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u76 Z488 76),Z4190,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1374,Z5207,Z1374,Z1374⟩,⟨(R u109 Z2115 109),Z5733,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2962 60),(R Z7247 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4367,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1491 93),Z5317,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),Z6046,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 Z3294 126),(R (R Z7567 u24 24) u88 88),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3559,Z7718,(R u65 Z125 65)⟩,⟨(R Z1038 u88 88),(R (R Z4625 u39 39) u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1762,(R (R Z5524 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2588 49),(R (R Z6820 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z305,Z3823,Z305,Z305⟩,⟨(R u29 Z1267 29),Z4828,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1956,Z5639,Z1956,Z1956⟩,⟨Z2817,(R Z7026 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R Z536 u12 12),Z4220,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1401,Z5236,Z1401,Z1401⟩,⟨Z2180,(R (R Z5764 u39 39) u103 103),Z2180,Z2180⟩,⟨Z3037,Z7323,Z3037,Z3037⟩⟩,⟨⟨Z898,Z4423,Z898,Z898⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5374 u39 39) u103 103),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2360 109),Z6250,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3326,Z7599,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3335,Z7618,(R u1 Z7 1)⟩,⟨Z908,Z4442,Z908,Z908⟩,⟨(R u29 Z1556 29),Z5381,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),(R (R Z6403 u24 24) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3572,Z7723,(R u65 Z130 65)⟩,⟨(R u29 Z1050 29),(R (R Z4631 u39 39) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1789,(R (R Z5534 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u60 Z2633 60),(R (R Z6826 u24 24) u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z323 u39 39),Z3830,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1292 93),Z4838,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1966,Z5653,Z1966,Z1966⟩,⟨(R (R Z2836 u103 103) u115 115),(R (R Z7095 u24 24) u88 88),(R (R Z2836 u103 103) u115 115),(R (R Z2836 u103 103) u115 115)⟩⟩,⟨⟨(R u76 Z543 76),Z4228,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1407,Z5242,Z1407,Z1407⟩,⟨(R Z2185 u108 108),Z5779,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3047 u115 115) u124 124),(R (R Z7335 u24 24) u88 88),(R (R Z3047 u115 115) u124 124),(R (R Z3047 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3399,(R (R Z7647 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z941,Z4492,Z941,Z941⟩,⟨(R u93 Z1594 93),Z5414,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2477 80),(R (R Z6487 u24 24) u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩⟩,⟨⟨Z179,Z3632,Z7773,Z179⟩,⟨(R Z1117 u24 24),Z4692,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1828,(R (R Z5561 u39 39) u103 103),Z1828,Z1828⟩,⟨(R (R Z2679 u115 115) u124 124),Z6858,(R (R Z2679 u115 115) u124 124),(R (R Z2679 u115 115) u124 124)⟩⟩,⟨⟨Z366,Z3955,Z366,Z366⟩,⟨Z1332,Z4863,Z1332,Z1332⟩,⟨Z2046,(R (R Z5680 u39 39) u103 103),Z2046,Z2046⟩,⟨Z2871,Z7126,Z2871,Z2871⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4270,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u60 Z1431 60),Z5268,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2237 u108 108),Z5813,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 Z3195 126),Z7383,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,(R (R Z7665 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z989,Z4536,Z989,Z989⟩,⟨(R Z1654 u88 88),(R (R Z5456 u39 39) u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2520 113),Z6606,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z244,Z3696,(R Z7842 u64 64),Z244⟩,⟨Z1148,(R (R Z4776 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1856,Z5591,Z1856,Z1856⟩,⟨(R Z2760 u62 62),Z6909,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4016,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z4897,Z1355,Z1355⟩,⟨Z2074,Z5713,Z2074,Z2074⟩,⟨(R u113 Z2921 113),(R (R Z7227 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4336,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1474 29),Z5292,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),Z5849,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3243,(R (R Z7510 u24 24) u88 88),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3512,(R Z7696 u64 64),(R u1 Z92 1)⟩,⟨Z1018,(R (R Z4592 u39 39) u103 103),Z1018,Z1018⟩,⟨Z1750,Z5488,Z1750,Z1750⟩,⟨(R u113 Z2553 113),Z6770,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z286,Z3764,Z286,Z286⟩,⟨Z1194,Z4800,Z1194,Z1194⟩,⟨Z1924,Z5619,Z1924,Z1924⟩,⟨(R u126 Z2780 126),Z6990,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u76 Z501 76),Z4200,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1383,Z5216,Z1383,Z1383⟩,⟨Z2133,Z5742,Z2133,Z2133⟩,⟨(R u126 Z2990 126),Z7270,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4386,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,Z5339,Z1500,Z1500⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6098 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R u126 Z3305 126),(R (R Z7575 u24 24) u88 88),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3351,(R (R Z7633 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z923,Z4452,Z923,Z923⟩,⟨(R u29 Z1566 29),(R (R Z5390 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),Z6418,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z148,Z3591,Z7733,Z148⟩,⟨(R u93 Z1076 93),(R (R Z4636 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1814 u103 103) u115 115),Z5541,(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,⟨(R u60 Z2645 60),Z6831,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z340,Z3860,Z340,Z340⟩,⟨Z1307,Z4843,Z1307,Z1307⟩,⟨Z1971,Z5658,Z1971,Z1971⟩,⟨Z2841,(R (R Z7109 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u76 Z547 76),Z4234,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1411,Z5248,Z1411,Z1411⟩,⟨Z2189,(R (R Z5790 u39 39) u103 103),Z2189,Z2189⟩,⟨(R u60 Z3054 60),(R (R Z7341 u24 24) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3422,(R (R (R Z7651 u24 24) u64 64) u88 88),(R u65 Z32 65)⟩,⟨Z959,Z4510,Z959,Z959⟩,⟨(R (R Z1627 u16 16) u24 24),Z5426,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2491 49),Z6498,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3641,(R Z7790 u64 64),(R u76 Z185 76)⟩,⟨Z1127,Z4705,Z1127,Z1127⟩,⟨(R u44 Z1833 44),Z5567,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2713 113),(R Z6862 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3986,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1341,Z4869,Z1341,Z1341⟩,⟨Z2050,(R (R Z5686 u39 39) u103 103),Z2050,Z2050⟩,⟨Z2878,Z7143,Z2878,Z2878⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4294,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1444,Z5273,Z1444,Z1444⟩,⟨Z2241,(R (R Z5822 u39 39) u103 103),Z2241,Z2241⟩,⟨(R u126 Z3199 126),Z7495,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,(R (R Z7676 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z997,Z4556,Z997,Z997⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5465 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6723,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u14 Z256 14),Z3729,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1167,Z4780,Z1167,Z1167⟩,⟨(R Z1865 u108 108),Z5599,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u126 Z2768 126),(R (R Z6959 u24 24) u88 88),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z459,Z4022,Z459,Z459⟩,⟨Z1359,Z5197,Z1359,Z1359⟩,⟨(R Z2078 u103 103),Z5720,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u113 Z2934 113),(R (R Z7233 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z758 80),Z4342,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5298,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2307 45),Z5865,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3258 u125 125),Z7519,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3531,(R Z7704 u64 64),(R u1 Z102 1)⟩,⟨Z1025,Z4603,Z1025,Z1025⟩,⟨Z1754,Z5498,Z1754,Z1754⟩,⟨(R u113 Z2557 113),(R Z6805 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3774,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1198 u88 88),Z4806,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1940,(R (R Z5626 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2791,Z6995,Z2791,Z2791⟩⟩,⟨⟨Z524,Z4210,Z524,Z524⟩,⟨Z1388,Z5224,Z1388,Z1388⟩,⟨(R u44 Z2151 44),Z5754,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u60 Z3003 60),Z7307,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4401,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),(R (R Z5355 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6166 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3317,Z7580,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,(R (R Z7638 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z928,Z4476,Z928,Z928⟩,⟨(R u93 Z1580 93),(R (R Z5396 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2420 109),(R (R Z6454 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z164,Z3613,Z7743,Z164⟩,⟨(R u93 Z1088 93),Z4650,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1820 44),Z5546,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2666,Z6842,Z2666,Z2666⟩⟩,⟨⟨(R Z349 u103 103),Z3875,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1316,(R (R Z4851 u39 39) u103 103),Z1316,Z1316⟩,⟨Z1975,Z5667,Z1975,Z1975⟩,⟨(R Z2861 u64 64),(R (R Z7114 u24 24) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z556,Z4252,Z556,Z556⟩,⟨Z1415,Z5253,Z1415,Z1415⟩,⟨Z2209,Z5796,Z2209,Z2209⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z7352 u64 64),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3451,(R (R Z7656 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z968,Z4520,Z968,Z968⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5435 u39 39) u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),Z6534,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3649,Z7806,Z194⟩,⟨Z1139,Z4720,Z1139,Z1139⟩,⟨Z1837,Z5573,Z1837,Z1837⟩,⟨(R u113 Z2726 113),Z6875,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3996,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1347,(R (R Z4876 u39 39) u103 103),Z1347,Z1347⟩,⟨Z2056,Z5693,Z2056,Z2056⟩,⟨(R Z2888 u88 88),(R (R Z7176 u24 24) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4316,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u76 Z1451 76),Z5279,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u44 Z2247 44),(R (R Z5828 u39 39) u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R (R Z7501 u24 24) u88 88),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R (R Z7680 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z1004,(R (R Z4560 u39 39) u103 103),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5475,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),Z6737,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z263,Z3739,Z263,Z263⟩,⟨(R Z1172 u24 24),Z4786,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1869 u108 108),Z5603,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2772,(R (R Z6974 u24 24) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u14 Z477 14),Z4036,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1368,Z5202,Z1368,Z1368⟩,⟨Z2082,(R (R Z5728 u39 39) u103 103),Z2082,Z2082⟩,⟨(R u60 Z2949 60),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4352,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1487 93),Z5306,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),Z5998,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3263 u125 125),Z7552,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3538,Z7709,(R u65 Z116 65)⟩,⟨Z1035,Z4619,Z1035,Z1035⟩,⟨Z1759,Z5514,Z1759,Z1759⟩,⟨(R u49 Z2579 49),(R Z6817 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3810,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u29 Z1255 29),Z4819,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1948,Z5632,Z1948,Z1948⟩,⟨Z2805,Z7014,Z2805,Z2805⟩⟩,⟨⟨(R Z533 u12 12),Z4216,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1395,Z5229,Z1395,Z1395⟩,⟨Z2170,(R (R Z5761 u39 39) u103 103),Z2170,Z2170⟩,⟨(R u60 Z3009 60),Z7314,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z883,Z4418,Z883,Z883⟩,⟨(R u93 Z1528 93),(R (R Z5365 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),Z6190,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3321,Z7586,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3392,(R (R (R Z7642 u24 24) u64 64) u88 88),(R u65 Z23 65)⟩,⟨Z932,Z4486,Z932,Z932⟩,⟨(R u93 Z1590 93),Z5403,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6474 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u76 Z172 76),Z3617,Z7756,(R u76 Z172 76)⟩,⟨Z1102,Z4656,Z1102,Z1102⟩,⟨Z1824,Z5553,Z1824,Z1824⟩,⟨(R (R Z2675 u115 115) u124 124),Z6848,(R (R Z2675 u115 115) u124 124),(R (R Z2675 u115 115) u124 124)⟩⟩,⟨⟨Z353,Z3883,Z353,Z353⟩,⟨Z1327,Z4859,Z1327,Z1327⟩,⟨Z2042,Z5673,Z2042,Z2042⟩,⟨(R (R Z2866 u24 24) u64 64),Z7118,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4260,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u60 Z1422 60),(R (R Z5260 u39 39) u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2232,Z5803,Z2232,Z2232⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7369 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3456,(R (R Z7661 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R Z984 u115 115),(R (R Z4524 u39 39) u103 103),(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u80 Z1642 80),Z5448,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2516 113),(R Z6567 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3679,(R Z7816 u64 64),(R u65 Z227 65)⟩,⟨(R Z1144 u88 88),Z4771,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1848,Z5587,Z1848,Z1848⟩,⟨Z2750,Z6890,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z408 1),Z4008,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1351,(R (R Z4882 u39 39) u103 103),Z1351,Z1351⟩,⟨Z2070,Z5708,Z2070,Z2070⟩,⟨(R Z2892 u88 88),Z7209,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4324,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1468 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z5839,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R Z3234 u64 64),(R (R Z7506 u24 24) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3501,(R (R (R Z7684 u24 24) u64 64) u88 88),Z88⟩,⟨(R Z1011 u24 24),Z4576,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1735,(R (R Z5482 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2549 113),(R (R Z6752 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z276,Z3759,Z276,Z276⟩,⟨Z1190,Z4792,Z1190,Z1190⟩,⟨(R u109 Z1905 109),Z5612,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2776,(R (R Z6979 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u76 Z489 76),Z4192,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1376,Z5209,Z1376,Z1376⟩,⟨(R u109 Z2116 109),Z5734,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u126 Z2978 126),(R Z7256 u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4368,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1493 93),Z5322,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),(R (R Z6054 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3298,(R (R Z7568 u24 24) u88 88),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3563,Z7719,(R u65 Z126 65)⟩,⟨(R Z1040 u88 88),(R (R Z4627 u39 39) u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1763,Z5525,Z1763,Z1763⟩,⟨(R u49 Z2589 49),(R (R Z6821 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z306,Z3825,Z306,Z306⟩,⟨Z1278,Z4829,Z1278,Z1278⟩,⟨Z1957,Z5642,Z1957,Z1957⟩,⟨Z2822,(R (R Z7041 u24 24) u88 88),Z2822,Z2822⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4222 u39 39) u103 103),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1402,Z5237,Z1402,Z1402⟩,⟨Z2181,(R (R Z5767 u39 39) u103 103),Z2181,Z2181⟩,⟨Z3038,Z7326,Z3038,Z3038⟩⟩,⟨⟨Z900,Z4424,Z900,Z900⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5375,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6286,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3327,Z7602,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3337,Z7619,(R u1 Z9 1)⟩,⟨Z920,Z4447,Z920,Z920⟩,⟨(R u29 Z1557 29),(R (R Z5382 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2386 45),Z6406,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z139,Z3574,Z7724,Z139⟩,⟨(R u29 Z1057 29),(R (R Z4632 u39 39) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1800,Z5535,Z1800,Z1800⟩,⟨(R u60 Z2639 60),(R (R Z6827 u24 24) u88 88),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z329,Z3835,Z329,Z329⟩,⟨(R u93 Z1293 93),Z4840,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1967,(R (R Z5655 u39 39) u103 103),Z1967,Z1967⟩,⟨(R (R Z2838 u103 103) u115 115),Z7105,(R (R Z2838 u103 103) u115 115),(R (R Z2838 u103 103) u115 115)⟩⟩,⟨⟨(R u76 Z544 76),Z4230,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1408,Z5243,Z1408,Z1408⟩,⟨(R Z2186 u108 108),Z5782,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3049 u115 115) u124 124),(R (R Z7337 u24 24) u88 88),(R (R Z3049 u115 115) u124 124),(R (R Z3049 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3412,(R (R Z7648 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z953,Z4493,Z953,Z953⟩,⟨(R u93 Z1595 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u80 Z2481 80),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩⟩,⟨⟨(R u76 Z181 76),Z3633,(R Z7775 u64 64),(R u76 Z181 76)⟩,⟨(R Z1118 u24 24),Z4693,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u44 Z1829 44),(R (R Z5562 u39 39) u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2682 49),Z6859,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3982,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1333,Z4864,Z1333,Z1333⟩,⟨Z2047,(R (R Z5681 u39 39) u103 103),Z2047,Z2047⟩,⟨Z2872,Z7135,Z2872,Z2872⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4278,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1440,(R (R Z5269 u39 39) u103 103),Z1440,Z1440⟩,⟨(R Z2238 u108 108),(R (R Z5817 u39 39) u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3196 126),Z7385,(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,(R (R (R Z7666 u24 24) u64 64) u88 88),(R u65 Z62 65)⟩,⟨Z991,Z4538,Z991,Z991⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5457,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z6670 u64 64),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩⟩,⟨⟨Z247,Z3713,Z247,Z247⟩,⟨Z1160,Z4777,Z1160,Z1160⟩,⟨Z1857,Z5592,Z1857,Z1857⟩,⟨(R u126 Z2762 126),(R (R Z6920 u24 24) u88 88),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4018 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,Z5194,Z1356,Z1356⟩,⟨Z2075,Z5716,Z2075,Z2075⟩,⟨(R u113 Z2927 113),(R (R Z7229 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4338 u39 39) u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1476 29),Z5293,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2300 45),Z5853,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3244,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3524,Z7697,(R u1 Z99 1)⟩,⟨Z1019,Z4596,Z1019,Z1019⟩,⟨Z1751,Z5489,Z1751,Z1751⟩,⟨(R u113 Z2554 113),Z6774,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z289,Z3765,Z289,Z289⟩,⟨(R Z1195 u88 88),Z4803,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1930,Z5620,Z1930,Z1930⟩,⟨Z2783,(R Z6991 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z505,Z4202,Z505,Z505⟩,⟨Z1384,Z5217,Z1384,Z1384⟩,⟨Z2136,Z5743,Z2136,Z2136⟩,⟨(R u126 Z2991 126),(R Z7271 u64 64),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4390 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),(R (R Z5344 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z6118,Z2329,Z2329⟩,⟨(R u126 Z3306 126),(R (R Z7576 u24 24) u88 88),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3352,(R (R Z7634 u24 24) u88 88),(R u1 Z14 1)⟩,⟨Z924,Z4466,Z924,Z924⟩,⟨(R u29 Z1567 29),(R (R Z5391 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),Z6426,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z160,Z3594,Z7738,Z160⟩,⟨(R u93 Z1077 93),(R (R Z4646 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1815 u115 115),Z5542,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u60 Z2646 60),Z6837,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z343,Z3861,Z343,Z343⟩,⟨Z1309,Z4844,Z1309,Z1309⟩,⟨Z1972,Z5662,Z1972,Z1972⟩,⟨Z2843,(R (R Z7110 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u76 Z548 76),Z4236,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1412,Z5249,Z1412,Z1412⟩,⟨(R u44 Z2197 44),(R (R Z5791 u39 39) u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3424,(R (R Z7652 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z960,Z4512,Z960,Z960⟩,⟨(R (R Z1628 u24 24) u64 64),Z5432,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2497 49),Z6502,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z186,Z3642,(R Z7796 u64 64),Z186⟩,⟨Z1128,Z4706,Z1128,Z1128⟩,⟨Z1834,Z5568,Z1834,Z1834⟩,⟨(R u113 Z2714 113),Z6869,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3988,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1342,Z4871,Z1342,Z1342⟩,⟨(R Z2051 u39 39),Z5688,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2880,Z7146,Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4296,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u76 Z1445 76),Z5276,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u44 Z2243 44),(R (R Z5823 u39 39) u103 103),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u126 (R Z3205 u125 125) 126),Z7496,(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u65 Z66 65)⟩,⟨Z998,(R (R Z4557 u39 39) u103 103),Z998,Z998⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5468,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),Z6726,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u14 Z258 14),Z3732,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1169 u24 24),Z4783,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1866 u108 108),(R (R Z5600 u39 39) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 Z2769 126),(R (R Z6971 u24 24) u88 88),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u14 Z465 14),Z4026,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1360,Z5198,Z1360,Z1360⟩,⟨(R Z2079 u103 103),(R (R Z5725 u39 39) u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u113 Z2939 113),(R (R Z7234 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z759 80),Z4346,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1484 93),Z5299,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5978,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3259 u125 125),Z7520,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3533,Z7706,(R u1 Z103 1)⟩,⟨Z1029,Z4604,Z1029,Z1029⟩,⟨Z1755,Z5499,Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z296,Z3793,Z296,Z296⟩,⟨(R Z1199 u88 88),Z4812,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1943,(R (R Z5627 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2794,Z7003,Z2794,Z2794⟩⟩,⟨⟨Z525,Z4212,Z525,Z525⟩,⟨Z1390,Z5225,Z1390,Z1390⟩,⟨(R u44 Z2152 44),Z5755,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u60 Z3005 60),(R (R Z7308 u24 24) u88 88),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4404,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5356,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2334 45),Z6182,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3318,Z7582,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,(R (R Z7639 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z929,(R (R Z4482 u39 39) u103 103),Z929,Z929⟩,⟨(R u93 Z1581 93),Z5397,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),(R (R Z6458 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z165 u12 12),Z3614,Z7745,(R Z165 u12 12)⟩,⟨Z1091,Z4652,Z1091,Z1091⟩,⟨Z1821,Z5550,Z1821,Z1821⟩,⟨Z2667,Z6843,Z2667,Z2667⟩⟩,⟨⟨(R Z350 u103 103),Z3880,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1321,Z4852,Z1321,Z1321⟩,⟨Z1976,Z5668,Z1976,Z1976⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7115 u24 24) u88 88),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z557,Z4254,Z557,Z557⟩,⟨(R u60 Z1417 60),Z5254,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2229,Z5797,Z2229,Z2229⟩,⟨(R u60 Z3067 60),(R Z7361 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3452,(R (R Z7657 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z970,(R (R Z4521 u39 39) u103 103),Z970,Z970⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5437,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),Z6538,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3651,(R Z7807 u64 64),(R u1 Z195 1)⟩,⟨Z1140,Z4768,Z1140,Z1140⟩,⟨(R u44 Z1838 44),Z5576,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2731 u125 125),(R Z6877 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u80 Z394 80),Z3998,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1348,(R (R Z4877 u39 39) u103 103),Z1348,Z1348⟩,⟨Z2067,Z5694,Z2067,Z2067⟩,⟨(R Z2889 u88 88),Z7179,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4318,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u76 Z1453 76),Z5280,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u60 (R u44 Z2248 44) 60),(R (R Z5831 u39 39) u103 103),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7502 u24 24) u88 88),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u65 Z70 65)⟩,⟨Z1005,Z4564,Z1005,Z1005⟩,⟨Z1712,Z5476,Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z6740,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3741,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1173 u24 24),Z4788,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1870 u108 108),Z5607,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2773,(R (R Z6976 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u14 Z478 14),Z4046,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1369,Z5203,Z1369,Z1369⟩,⟨(R u45 Z2089 45),(R (R Z5731 u39 39) u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z2950 60),Z7242,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4356,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1489 93),Z5309,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),Z6006,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u126 Z3292 126),Z7554,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,Z7710,(R u65 Z117 65)⟩,⟨(R Z1036 u88 88),(R (R Z4621 u39 39) u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1760,Z5515,Z1760,Z1760⟩,⟨(R u49 Z2586 49),(R (R Z6818 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z300,Z3811,Z300,Z300⟩,⟨(R u29 Z1260 29),Z4826,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1949,Z5633,Z1949,Z1949⟩,⟨(R Z2810 u39 39),(R Z7015 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z534 u12 12),Z4218,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1396,Z5230,Z1396,Z1396⟩,⟨Z2171,(R (R Z5762 u39 39) u103 103),Z2171,Z2171⟩,⟨Z3018,(R (R Z7320 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z894,Z4420,Z894,Z894⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5366,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2357 109),(R Z6231 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3323,(R Z7587 u64 64),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3393,(R (R Z7643 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z933,Z4488,Z933,Z933⟩,⟨(R u93 Z1591 93),Z5407,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2470 80),(R (R Z6478 u24 24) u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R u76 Z175 76),Z3618,(R Z7758 u64 64),(R u76 Z175 76)⟩,⟨Z1113,Z4670,Z1113,Z1113⟩,⟨Z1825,Z5554,Z1825,Z1825⟩,⟨(R (R Z2676 u115 115) u124 124),Z6850,(R (R Z2676 u115 115) u124 124),(R (R Z2676 u115 115) u124 124)⟩⟩,⟨⟨Z354,Z3885,Z354,Z354⟩,⟨Z1328,(R (R Z4860 u39 39) u103 103),Z1328,Z1328⟩,⟨Z2043,Z5674,Z2043,Z2043⟩,⟨Z2867,Z7119,Z2867,Z2867⟩⟩,⟨⟨(R u76 Z593 76),Z4262,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1424,Z5261,Z1424,Z1424⟩,⟨Z2233,Z5806,Z2233,Z2233⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7371,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3458,(R (R Z7662 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R Z985 u115 115),Z4526,(R Z985 u115 115),(R Z985 u115 115)⟩,⟨(R u80 Z1644 80),Z5449,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2517 113),Z6570,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3689,(R Z7817 u64 64),(R u65 Z232 65)⟩,⟨(R Z1145 u88 88),Z4773,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1850,Z5588,Z1850,Z1850⟩,⟨(R Z2755 u62 62),Z6899,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u1 Z420 1),Z4010,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1352,Z4885,Z1352,Z1352⟩,⟨Z2071,(R (R Z5709 u39 39) u103 103),Z2071,Z2071⟩,⟨Z2893,(R (R Z7215 u24 24) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z724,Z4326,Z724,Z724⟩,⟨(R u29 Z1469 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z5842,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R Z3235 u64 64),(R (R Z7507 u24 24) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3503,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u1 Z89 1)⟩,⟨(R Z1014 u24 24),Z4587,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1736,(R (R Z5483 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2550 113),Z6759,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z277,Z3761,Z277,Z277⟩,⟨Z1191,Z4794,Z1191,Z1191⟩,⟨(R u109 Z1906 109),Z5613,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u126 Z2777 126),(R (R Z6980 u24 24) u88 88),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z495,Z4194,Z495,Z495⟩,⟨Z1380,Z5213,Z1380,Z1380⟩,⟨(R u109 Z2121 109),Z5737,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 Z2979 126),Z7259,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u80 Z823 80),Z4370,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1494 93),(R (R Z5332 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),(R (R Z6055 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3299,(R (R Z7569 u24 24) u88 88),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,Z7720,(R u65 Z127 65)⟩,⟨(R Z1041 u88 88),(R (R Z4628 u39 39) u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1765,Z5526,Z1765,Z1765⟩,⟨(R u49 Z2590 49),(R (R Z6823 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z308,Z3826,Z308,Z308⟩,⟨(R u93 Z1281 93),(R (R Z4830 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1960,Z5643,Z1960,Z1960⟩,⟨Z2828,Z7051,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4223 u39 39) u103 103),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1403,Z5238,Z1403,Z1403⟩,⟨Z2182,Z5768,Z2182,Z2182⟩,⟨Z3041,(R (R Z7332 u24 24) u88 88),Z3041,Z3041⟩⟩,⟨⟨Z901,Z4426,Z901,Z901⟩,⟨Z1553,Z5376,Z1553,Z1553⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6350,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3328,(R Z7604 u64 64),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3339,Z7620,(R u1 Z10 1)⟩,⟨Z921,Z4448,Z921,Z921⟩,⟨(R u29 Z1564 29),Z5383,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),Z6410,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z141,Z3575,Z7730,Z141⟩,⟨Z1065,(R (R Z4634 u39 39) u103 103),Z1065,Z1065⟩,⟨(R (R Z1812 u103 103) u115 115),Z5536,(R (R Z1812 u103 103) u115 115),(R (R Z1812 u103 103) u115 115)⟩,⟨(R u60 Z2643 60),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z332,Z3854,Z332,Z332⟩,⟨(R u93 Z1299 93),(R (R Z4841 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1968,Z5656,Z1968,Z1968⟩,⟨(R (R Z2839 u103 103) u115 115),(R (R Z7107 u24 24) u88 88),(R (R Z2839 u103 103) u115 115),(R (R Z2839 u103 103) u115 115)⟩⟩,⟨⟨(R u76 Z545 76),Z4231,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1409,Z5246,Z1409,Z1409⟩,⟨Z2187,Z5785,Z2187,Z2187⟩,⟨(R (R Z3050 u115 115) u124 124),(R (R Z7338 u24 24) u88 88),(R (R Z3050 u115 115) u124 124),(R (R Z3050 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3413,(R (R Z7649 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z954,Z4494,Z954,Z954⟩,⟨Z1604,Z5424,Z1604,Z1604⟩,⟨(R Z2482 u108 108),(R (R (R Z6491 u24 24) u64 64) u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u76 Z182 76),Z3637,Z7784,(R u76 Z182 76)⟩,⟨(R Z1119 u24 24),Z4694,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1830,(R (R Z5565 u39 39) u103 103),Z1830,Z1830⟩,⟨Z2705,Z6860,Z2705,Z2705⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3983,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1335,Z4867,Z1335,Z1335⟩,⟨Z2048,(R (R Z5682 u39 39) u103 103),Z2048,Z2048⟩,⟨Z2874,Z7137,Z2874,Z2874⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4282 u39 39) u103 103),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1441,Z5271,Z1441,Z1441⟩,⟨(R Z2239 u108 108),(R (R Z5818 u39 39) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u126 Z3197 126),(R (R Z7489 u24 24) u88 88),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,(R (R Z7673 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z992,Z4550,Z992,Z992⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5459,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,(R (R Z6719 u24 24) u88 88),Z2522,Z2522⟩⟩,⟨⟨(R u14 Z249 14),Z3725,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1161,Z4778,Z1161,Z1161⟩,⟨Z1860,Z5593,Z1860,Z1860⟩,⟨Z2763,Z6924,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4019 u39 39) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1357,Z5195,Z1357,Z1357⟩,⟨Z2076,(R (R Z5717 u39 39) u103 103),Z2076,Z2076⟩,⟨(R u113 Z2928 113),(R (R Z7230 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4339 u39 39) u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1477 29),Z5294,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2303 45),Z5856,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3246,Z7513,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3527,Z7699,(R u1 Z100 1)⟩,⟨Z1023,Z4598,Z1023,Z1023⟩,⟨Z1752,Z5494,Z1752,Z1752⟩,⟨(R u113 Z2555 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,Z3767,Z292,Z292⟩,⟨(R Z1196 u88 88),Z4804,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1936,Z5624,Z1936,Z1936⟩,⟨Z2787,Z6992,Z2787,Z2787⟩⟩,⟨⟨(R Z510 u78 78),Z4203,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1385,Z5218,Z1385,Z1385⟩,⟨Z2145,Z5746,Z2145,Z2145⟩,⟨(R Z2996 u124 124),Z7280,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4392 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1502 29),Z5345,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),(R (R Z6122 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3310,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R (R Z7635 u24 24) u88 88),(R u1 Z16 1)⟩,⟨Z926,Z4467,Z926,Z926⟩,⟨(R u29 Z1568 29),(R (R Z5392 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),(R (R Z6450 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z162 u12 12),Z3595,(R Z7740 u64 64),(R Z162 u12 12)⟩,⟨(R u93 Z1082 93),(R (R Z4647 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1817 u103 103) u115 115),(R (R Z5543 u39 39) u103 103),(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,⟨(R u60 Z2648 60),Z6839,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z347,Z3866,Z347,Z347⟩,⟨Z1310,Z4849,Z1310,Z1310⟩,⟨Z1973,Z5663,Z1973,Z1973⟩,⟨Z2846,(R (R Z7112 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨Z551,Z4240,Z551,Z551⟩,⟨Z1413,(R (R Z5250 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u44 Z2198 44),(R (R Z5792 u39 39) u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7347,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩⟩,⟨⟨⟨Z35,Z3425,(R (R Z7654 u24 24) u88 88),Z35⟩,⟨Z962,Z4514,Z962,Z962⟩,⟨(R (R Z1629 u16 16) u64 64),Z5433,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z6510,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3644,Z7803,(R u76 Z187 76)⟩,⟨Z1131,Z4708,Z1131,Z1131⟩,⟨(R u44 Z1835 44),Z5571,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2719 113),(R Z6873 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z386,Z3990,Z386,Z386⟩,⟨Z1343,Z4872,Z1343,Z1343⟩,⟨(R Z2052 u39 39),Z5689,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2883,Z7150,Z2883,Z2883⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4310,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u76 Z1447 76),(R (R Z5277 u39 39) u103 103),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u44 Z2244 44),(R (R Z5824 u39 39) u103 103),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u126 (R Z3206 u125 125) 126),Z7498,(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R (R Z7678 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z999,(R (R Z4558 u39 39) u103 103),Z999,Z999⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5473 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),Z6729,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3733,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1170 u24 24),Z4784,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1867,Z5601,Z1867,Z1867⟩,⟨Z2770,(R (R Z6972 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u14 Z466 14),Z4030,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1362,(R (R Z5200 u39 39) u103 103),Z1362,Z1362⟩,⟨(R Z2080 u103 103),(R (R Z5726 u39 39) u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2942 u125 125),(R (R Z7235 u24 24) u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z776,Z4349,Z776,Z776⟩,⟨(R u93 Z1485 93),Z5302,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),(R (R Z5982 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3260 u125 125),(R Z7521 u64 64),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3534,Z7707,(R u1 Z104 1)⟩,⟨Z1030,Z4606,Z1030,Z1030⟩,⟨Z1756,Z5502,Z1756,Z1756⟩,⟨(R u49 Z2576 49),Z6809,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3799,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1200,Z4816,Z1200,Z1200⟩,⟨Z1945,(R (R Z5628 u39 39) u103 103),Z1945,Z1945⟩,⟨Z2796,Z7010,Z2796,Z2796⟩⟩,⟨⟨Z529,Z4214,Z529,Z529⟩,⟨Z1393,(R (R Z5227 u39 39) u103 103),Z1393,Z1393⟩,⟨Z2156,Z5757,Z2156,Z2156⟩,⟨(R u60 Z3006 60),Z7309,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4406,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5358,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6186 u24 24) u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3319,Z7583,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R (R Z7640 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z930,(R (R Z4483 u39 39) u103 103),Z930,Z930⟩,⟨(R u93 Z1582 93),Z5398,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2424 109),(R (R Z6462 u24 24) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z166 u12 12),Z3615,(R Z7747 u64 64),(R Z166 u12 12)⟩,⟨Z1095,Z4653,Z1095,Z1095⟩,⟨Z1822,(R (R Z5551 u39 39) u103 103),Z1822,Z1822⟩,⟨Z2670,Z6845,Z2670,Z2670⟩⟩,⟨⟨(R Z351 u103 103),Z3881,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1322,Z4854,Z1322,Z1322⟩,⟨Z2030,Z5671,Z2030,Z2030⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7116 u24 24) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z558,Z4256,Z558,Z558⟩,⟨Z1418,Z5257,Z1418,Z1418⟩,⟨Z2230,Z5801,Z2230,Z2230⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7364,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3454,(R (R Z7658 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z979,(R (R Z4522 u39 39) u103 103),Z979,Z979⟩,⟨(R u80 Z1638 80),Z5438,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2510 113),Z6546,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,(R Z7814 u64 64),(R u65 Z221 65)⟩,⟨(R Z1142 u88 88),Z4769,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1845,Z5577,Z1845,Z1845⟩,⟨Z2734,(R Z6883 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u80 Z397 80),Z4002,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1349,(R (R Z4878 u39 39) u103 103),Z1349,Z1349⟩,⟨Z2068,Z5698,Z2068,Z2068⟩,⟨(R Z2890 u88 88),Z7182,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4320,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u76 Z1456 76),Z5284,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R (R Z5834 u39 39) u103 103),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3211,(R (R Z7503 u24 24) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,(R (R Z7682 u24 24) u88 88),(R u65 Z71 65)⟩,⟨Z1009,Z4566,Z1009,Z1009⟩,⟨Z1723,Z5480,Z1723,Z1723⟩,⟨(R u49 Z2531 49),Z6743,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3756,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1186,Z4790,Z1186,Z1186⟩,⟨Z1871,Z5608,Z1871,Z1871⟩,⟨(R u126 Z2774 126),(R (R Z6977 u24 24) u88 88),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R Z483 u12 12),Z4048,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1370,Z5204,Z1370,Z1370⟩,⟨(R u109 Z2110 109),Z5732,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2961 60),Z7245,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4366,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1490 93),Z5316,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),(R Z6026 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u126 Z3293 126),(R Z7556 u64 64),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3542,(R Z7711 u64 64),(R u65 Z118 65)⟩,⟨(R Z1037 u88 88),(R (R Z4623 u39 39) u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1761,Z5516,Z1761,Z1761⟩,⟨(R u49 Z2587 49),(R (R Z6819 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z302,Z3813,Z302,Z302⟩,⟨(R u29 Z1261 29),Z4827,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1951,Z5638,Z1951,Z1951⟩,⟨Z2815,Z7024,Z2815,Z2815⟩⟩,⟨⟨(R Z535 u12 12),Z4219,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1400,Z5234,Z1400,Z1400⟩,⟨Z2179,(R (R Z5763 u39 39) u103 103),Z2179,Z2179⟩,⟨Z3025,Z7321,Z3025,Z3025⟩⟩,⟨⟨Z896,Z4422,Z896,Z896⟩,⟨(R u93 Z1531 93),Z5368,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6246 u24 24) u88 88),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3325,(R Z7596 u64 64),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,(R (R Z7644 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z934,Z4490,Z934,Z934⟩,⟨(R u93 Z1592 93),Z5408,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2471 80),(R (R Z6482 u24 24) u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩⟩,⟨⟨(R u76 Z176 76),Z3619,(R Z7762 u64 64),(R u76 Z176 76)⟩,⟨Z1114,Z4674,Z1114,Z1114⟩,⟨(R u44 Z1826 44),(R (R Z5559 u39 39) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2677 u115 115),(R Z6855 u64 64),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z357,Z3886,Z357,Z357⟩,⟨Z1329,Z4861,Z1329,Z1329⟩,⟨Z2044,Z5675,Z2044,Z2044⟩,⟨Z2868,Z7120,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z594 76),Z4266,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u60 Z1426 60),Z5263,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2235,Z5807,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7375,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,(R (R Z7663 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R Z986 u115 115),Z4530,(R Z986 u115 115),(R Z986 u115 115)⟩,⟨(R u80 Z1648 80),Z5453,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2518 113),Z6578,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3690,(R Z7839 u64 64),(R u65 Z233 65)⟩,⟨Z1146,Z4774,Z1146,Z1146⟩,⟨Z1851,Z5589,Z1851,Z1851⟩,⟨Z2757,(R (R Z6905 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z440 65),Z4012,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,Z4888,Z1353,Z1353⟩,⟨Z2072,Z5710,Z2072,Z2072⟩,⟨(R u49 Z2908 49),Z7218,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4332,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5288 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z5843,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3237,(R (R Z7508 u24 24) u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3505,Z7688,(R u1 Z90 1)⟩,⟨(R Z1015 u24 24),(R (R Z4589 u39 39) u103 103),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1737,(R (R Z5484 u39 39) u103 103),Z1737,Z1737⟩,⟨(R u113 Z2551 113),Z6766,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z283,Z3762,Z283,Z283⟩,⟨Z1192,Z4795,Z1192,Z1192⟩,⟨(R u109 Z1917 109),Z5616,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u126 Z2778 126),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u76 Z499 76),Z4196,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1381,(R (R Z5214 u39 39) u103 103),Z1381,Z1381⟩,⟨(R u109 Z2122 109),Z5738,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2982,(R Z7264 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4374,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1496 93),Z5333,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),Z6058,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3300,(R (R Z7570 u24 24) u88 88),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3566,Z7721,(R u65 Z128 65)⟩,⟨Z1042,(R (R Z4629 u39 39) u103 103),Z1042,Z1042⟩,⟨(R Z1787 u39 39),Z5527,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2591 49),(R (R Z6824 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z314,Z3827,Z314,Z314⟩,⟨(R u93 Z1286 93),Z4831,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1962,Z5646,Z1962,Z1962⟩,⟨(R (R Z2834 u103 103) u115 115),(R (R Z7056 u24 24) u88 88),(R (R Z2834 u103 103) u115 115),(R (R Z2834 u103 103) u115 115)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4224 u39 39) u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1404,(R (R Z5239 u39 39) u103 103),Z1404,Z1404⟩,⟨(R Z2183 u108 108),Z5773,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3044,(R (R Z7333 u24 24) u88 88),Z3044,Z3044⟩⟩,⟨⟨Z906,Z4427,Z906,Z906⟩,⟨(R u29 Z1554 29),Z5377,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,(R (R Z6354 u24 24) u88 88),Z2382,Z2382⟩,⟨Z3331,Z7606,Z3331,Z3331⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42416 ok42416)
