import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s31516 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 57349) (lf 57349)) (node (lf 8707709976289488486540) (lf 1144046257687216240) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071978771065127054) (lf 9371900848231422787630) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129856946257) (lf 96766418583560) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13624270987) (lf 10939924496) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 117657408552976) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810635) (lf 116561118134336) (lf 1810635) (lf 1810635)) (node (lf 1135041811574325428) (lf 127552744914956) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5704687637) (lf 963864889196724268) (lf 5704687637) (lf 5704687637)) (node (lf 532541) (lf 8265042151815214858270) (lf 532541) (lf 532541)) (node (lf 1925315) (lf 90170355646472) (lf 1925315) (lf 1925315)) (node (lf 9445881521099197104318) (lf 1098975077108449316) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 30239724199943) (lf 12886237248) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681115941660810297348) (lf 6715425585324827770924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080992019110232232) (lf 140754334040102) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3522847) (lf 114362363281476) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3309923) (lf 1335443) (lf 1335443)) (node (lf 96218744414351) (lf 6346436645261274316816) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353737) (lf 9298023803242437673012) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 891803990382395400) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 94567463469188) (lf 1143993478645571600) (lf 94567463469188) (lf 94567463469188)) (node (lf 11437260579116744491030) (lf 7084306415907579953182) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 794717) (lf 9298167925027583557696) (lf 794717) (lf 794717)) (node (lf 140204310192311) (lf 11812323342) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 156134677839884) (lf 963865983540813870) (lf 156134677839884) (lf 156134677839884)) (node (lf 4362592311) (lf 8855401012569777553438) (lf 4362592311) (lf 4362592311)) (node (lf 16443580645) (lf 134148673929224) (lf 16443580645) (lf 16443580645)) (node (lf 1157563658807279808) (lf 1153051257985663012) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 22542605918217) (lf 1135012670153392192) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503794375) (lf 7822284272944942678060) (lf 15503794375) (lf 15503794375)) (node (lf 68727060930661) (lf 13154345028) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359023) (lf 130855843250256) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607919) (lf 6715398548333900709904) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308438262509879364) (lf 9372080995515052818484) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7718199347) (lf 1062963868517138440) (lf 7718199347) (lf 7718199347))) (node (node (lf 10671480971) (lf 954852741804097566) (lf 10671480971) (lf 10671480971)) (node (lf 12953510057) (lf 6715398556030482104350) (lf 12953510057) (lf 12953510057)) (node (lf 1843423) (lf 9371954905720602493000) (lf 1843423) (lf 1843423)) (node (lf 1007731) (lf 1153056754067488782) (lf 1007731) (lf 1007731))) (node (node (lf 123158188507280) (lf 954862087988478004) (lf 123158188507280) (lf 123158188507280)) (node (lf 17114325175) (lf 8264925063722461151272) (lf 17114325175) (lf 17114325175)) (node (lf 7449927719) (lf 1130531059349127182) (lf 7449927719) (lf 7449927719)) (node (lf 3178761) (lf 9003056034351061729318) (lf 3178761) (lf 3178761))) (node (node (lf 7181017131) (lf 14362632278) (lf 7181017131) (lf 7181017131)) (node (lf 57729259970569) (lf 8855446056262632734764) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135039063399415980) (lf 1130537660177088582) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3350935) (lf 17181884534) (lf 3350935) (lf 3350935)))) (node (node (node (lf 108862792384647) (lf 3506557) (lf 108862792384647) (lf 108862792384647)) (node (lf 8855301943827363070096) (lf 100065222246416) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 135804116164807) (lf 8265096208204882935862) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852564533) (lf 96766418649100) (lf 7852564533) (lf 7852564533))) (node (node (lf 97316511015053) (lf 11275624488) (lf 97316511015053) (lf 97316511015053)) (node (lf 1548467) (lf 7084369466302363254814) (lf 1548467) (lf 1548467)) (node (lf 15101305041) (lf 139654083887216) (lf 15101305041) (lf 15101305041)) (node (lf 9445872513899808129212) (lf 114361021104150) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99517413531813) (lf 12214362166) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581245) (lf 8265042157312772997160) (lf 1581245) (lf 1581245)) (node (lf 7584161893) (lf 1130537657895387172) (lf 7584161893) (lf 7584161893)) (node (lf 3178773) (lf 15973351534) (lf 3178773) (lf 3178773))) (node (node (lf 11068532865973856059428) (lf 1008922875703066708) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15772246155) (lf 7896071250339426730030) (lf 15772246155) (lf 15772246155)) (node (lf 140203907735783) (lf 16846258284) (lf 140203907735783) (lf 140203907735783)) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 25841409253391) (lf 1144052856904466556) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750363153) (lf 9298167915131978907694) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657386792662171728) (lf 96766552817672) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3020005387) (lf 954852740864573456) (lf 3020005387) (lf 3020005387)) (node (lf 11363716799950764785684) (lf 139647641436176) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1827019) (lf 138551351017536) (lf 1827019) (lf 1827019)) (node (lf 7986896951) (lf 17181016076) (lf 7986896951) (lf 7986896951))) (node (node (lf 47832446984211) (lf 1135001672419213347) (lf 47832446984211) (lf 47832446984211)) (node (lf 8389107765) (lf 116558836432926) (lf 8389107765) (lf 8389107765)) (node (lf 8929278100447367282850) (lf 16845766664) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304359002305) (lf 1153029267752779812) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 88859811120682653817520134) (lf 954868679756505152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377182341) (lf 7822230229749414133804) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315742763) (lf 1441947) (lf 7315742763) (lf 7315742763)) (node (lf 3260709) (lf 129755526299716) (lf 3260709) (lf 3260709)))) (node (node (node (lf 872488965) (lf 3309929) (lf 872488965) (lf 872488965)) (node (lf 8781505959783715651750) (lf 92368640737296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 8265042163909842763828) (lf 5839167571) (lf 5839167571)) (node (lf 141303419314385) (lf 140748628738056) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 17043571204103) (lf 878297595452440606) (lf 17043571204103) (lf 17043571204103)) (node (lf 11437512784544503480342) (lf 8264898036627138740254) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101305045) (lf 9372081002112122585152) (lf 15101305045) (lf 15101305045)) (node (lf 1144050111280234678) (lf 1153029266276384782) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1288063580368977934) (lf 1080971124630487086) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4228309039) (lf 9298167906335885885470) (lf 4228309039) (lf 4228309039)) (node (lf 15906676933) (lf 698136016963354636) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 1044931881714122790) (lf 3219847) (lf 3219847))) (node (node (lf 1333088032240467976) (lf 1144021520621748288) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 15503909063) (lf 9371810775139363586092) (lf 15503909063) (lf 15503909063)) (node (lf 13429734148749317144620) (lf 1130534361507938372) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3309875) (lf 8707908152260916215888) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1543577607) (lf 3375481) (lf 1543577607) (lf 1543577607)) (node (lf 132503030833321) (lf 8264925050528321617936) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098999269653364932) (lf 8265006136212335362102) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662515) (lf 15838576648) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745353871) (lf 1008895937332641822) (lf 11745353871) (lf 11745353871)) (node (lf 1581237) (lf 7895990176750040891422) (lf 1581237) (lf 1581237)) (node (lf 14967038111) (lf 123159530176596) (lf 14967038111) (lf 14967038111)) (node (lf 2056427) (lf 135251742343188) (lf 2056427) (lf 2056427))) (node (node (lf 352291) (lf 1008905283517022260) (lf 352291) (lf 352291)) (node (lf 9371810785588483047582) (lf 9297969753449839362088) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16577798375) (lf 138002668584980) (lf 16577798375) (lf 16577798375)) (node (lf 3293449) (lf 13154779204) (lf 3293449) (lf 3293449))) (node (node (lf 11745468587) (lf 15033172035) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 7896017207143898185774) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826572574827) (lf 16846028880) (lf 69826572574827) (lf 69826572574827)) (node (lf 3473729) (lf 1153052362060709992) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205138888510980100) (lf 3408255) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691405331) (lf 9297978747454954586128) (lf 3691405331) (lf 3691405331)) (node (lf 135254830145746) (lf 9298122883533751631926) (lf 135254830145746) (lf 135254830145746)) (node (lf 139104664576213) (lf 792724803277864972) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11879456909) (lf 1134999476013858856) (lf 11879456909) (lf 11879456909)) (node (lf 1564851) (lf 8855256897381701435422) (lf 1564851) (lf 1564851)) (node (lf 843877) (lf 9371954912317672259668) (lf 843877) (lf 843877)) (node (lf 14093884496544902529086) (lf 936857579513495574) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99517413499013) (lf 1080963973643681827) (lf 99517413499013) (lf 99517413499013)) (node (lf 2105537) (lf 123156577386536) (lf 2105537) (lf 2105537)) (node (lf 62129453998121) (lf 1130511269750145062) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277079) (lf 1062977067220303976) (lf 3277079) (lf 3277079))) (node (node (lf 130304007577771) (lf 1144030862041055299) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027382927) (lf 109962840309806) (lf 14027382927) (lf 14027382927)) (node (lf 140203907735727) (lf 16375832692) (lf 140203907735727) (lf 140203907735727)) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 11142112669538808283150) (lf 7084261372214724771856) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1513271052884049936) (lf 8855256909476329340980) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 141303419363565) (lf 11811340296) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3020005381) (lf 963877532305375248) (lf 3020005381) (lf 3020005381)) (node (lf 16443220149) (lf 8855446040869469945872) (lf 16443220149) (lf 16443220149)) (node (lf 2056403) (lf 8855392024062220468288) (lf 2056403) (lf 2056403)) (node (lf 7986798647) (lf 96766552883214) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256632915856606773254) (lf 1144021519279570988) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559221) (lf 138549069316126) (lf 12953559221) (lf 12953559221)) (node (lf 7047258149) (lf 138002668584968) (lf 7047258149) (lf 7047258149)) (node (lf 141304224686273) (lf 127554355527716) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 100617059360903) (lf 963877535526600768) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670170696942895236) (lf 9297969755648862617644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726059) (lf 138004682637422) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 114362497499206) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3244397) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959233624260750) (lf 6641602564839673528336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309199059) (lf 123157382692916) (lf 16309199059) (lf 16309199059)) (node (lf 9445818464107210014928) (lf 135251742343176) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 25840603750407) (lf 819744752982736926) (lf 25840603750407) (lf 25840603750407)) (node (lf 16577454263) (lf 6715389548831227346974) (lf 16577454263) (lf 16577454263)) (node (lf 1826911) (lf 131954818023496) (lf 1826911) (lf 1826911)) (node (lf 206716105818216) (lf 1153035863346249742) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 999903581552459918) (lf 1144009973803499566) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341871) (lf 9372080983420424912926) (lf 8523341871) (lf 8523341871)) (node (lf 15369543845) (lf 936833944040112140) (lf 15369543845) (lf 15369543845)) (node (lf 3326211) (lf 140749300875302) (lf 3326211) (lf 3326211))) (node (node (lf 11879653543) (lf 963880284506996808) (lf 11879653543) (lf 11879653543)) (node (lf 44535120453701) (lf 9371846803936382615596) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127639725) (lf 140750642700356) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359031) (lf 129757942218856) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617368583) (lf 3539321) (lf 2617368583) (lf 2617368583)) (node (lf 106114751733905) (lf 7379508356586416799760) (lf 106114751733905) (lf 106114751733905)) (node (lf 1098999269653364932) (lf 109963377180726) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056519836713138) (lf 1062977062656868360) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361898509) (lf 1144003926154002462) (lf 44531361898509) (lf 44531361898509)) (node (lf 516157) (lf 9371729702649489375262) (lf 516157) (lf 516157)) (node (lf 1843297) (lf 123159664394326) (lf 1843297) (lf 1843297)) (node (lf 14020088513050138345532) (lf 15570108436) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1400995) (lf 1135006070465912884) (lf 1400995) (lf 1400995)) (node (lf 175926223028284) (lf 105564391079976) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040911047) (lf 1130494776941264932) (lf 16040911047) (lf 16040911047)) (node (lf 3162383) (lf 13960085584) (lf 3162383) (lf 3162383))) (node (node (lf 15772016811) (lf 16107724912) (lf 15772016811) (lf 15772016811)) (node (lf 114362699792580) (lf 100067235512366) (lf 114362699792580) (lf 114362699792580)) (node (lf 69826572574767) (lf 1130534362313244752) (lf 69826572574767) (lf 69826572574767)) (node (lf 3178821) (lf 1153055660864077932) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205152083120300036) (lf 3539327) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12148170899) (lf 7822284257551779889168) (lf 12148170899) (lf 12148170899)) (node (lf 778333) (lf 9372080996614564446262) (lf 778333) (lf 778333)) (node (lf 139104664461493) (lf 1098975075497836556) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1543675923) (lf 878301994438541356) (lf 1543675923) (lf 1543675923)) (node (lf 1466539) (lf 105563719991326) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 9298240000213807661152) (lf 1990885) (lf 1990885)) (node (lf 141304358953199) (lf 2097174) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8412526040113757855906) (lf 1135007169977540662) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 8265105207707556298792) (lf 614467) (lf 614467)) (node (lf 132506789388489) (lf 16845684774) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473693) (lf 1071986465498316908) (lf 3473693) (lf 3473693))) (node (node (lf 97318390243469) (lf 1080981571400237142) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040681615) (lf 116559910174766) (lf 16040681615) (lf 16040681615)) (node (lf 16040943791) (lf 2097275) (lf 16040943791) (lf 16040943791)) (lf 3244369)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594819598) (lf 8264852992934283558928) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14027399313) (lf 7822284277342989189172) (lf 14027399313) (lf 14027399313)) (node (lf 141303419363537) (lf 1062939679260966920) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 774698310208405636) (lf 1134996725959720976) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 30239992635415) (lf 9372026932528314974224) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956932425629850) (lf 8855401031261475225664) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310421687) (lf 1153011674090078222) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10256777044239291965446) (lf 11678277678) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16980091061) (lf 8855392005370522796062) (lf 16980091061) (lf 16980091061)) (node (lf 7852564549) (lf 138004279394312) (lf 7852564549) (lf 7852564549)) (node (lf 1157564759124345024) (lf 17181212708) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 8486285992611741450374) (lf 1008913531800387648) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736542807803314182) (lf 7896026213243641315372) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941613) (lf 1130512371275055172) (lf 1941613) (lf 1941613)) (node (lf 3309867) (lf 135253218738246) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (node (lf 132503030849709) (lf 7822194185559232315408) (lf 132503030849709) (lf 132503030849709)) (node (lf 16309182611) (lf 8265105214304626065460) (lf 16309182611) (lf 16309182611)) (node (lf 9445818464106941382832) (lf 140750642249736) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 96216999387271) (lf 10603487262) (lf 96216999387271) (lf 96216999387271)) (node (lf 1107989974220161190) (lf 7895981169550786134046) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8523604055) (lf 9298113886230101524552) (lf 8523604055) (lf 8523604055)) (node (lf 25233883240) (lf 8707908115977032499214) (lf 25233883240) (lf 25233883240))) (node (node (lf 15100797073) (lf 864790095440904244) (lf 15100797073) (lf 15100797073)) (node (lf 12953575583) (lf 8264916056523206393896) (lf 12953575583) (lf 12953575583)) (node (lf 7047274567) (lf 1130494775464869902) (lf 7047274567) (lf 7047274567)) (node (lf 3482023) (lf 127554489745446) (lf 3482023) (lf 3482023))) (node (node (lf 15637815465) (lf 14227767331) (lf 15637815465) (lf 15637815465)) (node (lf 44535120453641) (lf 131952938975276) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127590573) (lf 13288562758) (lf 139104127590573) (lf 139104127590573)) (node (lf 3506487) (lf 134156257230956) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (node (lf 8855301943827497320616) (lf 8855247882485865283600) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 65426780905495) (lf 117659958689846) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852679221) (lf 140753863868424) (lf 7852679221) (lf 7852679221))) (node (node (lf 1225023080250851340) (lf 878297596123529256) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1007679) (lf 8264952079822667284510) (lf 1007679) (lf 1007679)) (node (lf 193520556818512) (lf 131956428636256) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304224653501) (lf 96768029392918) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 55528894308389) (lf 864791194952532022) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581247) (lf 8855301938875533361192) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 1044925283906158628) (lf 15503777959) (lf 15503777959)) (node (lf 3408145) (lf 1107999869354557520) (lf 3408145) (lf 3408145))) (node (node (lf 59926403964965) (lf 17046986878) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 9371765740242601426990) (lf 1663051) (lf 1663051)) (node (lf 13503521126143666995246) (lf 15570264168) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3342661))) (node (node (node (lf 5033287691) (lf 810737552788455440) (lf 5033287691) (lf 5033287691)) (node (lf 16308920467) (lf 109960827043856) (lf 16308920467) (lf 16308920467)) (node (lf 1007711) (lf 8265042170506912530496) (lf 1007711) (lf 1007711)) (node (lf 1135041812513980596) (lf 114358605185036) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3556941843) (lf 11544059948) (lf 3556941843) (lf 3556941843)) (node (lf 9224227824150015983770) (lf 8855301933377975222302) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 85221680726024) (lf 1990887) (lf 1990887)) (node (lf 140204310388927) (lf 9002758795676143108132) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1368103) (lf 900825483422728227) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 7084333445201925619756) (lf 1663171) (lf 1663171)) (node (lf 1080992019110461640) (lf 1130534359494672422) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408159) (lf 140753864360052) (lf 3408159) (lf 3408159))) (node (node (lf 130303739076749) (lf 1144031966183538774) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978771065159878) (lf 138550143057966) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17114718383) (lf 1130534363923857512) (lf 17114718383) (lf 17114718383)) (lf 3539285))))) (node (node (node (node (node (lf 155655) (lf 3539287) (lf 155655) (lf 155655)) (node (lf 8707709974640019669132) (lf 1144046255204073539) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978770662473870) (lf 8855401021365870575662) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856913489) (lf 9395339272) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7453250302387237781643) (lf 9664225296) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 123154966773776) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056413) (lf 117660629778496) (lf 2056413) (lf 2056413)) (node (lf 2023543) (lf 129751768203276) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645083369476) (lf 963877534184423468) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389140541) (lf 8855337962174994251806) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 137999715434504) (lf 1925283) (lf 1925283)) (node (lf 9408965512754617893054) (lf 1107982276363206692) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 56628540203047) (lf 12885450816) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377215173) (lf 7084360466799689891884) (lf 125908377215173) (lf 125908377215173)) (node (lf 1080992018976014504) (lf 138001864065092) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3178789) (lf 8707800059272789360708) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3342691) (lf 1597587) (lf 1597587)) (node (lf 131403384971407) (lf 6715371526736136437776) (lf 131403384971407) (lf 131403384971407)) (node (lf 132505178546321) (lf 9371810779537410097204) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347153) (lf 11140382728) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 94567664820356) (lf 756694358199435294) (lf 94567664820356) (lf 94567664820356)) (node (lf 11437512784544503578662) (lf 7379454321087469649950) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8389369941) (lf 9371954901322555981888) (lf 8389369941) (lf 8389369941)) (node (lf 135805189939383) (lf 1044931880103510030) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 156136825651220) (lf 963877534318641198) (lf 156136825651220) (lf 156136825651220)) (node (lf 4362592303) (lf 9298122870339612098590) (lf 4362592303) (lf 4362592303)) (node (lf 15638241477) (lf 138005084798984) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 1153052357497307172) (lf 3162371) (lf 3162371))) (node (node (lf 57727112241189) (lf 1135012667535679552) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512007) (lf 7896071249239915102252) (lf 13490512007) (lf 13490512007)) (node (lf 62129722662957) (lf 16845930564) (lf 62129722662957) (lf 62129722662957)) (node (lf 3408175) (lf 134154378182736) (lf 3408175) (lf 3408175)))) (node (node (node (lf 107763146522757) (lf 3482023) (lf 107763146522757) (lf 107763146522757)) (node (lf 132503030849681) (lf 7084333429808762830864) (lf 132503030849681) (lf 132503030849681)) (node (lf 12544308438262509879316) (lf 7379562420672666271798) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 111830139851395719213236274) (lf 1107999865461932040) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11745222795) (lf 963859941058854942) (lf 11745222795) (lf 11745222795)) (node (lf 1581239) (lf 7084333437505344225310) (lf 1581239) (lf 1581239)) (node (lf 17114603743) (lf 9298239987019668127816) (lf 17114603743) (lf 17114603743)) (node (lf 2072827) (lf 11811340308) (lf 2072827) (lf 2072827))) (node (node (lf 1335331) (lf 963869287243235380) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 7084360464600666636328) (lf 12819226783) (lf 12819226783)) (node (lf 7986798631) (lf 140747891392526) (lf 7986798631) (lf 7986798631)) (node (lf 3211529) (lf 1153049059096592422) (lf 3211529) (lf 3211529))) (node (node (lf 3154468875) (lf 14362001475) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874249) (lf 9298167914032467279916) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598572) (lf 1130538759688732742) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3375425) (lf 8781713156148537688168) (lf 3375425) (lf 3375425)))) (node (node (node (lf 22541129293831) (lf 3539325) (lf 22541129293831) (lf 22541129293831)) (node (lf 1466419) (lf 7822239221555506102288) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 8855392018564662329398) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852433461) (lf 96766418665484) (lf 7852433461) (lf 7852433461))) (node (node (lf 11879456911) (lf 13087604776) (lf 11879456911) (lf 11879456911)) (node (lf 1548459) (lf 7379517371482252951582) (lf 1548459) (lf 1548459)) (node (lf 17248821469) (lf 139654889193596) (lf 17248821469) (lf 17248821469)) (node (lf 9335178535360133824700) (lf 1441814) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 95119098552453) (lf 954863187500105782) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559217) (lf 9298059825442386935848) (lf 12953559217) (lf 12953559217)) (node (lf 7047258153) (lf 1130538757407031332) (lf 7047258153) (lf 7047258153)) (node (lf 3277077) (lf 16376004724) (lf 3277077) (lf 3277077))) (node (node (lf 11068532865973856059404) (lf 1008922877850550356) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14027415751) (lf 8265006131814288850990) (lf 14027415751) (lf 14027415751)) (node (lf 16175194343) (lf 15973179502) (lf 16175194343) (lf 16175194343)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 1138821) (lf 1138821)) (node (lf 61026049810471) (lf 6198817656675055681552) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843385361) (lf 9371954891426951331886) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792662138960) (lf 1107963581577674760) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1140957189) (lf 954842291477438480) (lf 1140957189) (lf 1140957189)) (node (lf 12148170917) (lf 8265096187314162008080) (lf 12148170917) (lf 12148170917)) (node (lf 2056415) (lf 139650862661696) (lf 2056415) (lf 2056415)) (node (lf 8523800679) (lf 1153051256375050252) (lf 8523800679) (lf 8523800679))) (node (node (lf 30238650327047) (lf 1135001675037114412) (lf 30238650327047) (lf 30238650327047)) (node (lf 499757) (lf 117658348077086) (lf 499757) (lf 499757)) (node (lf 7315726437) (lf 138001863180296) (lf 7315726437) (lf 7315726437)) (node (lf 141304358904033) (lf 108862657576996) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 88859811120685952352403462) (lf 963875879145439267) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276696404162) (lf 7896017206044386557996) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449960523) (lf 2056368) (lf 7449960523) (lf 7449960523)) (node (lf 3309861) (lf 17181474884) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (node (lf 8781442908838841073806) (lf 8264898028930557345808) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7718215763) (lf 8855337974269622157364) (lf 7718215763) (lf 7718215763)) (node (lf 141303419314353) (lf 114361021104136) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 25839664226311) (lf 810734797835231262) (lf 25839664226311) (lf 25839664226311)) (node (lf 12282388647) (lf 8855193846986918133790) (lf 12282388647) (lf 12282388647)) (node (lf 16980386013) (lf 116561655005256) (lf 16980386013) (lf 16980386013)) (node (lf 1112522164304265398) (lf 114358739402766) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1288081174635470870) (lf 1135002774548742190) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4228309023) (lf 9371954882630858309662) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 1130481581190922252) (lf 15906676901) (lf 15906676901)) (node (lf 3227907) (lf 1071953479478394918) (lf 3227907) (lf 3227907))) (node (node (lf 1333122667058085924) (lf 13422362659) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 14430036103) (lf 109962706092076) (lf 14430036103) (lf 14430036103)) (node (lf 13429788191944845590572) (lf 1130537660042870852) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3375413) (lf 1153049061915164752) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 106114751766673) (lf 9297942718657935556624) (lf 106114751766673) (lf 106114751766673)) (node (lf 120960574963908) (lf 8855301946572114755638) (lf 120960574963908) (lf 120960574963908)) (node (lf 16577880275) (lf 16375513096) (lf 16577880275) (lf 16577880275))) (node (node (lf 6420178585566483398790) (lf 1080953531370700830) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482921) (lf 8264925058224903012382) (lf 1482921) (lf 1482921)) (node (lf 2089183) (lf 131955623329876) (lf 2089183) (lf 2089183)) (node (lf 2072701) (lf 17181310996) (lf 2072701) (lf 2072701))) (node (node (lf 417827) (lf 1008913530995081268) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 7084369471799921393704) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 1269780) (lf 15638257863) (lf 15638257863)) (node (lf 3326217) (lf 140750643134532) (lf 3326217) (lf 3326217))) (node (node (lf 11611234443) (lf 15033983072) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 8264952088618760306734) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129856929839) (lf 1044949473161969744) (lf 62129856929839) (lf 62129856929839)) (node (lf 3506497) (lf 1153055660595642472) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760605864921497911300) (lf 3441023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7717969971) (lf 9371765723749927010320) (lf 7717969971) (lf 7717969971)) (node (lf 135254360342726) (lf 9298167919530025418806) (lf 135254360342726) (lf 135254360342726)) (node (lf 139104664576181) (lf 936845488912203788) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14026940557) (lf 810742494416699427) (lf 14026940557) (lf 14026940557)) (node (lf 1564843) (lf 9297978755151535980574) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 9298239993616737894484) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902398014) (lf 140750776483862) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125906229502117) (lf 1080963977066709046) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248559281) (lf 139649252048936) (lf 17248559281) (lf 17248559281)) (node (lf 7047028777) (lf 1130512369261789222) (lf 7047028777) (lf 7047028777)) (node (lf 3375389) (lf 1071984266475061352) (lf 3375389) (lf 3375389))) (node (node (lf 95119232770189) (lf 1008923975214694486) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730767) (lf 8265042160611307880494) (lf 16040730767) (lf 16040730767)) (node (lf 16175194287) (lf 16846323828) (lf 16175194287) (lf 16175194287)) (lf 3293515)))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594852390) (lf 7379409277394614468624) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12396716473473078722576) (lf 9297978767246163886132) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507192107185) (lf 108856348950536) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9887652990688889487364) (lf 1008895936393117712) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16443154597) (lf 9298167898639304491024) (lf 16443154597) (lf 16443154597)) (node (lf 1728667) (lf 9298113881832055013440) (lf 1728667) (lf 1728667)) (node (lf 7986667575) (lf 891790796242731022) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777031044682629126) (lf 819750800632234030) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559213) (lf 139648580960286) (lf 12953559213) (lf 12953559213)) (node (lf 7852630117) (lf 1269768) (lf 7852630117) (lf 7852630117)) (node (lf 141304224555201) (lf 129753378816036) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 127005875364007) (lf 1008911876090232867) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276495052932) (lf 9371756731943835041836) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943819) (lf 138005085290612) (lf 16040943819) (lf 16040943819)) (node (lf 3309863) (lf 8707800060372300988486) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3309933) (lf 2483134469) (lf 2483134469)) (node (lf 97318524526761) (lf 6715389541134645952528) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916691) (lf 131953475846196) (lf 14295916691) (lf 14295916691)) (node (lf 9445818464107210014896) (lf 17181310984) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9961448974183116652550) (lf 864780749256523806) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16577388711) (lf 7084324430306089467934) (lf 16577388711) (lf 16577388711)) (node (lf 6510338135) (lf 138551887888456) (lf 6510338135) (lf 6510338135)) (node (lf 206716105818216) (lf 129751902421006) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1302673) (lf 1144021519413788718) (lf 1302673) (lf 1302673)) (node (lf 8523341855) (lf 6641602578033813061672) (lf 8523341855) (lf 8523341855)) (node (lf 9003074085041038983332) (lf 1130517865075179532) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3350935) (lf 8560172046994641551398) (lf 3350935) (lf 3350935))) (node (node (lf 15637749927) (lf 1080973869248479299) (lf 15637749927) (lf 15637749927)) (node (lf 57729259987013) (lf 116559775957036) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104396091621) (lf 140754334285892) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408183) (lf 134155988795496) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 132503030800529) (lf 98965710602256) (lf 132503030800529) (lf 132503030800529)) (node (lf 134155184283844) (lf 8265042165009354391606) (lf 134155184283844) (lf 134155184283844)) (node (lf 2007157) (lf 1099005860212703240) (lf 2007157) (lf 2007157))) (node (node (lf 44531361898505) (lf 1144021518340046878) (lf 44531361898505) (lf 44531361898505)) (node (lf 1007677) (lf 7084360459103108497438) (lf 1007677) (lf 1007677)) (node (lf 1585320401457348688) (lf 131955757547606) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224719085) (lf 15838576660) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1466531) (lf 1144013272338382900) (lf 1466531) (lf 1466531)) (node (lf 175926223028284) (lf 7822284270745919422504) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040911015) (lf 138000521789476) (lf 16040911015) (lf 16040911015)) (node (lf 3211535) (lf 1044949474571255888) (lf 3211535) (lf 3211535))) (node (node (lf 15771984011) (lf 16912769148) (lf 15771984011) (lf 15771984011)) (node (lf 127556839325892) (lf 7896026214343152943150) (lf 127556839325892) (lf 127556839325892)) (node (lf 69826438324271) (lf 1130537660848177232) (lf 69826438324271) (lf 69826438324271)) (node (lf 3195205) (lf 1153056760509939822) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006739467) (lf 1335363) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 8265006115321614434320) (lf 16308936883) (lf 16308936883)) (node (lf 761939) (lf 109964048269376) (lf 761939) (lf 761939)) (node (lf 139104664330421) (lf 1107982274752593932) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3422740499) (lf 864785690750451747) (lf 3422740499) (lf 3422740499)) (node (lf 2056371) (lf 7822284265248361283614) (lf 2056371) (lf 2056371)) (node (lf 1876163) (lf 9372081019704308629600) (lf 1876163) (lf 1876163)) (node (lf 141304358953183) (lf 792724804888477732) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8412490009117514285188) (lf 1144014371850010678) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 8855446054063609479208) (lf 680003) (lf 680003)) (node (lf 132506789388457) (lf 1044926383417786406) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490077) (lf 140753327489132) (lf 3490077) (lf 3490077))) (node (node (lf 130304007577765) (lf 1135024764781297750) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966907023) (lf 117659421818926) (lf 14966907023) (lf 14966907023)) (node (lf 17114718439) (lf 2097403) (lf 17114718439) (lf 17114718439)) (lf 3342673)))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (node (lf 97318524477583) (lf 8855148803294062952464) (lf 97318524477583) (lf 97318524477583)) (node (lf 16175079633) (lf 7896071253637961613364) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363505) (lf 1098968476816801800) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 79174300680324) (lf 1134986279256612880) (lf 79174300680324) (lf 79174300680324)) (node (lf 65424633258023) (lf 9372080975723843518480) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 9298122889031309770816) (lf 1810525) (lf 1810525)) (node (lf 135805995245751) (lf 792724803412082702) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1302683) (lf 11677491246) (lf 1302683) (lf 1302683)) (node (lf 16980091053) (lf 9298113863140357341214) (lf 16980091053) (lf 16980091053)) (node (lf 7852564517) (lf 129750627352584) (lf 7852564517) (lf 7852564517)) (node (lf 1157564759124213952) (lf 8707908128071660404772) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 8486322021408760414342) (lf 1080969471201902627) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821732469624815622) (lf 8264961094718503436332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930667) (lf 936856485035114564) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375405) (lf 17181491270) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (node (lf 97318524493969) (lf 8264916043329066860560) (lf 97318524493969) (lf 97318524493969)) (node (lf 8929188018558074372242) (lf 8855446060660679245876) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445818463007429755056) (lf 13288128520) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 9731956871) (lf 10940039198) (lf 9731956871) (lf 9731956871)) (node (lf 12953510069) (lf 8855211861385427648542) (lf 12953510069) (lf 12953510069)) (node (lf 6376054815) (lf 9298122893429356281928) (lf 6376054815) (lf 6376054815)) (node (lf 2056315) (lf 1153049057485979662) (lf 2056315) (lf 2056315))) (node (node (lf 1581201) (lf 864790088998453300) (lf 1581201) (lf 1581201)) (node (lf 17114341567) (lf 9371720700947792756776) (lf 17114341567) (lf 17114341567)) (node (lf 7047274535) (lf 138000521609230) (lf 7047274535) (lf 7047274535)) (node (lf 3514795) (lf 129753513033766) (lf 3514795) (lf 3514795))) (node (node (lf 1044931881915957412) (lf 14227767363) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729259986953) (lf 138550008840236) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135039063399416036) (lf 16845946950) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359035) (lf 17181802604) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 8855234388183685070992) (lf 9297969740255699828752) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12618104422856248672326) (lf 123157516910646) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329415221) (lf 792711609138135052) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1225023080250851336) (lf 819747502097350696) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 417835) (lf 8855247890182446678046) (lf 417835) (lf 417835)) (node (lf 193520556802128) (lf 138553498501216) (lf 193520556802128) (lf 193520556802128)) (node (lf 9445872513900345131228) (lf 891803990382395414) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88255274378863047984037892) (lf 864791188510081078) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248559295) (lf 9298023796645367906344) (lf 17248559295) (lf 17248559295)) (node (lf 9076870068535266164902) (lf 1130531060825522212) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 140751448440912) (lf 3457297) (lf 3457297))) (node (node (lf 59926403964941) (lf 17046683715) (lf 59926403964941) (lf 59926403964941)) (node (lf 1486246156182241290) (lf 7379562416274619760686) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 140203907735787) (lf 16846225512) (lf 140203907735787) (lf 140203907735787)) (lf 3162439))) (node (node (node (lf 9597722763) (lf 819744752043212816) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 9298059812248247402512) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12765696389844770111562) (lf 8855337980866691924032) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1135041812513849524) (lf 8560226075896518934540) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5704425491) (lf 11543273516) (lf 5704425491) (lf 5704425491)) (node (lf 1548349) (lf 9298023791147809767454) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 137998238859272) (lf 1892547) (lf 1892547)) (node (lf 9445881521099734106334) (lf 1153012775078117412) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 30239724216359) (lf 900825489529700416) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 95669054717996) (lf 1728707) (lf 1728707)) (node (lf 1080992019110461608) (lf 1130537658029604902) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3440927) (lf 140753998577782) (lf 3440927) (lf 3440927))) (node (node (lf 6936768500368374268044) (lf 1135030262339436640) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 999913480043151502) (lf 139649654702126) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9372026984762366017710) (lf 140754334580840) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3359063))))) (node (node (node (node (node (lf 548871) (lf 3359067) (lf 548871) (lf 548871)) (node (lf 8707709976289488437388) (lf 1144052854756982908) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 9371909855430677545006) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 1107962482066030600) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1155085) (lf 13087408144) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 131951059927056) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810587) (lf 123158187999296) (lf 1810587) (lf 1810587)) (node (lf 8523800691) (lf 134149814779916) (lf 8523800691) (lf 8523800691))) (node (node (lf 30238650327059) (lf 1008900885470511148) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094074925) (lf 9298059819944828796958) (lf 4094074925) (lf 4094074925)) (node (lf 1990851) (lf 91269867290632) (lf 1990851) (lf 1990851)) (node (lf 141304359002353) (lf 140749300858916) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 56628003266567) (lf 13087801408) (lf 56628003266567) (lf 56628003266567)) (node (lf 117111478853765) (lf 7379508371979579588652) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449976939) (lf 108863463317574) (lf 7449976939) (lf 7449976939)) (node (lf 3195173) (lf 1153035866970128452) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 7084306408210998558736) (lf 131403384938639) (lf 131403384938639)) (node (lf 1080987069898621072) (lf 109963242962996) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419347121) (lf 1062940778772611080) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1171471) (lf 774708756708950046) (lf 1171471) (lf 1171471)) (node (lf 11437512784544503578646) (lf 92369580261406) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761941) (lf 9298239982621621616704) (lf 761941) (lf 761941)) (node (lf 1144050111280365782) (lf 1107982274886811662) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 156136825651212) (lf 1008901984982138926) (lf 156136825651212) (lf 156136825651212)) (node (lf 4362592287) (lf 9371909846634584522782) (lf 4362592287) (lf 4362592287)) (node (lf 15638241445) (lf 138005219033096) (lf 15638241445) (lf 15638241445)) (node (lf 3187075) (lf 1153056755543883812) (lf 3187075) (lf 3187075))) (node (node (lf 57727112241161) (lf 1144019869408149568) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023060679) (lf 8265006130714777223212) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930605) (lf 1130531062973005892) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457327) (lf 135253889826896) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (node (lf 106114751766697) (lf 95667175669776) (lf 106114751766697) (lf 106114751766697)) (node (lf 134704470319301) (lf 105565330604086) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 140751447654408) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671480967) (lf 963857187447791646) (lf 10671480967) (lf 10671480967)) (node (lf 1499305) (lf 95668115193886) (lf 1499305) (lf 1499305)) (node (lf 1827031) (lf 9372081006510169096264) (lf 1827031) (lf 1827031)) (node (lf 2089211) (lf 96768163627028) (lf 2089211) (lf 2089211))) (node (node (lf 303139) (lf 963869282075697204) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 7822230227550390878248) (lf 17114325167) (lf 17114325167)) (node (lf 6912794663) (lf 137999849668628) (lf 6912794663) (lf 6912794663)) (node (lf 3227913) (lf 1153051258119880742) (lf 3227913) (lf 3227913))) (node (node (lf 7181033515) (lf 15033172003) (lf 7181033515) (lf 7181033515)) (node (lf 12101532530700077023300) (lf 9371954890327439704108) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1135039063399366828) (lf 140754334302278) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3408193) (lf 9003074085033454960744) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40134926016521) (lf 3359103) (lf 40134926016521) (lf 40134926016521)) (node (lf 3691421747) (lf 8264961079325340647440) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951430) (lf 8265105215404137693238) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329300533) (lf 792723703766220812) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14026940559) (lf 963862690173468712) (lf 14026940559) (lf 14026940559)) (node (lf 1548443) (lf 100066161770526) (lf 1548443) (lf 1548443)) (node (lf 17248821457) (lf 8265105231896812109908) (lf 17248821457) (lf 17248821457)) (node (lf 2089087) (lf 130853695766550) (lf 2089087) (lf 2089087))) (node (node (lf 125905692598437) (lf 963877534855512118) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581233) (lf 9371846801737359360040) (lf 1581233) (lf 1581233)) (node (lf 7584161865) (lf 140748495478820) (lf 7584161865) (lf 7584161865)) (node (lf 3326229) (lf 16510222454) (lf 3326229) (lf 3326229))) (node (node (lf 97318390292645) (lf 1135023665269669972) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027415695) (lf 9298023799943902789678) (lf 14027415695) (lf 14027415695)) (node (lf 132507192058031) (lf 15972917358) (lf 132507192058031) (lf 132507192058031)) (lf 3424585)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 61026049810447) (lf 6346391609265000529936) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192721) (lf 7084369478396991160372) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792527921232) (lf 17180033032) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 24740152582149) (lf 963859940119330832) (lf 24740152582149) (lf 24740152582149)) (node (lf 16443154611) (lf 9298113855443775946768) (lf 16443154611) (lf 16443154611)) (node (lf 1826971) (lf 7896161332227578953792) (lf 1826971) (lf 1826971)) (node (lf 8523800663) (lf 1153055654421626892) (lf 8523800663) (lf 8523800663))) (node (node (lf 47830836371463) (lf 1135014320024813612) (lf 47830836371463) (lf 47830836371463)) (node (lf 8389107757) (lf 123155906297886) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 138001997414408) (lf 7852597349) (lf 7852597349)) (node (lf 141304358904001) (lf 1153030367264423972) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 100617059377319) (lf 963875884313002048) (lf 100617059377319) (lf 100617059377319)) (node (lf 954873085387358340) (lf 8264952087519248678956) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040960235) (lf 138004279984232) (lf 16040960235) (lf 16040960235)) (node (lf 3326245) (lf 1153049061109858372) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715651726) (lf 8855193839290336739344) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839151123) (lf 9298059832039456702516) (lf 5839151123) (lf 5839151123)) (node (lf 132506789224625) (lf 1441800) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 25840603766799) (lf 810737553727979550) (lf 25840603766799) (lf 25840603766799)) (node (lf 16577388723) (lf 9297915704756752678942) (lf 16577388723) (lf 16577388723)) (node (lf 16980353237) (lf 117661166649416) (lf 16980353237) (lf 16980353237)) (node (lf 1144050110474928310) (lf 8560226076996030562318) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1288081174635470862) (lf 1135002771931029550) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8523341879) (lf 9298239963929923944478) (lf 8523341879) (lf 8523341879)) (node (lf 16443547845) (lf 1130494775330652172) (lf 16443547845) (lf 16443547845)) (node (lf 3260675) (lf 1098975077242667046) (lf 3260675) (lf 3260675))) (node (node (lf 1333122667058085896) (lf 13422362691) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 8486466154191170060422) (lf 8855337969871575646252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091627) (lf 1130538759554515012) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391797) (lf 1153051260938453072) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 132504104607917) (lf 9371729694952907980816) (lf 132504104607917) (lf 132504104607917)) (node (lf 134155184283858) (lf 9298023804341949300790) (lf 134155184283858) (lf 134155184283858)) (node (lf 16577880243) (lf 16509747208) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 1134996726899245086) (lf 1187857) (lf 1187857)) (node (lf 1581225) (lf 8855220868584682405918) (lf 1581225) (lf 1581225)) (node (lf 1826975) (lf 138552693194836) (lf 1826975) (lf 1826975)) (node (lf 14020088513050675347516) (lf 140750776483860) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351843) (lf 1080962877555081268) (lf 1351843) (lf 1351843)) (node (lf 175926223028284) (lf 8264961092519480180776) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638257831) (lf 137999849668630) (lf 15638257831) (lf 15638257831)) (node (lf 3178765) (lf 13288996934) (lf 3178765) (lf 3178765))) (node (node (lf 15772000427) (lf 16107462768) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035269) (lf 7084369475098456277038) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826572574823) (lf 1130531063778312272) (lf 69826572574823) (lf 69826572574823)) (node (lf 3522881) (lf 1153056760107286632) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205152082650513412) (lf 3473791) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 92487031301390908245950482) (lf 7379562399781945344016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135254830145734) (lf 9371954895824997842998) (lf 135254830145734) (lf 135254830145734)) (node (lf 134706483601589) (lf 11812306956) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14027202705) (lf 810742501865848876) (lf 14027202705) (lf 14027202705)) (node (lf 1564827) (lf 9371765731446508404766) (lf 1564827) (lf 1564827)) (node (lf 1892581) (lf 8855446079352376918102) (lf 1892581) (lf 1892581)) (node (lf 14093884496544365527102) (lf 13959299094) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125905692565637) (lf 1080971125167358006) (lf 125905692565637) (lf 125905692565637)) (node (lf 565315) (lf 8265096200508301541416) (lf 565315) (lf 565315)) (node (lf 108807456308923179341512744) (lf 1130517866820010022) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391773) (lf 1099005864239333480) (lf 3391773) (lf 3391773))) (node (node (lf 130303739125925) (lf 1080981569252753494) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040681671) (lf 9298059828740921819182) (lf 16040681671) (lf 16040681671)) (node (lf 17114718443) (lf 16846340214) (lf 17114718443) (lf 17114718443)) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 11142328842320922066958) (lf 86871082516496) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15101206729) (lf 7379562419573154644020) (lf 15101206729) (lf 15101206729)) (node (lf 141303419363561) (lf 96768029392904) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 95117487743115) (lf 1008913528579162128) (lf 95117487743115) (lf 95117487743115)) (node (lf 1098981675319574692) (lf 9371954874934276915216) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056395) (lf 9371900858127027437632) (lf 2056395) (lf 2056395)) (node (lf 69826975031351) (lf 936826793187524622) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10256777044239291965458) (lf 864786796906020910) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16980123837) (lf 7896161313535881281566) (lf 16980123837) (lf 16980123837)) (node (lf 7315693637) (lf 2056200) (lf 7315693637) (lf 7315693637)) (node (lf 141303419248833) (lf 130852890460196) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 6715398561535624495238) (lf 1008911880586788928) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 7084369473998944649260) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 138005219508342) (lf 16040943787) (lf 16040943787)) (node (lf 3457321) (lf 127556637229126) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630618117) (lf 3162479) (lf 4630618117) (lf 4630618117)) (node (lf 106114751783085) (lf 7084324422609508073488) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309215443) (lf 139650057355316) (lf 16309215443) (lf 16309215443)) (node (lf 8892402629997261095088) (lf 13153894408) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 96216999387275) (lf 878307491057238046) (lf 96216999387275) (lf 96216999387275)) (node (lf 135801968418983) (lf 7379472335485979164702) (lf 135801968418983) (lf 135801968418983)) (node (lf 8523620447) (lf 139651399532616) (lf 8523620447) (lf 8523620447)) (node (lf 25233899636) (lf 134149948997646) (lf 25233899636) (lf 25233899636))) (node (node (lf 1581215) (lf 819754099167117364) (lf 1581215) (lf 1581215)) (node (lf 12953575607) (lf 7084324435803647606824) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 10403020812) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 114360350015526) (lf 3416479) (lf 3416479))) (node (node (lf 11879653541) (lf 1144024264971190339) (lf 11879653541) (lf 11879653541)) (node (lf 40136939708425) (lf 117659287601196) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057823917) (lf 1130517868967493702) (lf 132507057823917) (lf 132507057823917)) (node (lf 3424567) (lf 17181769832) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (node (lf 132504104607889) (lf 7822230214356251344912) (lf 132504104607889) (lf 132504104607889)) (node (lf 1761367) (lf 9298059833138968330294) (lf 1761367) (lf 1761367)) (node (lf 8389566579) (lf 140753058463752) (lf 8389566579) (lf 8389566579))) (node (node (lf 44531361882121) (lf 774711505823563816) (lf 44531361882121) (lf 44531361882121)) (node (lf 516147) (lf 7379508364282998194206) (lf 516147) (lf 516147)) (node (lf 193520556818524) (lf 138552827412566) (lf 193520556818524) (lf 193520556818524)) (node (lf 141304224719069) (lf 16375513108) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1351717) (lf 1144013269854871604) (lf 1351717) (lf 1351717)) (node (lf 21475369022) (lf 7896071247040891846696) (lf 21475369022) (lf 21475369022)) (node (lf 16577781959) (lf 1130512369127571492) (lf 16577781959) (lf 16577781959)) (node (lf 3244303) (lf 1062963873080770640) (lf 3244303) (lf 3244303))) (node (node (lf 8633859947400709554314) (lf 16912449603) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127557309112518) (lf 8264961095818015064110) (lf 127557309112518) (lf 127557309112518)) (node (lf 69826438291503) (lf 140754334384208) (lf 69826438291503) (lf 69826438291503)) (lf 3227973))) (node (node (node (lf 2885787659) (lf 734173610343907344) (lf 2885787659) (lf 2885787659)) (node (lf 12282388627) (lf 9298023783451228373008) (lf 12282388627) (lf 12282388627)) (node (lf 1007709) (lf 7822320312737077985344) (lf 1007709) (lf 1007709)) (node (lf 134705544077493) (lf 140749300662284) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14161436819) (lf 864785697394393132) (lf 14161436819) (lf 14161436819)) (node (lf 1400987) (lf 7896071241543333707806) (lf 1400987) (lf 1400987)) (node (lf 1876131) (lf 85221546491912) (lf 1876131) (lf 1876131)) (node (lf 141304358953151) (lf 91270471270436) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8412526037914533249156) (lf 1144014369366499382) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 9298167911833444024360) (lf 1614019) (lf 1614019)) (node (lf 128108474212521) (lf 1130531060959739942) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522845) (lf 1108016362028974190) (lf 3522845) (lf 3522845))) (node (node (lf 103915728511117) (lf 1144031964036055126) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040648847) (lf 123156980039726) (lf 16040648847) (lf 16040648847)) (node (lf 140203773452463) (lf 1062977063663534184) (lf 140203773452463) (lf 140203773452463)) (lf 3391829)))) (node (node (node (node (lf 1335435) (lf 3162467) (lf 1335435) (lf 1335435)) (node (lf 131403519221927) (lf 9297870661063897497616) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101206673) (lf 8265006135112823734324) (lf 15101206673) (lf 15101206673)) (node (lf 132507191877809) (lf 140748494503944) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 774698310208405636) (lf 1135014318145765392) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 65425170161703) (lf 6641584558137745408030) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321749) (lf 9371909865326282195008) (lf 6510321749) (lf 6510321749)) (node (lf 140204310323415) (lf 1153012773601722382) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1269907) (lf 13087653934) (lf 1269907) (lf 1269907)) (node (lf 1135012671898681516) (lf 9371900839435329765406) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6778560549) (lf 138004547862536) (lf 6778560549) (lf 6778560549)) (node (lf 9482770506746634698944) (lf 9003056033251550101540) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 8486322024707295297670) (lf 1080969474624847936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504384708614) (lf 9297978762848117375020) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722712109) (lf 1130517868833275972) (lf 62129722712109) (lf 62129722712109)) (node (lf 3391789) (lf 127557308317776) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 132503030849705) (lf 9297933711458680799248) (lf 132503030849705) (lf 132503030849705)) (node (lf 1744981) (lf 9298167918430513791028) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 140750776483848) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671497359) (lf 10603749406) (lf 10671497359) (lf 10671497359)) (node (lf 12282405033) (lf 9297933719155262193694) (lf 12282405033) (lf 12282405033)) (node (lf 8523603999) (lf 8855446071655795523656) (lf 8523603999) (lf 8523603999)) (node (lf 1024123) (lf 1153051256509267982) (lf 1024123) (lf 1024123))) (node (node (lf 1843345) (lf 12080930868) (lf 1843345) (lf 1843345)) (node (lf 12819292335) (lf 7084333443002902364200) (lf 12819292335) (lf 12819292335)) (node (lf 7986864231) (lf 936833944174329870) (lf 7986864231) (lf 7986864231)) (node (lf 3547567) (lf 17181229094) (lf 3547567) (lf 3547567))) (node (node (lf 1400875) (lf 14228676692) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 139649520484396) (lf 57729796874309) (lf 57729796874309)) (node (lf 9298240007368016167084) (lf 1130531063107223622) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3391803) (lf 17181818990) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 8855301943827497320592) (lf 9371756716550672252944) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12617996332616565440534) (lf 131953610063926) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389566549) (lf 9076437672385918910476) (lf 8389566549) (lf 8389566549))) (node (node (lf 1225023080250834952) (lf 864783498371137576) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11585104751533025017898) (lf 9297969747952281223198) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101321425) (lf 139653010145376) (lf 15101321425) (lf 15101321425)) (node (lf 9445872513900345131196) (lf 936839987327189014) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88255274414891845003001860) (lf 900827140072210486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575601) (lf 9371810772940340330536) (lf 12953575601) (lf 12953575601)) (node (lf 1908841) (lf 1130533259848810532) (lf 1908841) (lf 1908841)) (node (lf 3490065) (lf 15570698344) (lf 3490065) (lf 3490065))) (node (node (lf 59926403915789) (lf 17047249022) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925323) (lf 105564793733166) (lf 1925323) (lf 1925323)) (node (lf 16175194347) (lf 15838961772) (lf 16175194347) (lf 16175194347)) (lf 3211591))) (node (node (node (lf 11476770955) (lf 864780748316999696) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 9371846788543219826704) (lf 1482805) (lf 1482805)) (node (lf 1827037) (lf 9298059838636526469184) (lf 1827037) (lf 1827037)) (node (lf 1103514964915290292) (lf 9076734909961325903884) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3556941829) (lf 954857689941966892) (lf 3556941829) (lf 3556941829)) (node (lf 4362575925) (lf 9371810767442782191646) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 16844488712) (lf 1892515) (lf 1892515)) (node (lf 9445881521099734106302) (lf 11812503588) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 25841275035655) (lf 900825483422752832) (lf 25841275035655) (lf 25841275035655)) (node (lf 1613893) (lf 7895990184446622285868) (lf 1613893) (lf 1613893)) (node (lf 8855486620552901755048) (lf 1130538757541249062) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473695) (lf 108864805060676) (lf 3473695) (lf 3473695))) (node (node (lf 8707709976289488486564) (lf 1144037461594194016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074081079438) (lf 8265096203806836424750) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1974385) (lf 140754334613612) (lf 1974385) (lf 1974385)) (lf 3408215))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 1144052852273938499) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 8855446057362144362542) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662171752) (lf 140746883694600) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140957195) (lf 954842291477176336) (lf 1140957195) (lf 1140957195)) (node (lf 11363716799950764785700) (lf 138548129792016) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1827027) (lf 131954281152576) (lf 1827027) (lf 1827027)) (node (lf 7986896983) (lf 135249326424076) (lf 7986896983) (lf 7986896983))) (node (node (lf 47830836371475) (lf 1080958479508570156) (lf 47830836371475) (lf 47830836371475)) (node (lf 499765) (lf 9371846796239801221150) (lf 499765) (lf 499765)) (node (lf 1990819) (lf 137999849668616) (lf 1990819) (lf 1990819)) (node (lf 141304359002337) (lf 107763145932836) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 88859811084653856798556166) (lf 954868685058244672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907571875973) (lf 98967589650476) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315742795) (lf 138002669371472) (lf 7315742795) (lf 7315742795)) (node (lf 3227941) (lf 127556503011396) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (node (lf 7010555477762724118670) (lf 7379454313390888255504) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 7822320306140008218676) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 1098969576328445960) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 17043571204107) (lf 783715955963707422) (lf 17043571204107) (lf 17043571204107)) (node (lf 11437512780695877238806) (lf 7822176178857304195102) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1024093) (lf 9372026958916594040896) (lf 1024093) (lf 1024093)) (node (lf 1144050111280365750) (lf 140749300678670) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1302559) (lf 1080959579020197934) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 8855446048566051340318) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 17181925384) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 11812519974) (lf 3195139) (lf 3195139))) (node (node (lf 57727112224777) (lf 1144019866924638272) (lf 57727112224777) (lf 57727112224777)) (node (lf 118210990497927) (lf 9298023798844391161900) (lf 118210990497927) (lf 118210990497927)) (node (lf 110016824881924623630630956) (lf 1130533261996294212) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3277107) (lf 17181573200) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1006706695) (lf 1006706695)) (node (lf 97318390276241) (lf 7822203192758487072784) (lf 97318390276241) (lf 97318390276241)) (node (lf 134705007206597) (lf 7822284278442500816950) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662547) (lf 15570108424) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 963877533244899358) (lf 11745222791) (lf 11745222791)) (node (lf 12953493673) (lf 7822203200455068467230) (lf 12953493673) (lf 12953493673)) (node (lf 17114587351) (lf 117661971955796) (lf 17114587351) (lf 17114587351)) (node (lf 2056435) (lf 1441812) (lf 2056435) (lf 2056435))) (node (node (lf 319523) (lf 1008905279020367907) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 8264952085320225423400) (lf 17114325151) (lf 17114325151)) (node (lf 16040927463) (lf 138001997414420) (lf 16040927463) (lf 16040927463)) (node (lf 3260681) (lf 1153056755678101542) (lf 3260681) (lf 3260681))) (node (node (lf 90068884478223274941366282) (lf 15033720928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101532530700077023240) (lf 98967723868206) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1957999) (lf 13959913552) (lf 1957999) (lf 1957999)) (node (lf 3440961) (lf 1153051262549065832) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740061023700435124228) (lf 3383707) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7717953587) (lf 8855256889685120040976) (lf 7717953587) (lf 7717953587)) (node (lf 122060220809414) (lf 8855401025763917086774) (lf 122060220809414) (lf 122060220809414)) (node (lf 68727329169461) (lf 1153011673955860492) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114910844559503) (lf 1008898681950502947) (lf 114910844559503) (lf 114910844559503)) (node (lf 2056381) (lf 8264961087021922041886) (lf 2056381) (lf 2056381)) (node (lf 1153045214564942032) (lf 9298167936022699835476) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 14093884496544902529118) (lf 17181310998) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125905424130181) (lf 1008906383028650038) (lf 125905424130181) (lf 125905424130181)) (node (lf 17248559281) (lf 117659019165736) (lf 17248559281) (lf 17248559281)) (node (lf 7584161833) (lf 138000521805862) (lf 7584161833) (lf 7584161833)) (node (lf 3211543) (lf 2097328) (lf 3211543) (lf 3211543))) (node (node (lf 97318390292621) (lf 1144030864524427348) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730823) (lf 9371810776238875213870) (lf 16040730823) (lf 16040730823)) (node (lf 17114734831) (lf 16846274670) (lf 17114734831) (lf 17114734831)) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 61026049777679) (lf 6641539514444890226704) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513262256791027728) (lf 8264961099116549947444) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 132507192107241) (lf 91262015422472) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3020038157) (lf 963849490866397200) (lf 3020038157) (lf 3020038157)) (node (lf 12685058213) (lf 9371900831738748370960) (lf 12685058213) (lf 12685058213)) (node (lf 1728715) (lf 8265096213702441074752) (lf 1728715) (lf 1728715)) (node (lf 8523800631) (lf 747675606019391502) (lf 8523800631) (lf 8523800631))) (node (node (lf 47832447049751) (lf 1144008874291871788) (lf 47832447049751) (lf 47832447049751)) (node (lf 1024061) (lf 131951999451166) (lf 1024061) (lf 1024061)) (node (lf 7047258181) (lf 114359611817992) (lf 7047258181) (lf 7047258181)) (node (lf 141304224686305) (lf 114360215797796) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 127005338443943) (lf 963875879145463872) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026930679425286276) (lf 8855247897879028072492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726091) (lf 138004548419692) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 1153051260133146692) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3195245) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959783715618958) (lf 9371702673355143708688) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 117659824472116) (lf 14430150867) (lf 14430150867)) (node (lf 141303419117745) (lf 127555160834056) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 25840603750411) (lf 819741997224189982) (lf 25840603750411) (lf 25840603750411)) (node (lf 12819292327) (lf 9371702681051725103134) (lf 12819292327) (lf 12819292327)) (node (lf 138553499295956) (lf 123158724870216) (lf 138553499295956) (lf 138553499295956)) (node (lf 7986913385) (lf 9076734911060837531662) (lf 7986913385) (lf 7986913385))) (node (node (lf 12819095695) (lf 1135014320159031342) (lf 12819095695) (lf 12819095695)) (node (lf 4228243487) (lf 9372026940224896368670) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 1130512367516958732) (lf 16443547813) (lf 16443547813)) (node (lf 3293443) (lf 1107982276497424422) (lf 3293443) (lf 3293443))) (node (node (lf 128104447402149) (lf 13423370312) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 9298059827641410191404) (lf 1646665) (lf 1646665)) (node (lf 132507057873069) (lf 140750642962500) (lf 132507057873069) (lf 132507057873069)) (node (lf 3424565) (lf 1153052360450097232) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543626759) (lf 3506553) (lf 1543626759) (lf 1543626759)) (node (lf 132503030833297) (lf 7084360451406527102992) (lf 132503030833297) (lf 132503030833297)) (node (lf 134154714497220) (lf 9371810780636921724982) (lf 134154714497220) (lf 134154714497220)) (node (lf 16309182643) (lf 2097160) (lf 16309182643) (lf 16309182643))) (node (node (lf 9346855575561) (lf 1135014319085289502) (lf 9346855575561) (lf 9346855575561)) (node (lf 105565331554472) (lf 9297942726354516951070) (lf 105565331554472) (lf 105565331554472)) (node (lf 17114587295) (lf 139652204838996) (lf 17114587295) (lf 17114587295)) (node (lf 14020088513050675216444) (lf 13959299092) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1368227) (lf 1135006073083625524) (lf 1368227) (lf 1368227)) (node (lf 175926223028284) (lf 7379562412976084877352) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577847527) (lf 747687708499165220) (lf 16577847527) (lf 16577847527)) (node (lf 3244301) (lf 140750777352262) (lf 3244301) (lf 3244301))) (node (node (lf 11745452171) (lf 16107044931) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249747652) (lf 7379517380278345973806) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129856897071) (lf 1130533262801600592) (lf 62129856897071) (lf 62129856897071)) (node (lf 3547567) (lf 1153052362329145452) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205152083120300038) (lf 3506559) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12282405043) (lf 105562780467216) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951430) (lf 9298239977124063477814) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664461525) (lf 1044931879969292300) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 936845489248256140) (lf 819749701120606252) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 2056383) (lf 7379562407478526738462) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 9371954913417183887446) (lf 1925349) (lf 1925349)) (node (lf 115457101795695841518534718) (lf 16509747222) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6641602578041397330052) (lf 1135007172595253302) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 9298113868637915480104) (lf 581699) (lf 581699)) (node (lf 132506789404873) (lf 11141341222) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440925) (lf 140753059053672) (lf 3440925) (lf 3440925))) (node (node (lf 130303739125901) (lf 1080981565829988419) (lf 130303739125901) (lf 130303739125901)) (node (lf 13624729743) (lf 9371846805035894243374) (lf 13624729743) (lf 13624729743)) (node (lf 140203773485231) (lf 2097307) (lf 140203773485231) (lf 140203773485231)) (lf 3211601)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594852366) (lf 7822131135164449013776) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16174948553) (lf 105565196386356) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074417) (lf 11006148616) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 95117487743109) (lf 1080953530431176720) (lf 95117487743109) (lf 95117487743109)) (node (lf 1499191) (lf 9298239956233342550032) (lf 1499191) (lf 1499191)) (node (lf 1663131) (lf 8265105220901695832128) (lf 1663131) (lf 1663131)) (node (lf 140204310421719) (lf 9529638926) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10256777044238822162438) (lf 900815587817930787) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12685058221) (lf 8265096195010743402526) (lf 12685058221) (lf 12685058221)) (node (lf 7315693605) (lf 127553751547912) (lf 7315693605) (lf 7315693605)) (node (lf 1157564759124345056) (lf 134151425392676) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 8486322024707362447522) (lf 1008911876090257472) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027664485213765386246) (lf 100067101294636) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9224444023324234301610) (lf 17181925552) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162411) (lf 129755660517446) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 97318524526737) (lf 94567664025616) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134419) (lf 8265096207105371308084) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107209818288) (lf 1062957271447273480) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 9731956875) (lf 900827138461597726) (lf 9731956875) (lf 9731956875)) (node (lf 135802505322663) (lf 94568603549726) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338079) (lf 8265096218100487585864) (lf 6510338079) (lf 6510338079)) (node (lf 25233899624) (lf 17181032462) (lf 25233899624) (lf 25233899624))) (node (node (lf 1843359) (lf 864790088797028387) (lf 1843359) (lf 1843359)) (node (lf 12953575599) (lf 94569274638376) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 1130531059214909452) (lf 7449944167) (lf 7449944167)) (node (lf 3449251) (lf 8560226090190170095654) (lf 3449251) (lf 3449251))) (node (node (lf 15637749925) (lf 1144024269602144328) (lf 15637749925) (lf 15637749925)) (node (lf 57729796874311) (lf 123156845821996) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104396091565) (lf 13288824902) (lf 139104396091565) (lf 139104396091565)) (node (lf 3473719) (lf 130857722298476) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4764917767) (lf 3375485) (lf 4764917767) (lf 4764917767)) (node (lf 7084346957107568115856) (lf 8264952072126085890064) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 65426781003799) (lf 116560447045686) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852679253) (lf 140753326931976) (lf 7852679253) (lf 7852679253))) (node (node (lf 1224988445433233416) (lf 783718705078321192) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516139) (lf 98966650126366) (lf 516139) (lf 516139)) (node (lf 1585320401457348688) (lf 139652339056726) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224653533) (lf 1062977062656868372) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 29140078370853) (lf 864791188308672547) (lf 29140078370853) (lf 29140078370853)) (node (lf 21475369020) (lf 8265006128515753967656) (lf 21475369020) (lf 21475369020)) (node (lf 16577781927) (lf 11007123492) (lf 16577781927) (lf 16577781927)) (node (lf 3293455) (lf 1071971072335528016) (lf 3293455) (lf 3293455))) (node (node (lf 1417261) (lf 16913031292) (lf 1417261) (lf 1417261)) (node (lf 127557309112516) (lf 9297978763947629002798) (lf 127557309112516) (lf 127557309112516)) (node (lf 13503584177088541573222) (lf 15570526312) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3293509))) (node (node (node (lf 2885804043) (lf 756694357259911184) (lf 2885804043) (lf 2885804043)) (node (lf 16308953267) (lf 9371810759746200797200) (lf 16308953267) (lf 16308953267)) (node (lf 778323) (lf 7896107289032050409536) (lf 778323) (lf 778323)) (node (lf 1135041812513980628) (lf 1153029266142167052) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 115460667555987) (lf 11543085091) (lf 115460667555987) (lf 115460667555987)) (node (lf 2056363) (lf 8265006123018195828766) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 137998104625160) (lf 1925351) (lf 1925351)) (node (lf 141304358887615) (lf 8707610890496253411364) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8412526040113556504708) (lf 1144021519950659638) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 9371954888128416448552) (lf 1630403) (lf 1630403)) (node (lf 132506789159081) (lf 1130533259983028262) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359007) (lf 140753461706862) (lf 3359007) (lf 3359007))) (node (node (lf 130304812884133) (lf 1144031961552699459) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040845455) (lf 131953073193006) (lf 16040845455) (lf 16040845455)) (node (lf 16040911023) (lf 1130533264412213352) (lf 16040911023) (lf 16040911023)) (lf 3424597)))) (node (node (node (node (lf 1597579) (lf 3195235) (lf 1597579) (lf 1597579)) (node (lf 131403519221903) (lf 9371657637358869921808) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948497) (lf 8855301945472603127860) (lf 16174948497) (lf 16174948497)) (node (lf 141303419347177) (lf 96768163627016) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 94567664820362) (lf 1144003925214478352) (lf 94567664820362) (lf 94567664820362)) (node (lf 65424633159703) (lf 6715371534432717832222) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389402717) (lf 8855446067257749012544) (lf 8389402717) (lf 8389402717)) (node (lf 140204310323383) (lf 936845489046421518) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1269899) (lf 963865983540641827) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 8265105202209998159902) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 138004682096648) (lf 15906709733) (lf 15906709733)) (node (lf 1157564758318907584) (lf 1153049058962374692) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1384489) (lf 1080969471201927232) (lf 1384489) (lf 1384489)) (node (lf 14430052551) (lf 105564659515436) (lf 14430052551) (lf 14430052551)) (node (lf 68726792478765) (lf 13154607172) (lf 68726792478765) (lf 68726792478765)) (node (lf 3457325) (lf 129756331606096) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (node (lf 106114751783057) (lf 9371720687753653223440) (lf 106114751783057) (lf 106114751783057)) (node (lf 64327135043605) (lf 9371954894725486215220) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896947) (lf 13959299080) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745239183) (lf 13087522846) (lf 11745239183) (lf 11745239183)) (node (lf 1499317) (lf 9371720695450234617886) (lf 1499317) (lf 1499317)) (node (lf 15101321431) (lf 9298167929425630068808) (lf 15101321431) (lf 15101321431)) (node (lf 1040507) (lf 1153055654555844622) (lf 1040507) (lf 1040507))) (node (node (lf 1843393) (lf 12080144436) (lf 1843393) (lf 1843393)) (node (lf 12819292319) (lf 7379481348182792060968) (lf 12819292319) (lf 12819292319)) (node (lf 7449927751) (lf 10403037198) (lf 7449927751) (lf 7449927751)) (node (lf 3383707) (lf 8707908129171172032550) (lf 3383707) (lf 3383707))) (node (node (lf 3154485291) (lf 14362001443) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 9371900847131911159852) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080994218402152620) (lf 1130534361642156102) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3522875) (lf 17181868148) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3473789) (lf 13356032135) (lf 13356032135)) (node (lf 8855301943827497287824) (lf 7084369458605781860368) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 12618104422856248672278) (lf 139650191573046) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566517) (lf 1152999579327774732) (lf 8389566517) (lf 8389566517))) (node (node (lf 9731956877) (lf 864783491928686632) (lf 9731956877) (lf 9731956877)) (node (lf 1564861) (lf 9371756724247253647390) (lf 1564861) (lf 1564861)) (node (lf 17248821471) (lf 138554572243056) (lf 17248821471) (lf 17248821471)) (node (lf 9445872513900345000124) (lf 108863462883350) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274414894044026257412) (lf 12215148598) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197744817) (lf 109962437656616) (lf 141300197744817) (lf 141300197744817)) (node (lf 7584161895) (lf 1130534359360454692) (lf 7584161895) (lf 7584161895)) (node (lf 3522833) (lf 15839133804) (lf 3522833) (lf 3522833))) (node (node (lf 11068316684945203691532) (lf 963886879429279828) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1663115) (lf 7822284274044454305838) (lf 1663115) (lf 1663115)) (node (lf 132507192090799) (lf 15838699628) (lf 132507192090799) (lf 132507192090799)) (lf 3260743))) (node (node (node (lf 11476787339) (lf 900799095143424016) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 116557896908816) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810643) (lf 9371846814931498893376) (lf 1810643) (lf 1810643)) (node (lf 9298262528114529304756) (lf 1153035863212032012) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5704425477) (lf 963864884028997667) (lf 5704425477) (lf 5704425477)) (node (lf 4362575917) (lf 109961766567966) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 16844505096) (lf 1990891) (lf 1990891)) (node (lf 9445881521099733975230) (lf 1044931881579905060) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 56628003282983) (lf 12885426211) (lf 56628003282983) (lf 56628003282983)) (node (lf 11953940559313576148996) (lf 8264925065921484406828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1049465172316979368) (lf 140748629696550) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490079) (lf 1153030369411907652) (lf 3490079) (lf 3490079))) (node (node (lf 8707655931444491223180) (lf 1135039058432458864) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978771065159822) (lf 9298113871936450363438) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129856946281) (lf 1130538762775740532) (lf 62129856946281) (lf 62129856946281)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p31516 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1762881c5850b51440632686a6a1ff148c2bd50fd8866126287dc52307a143e6024806ca1e7148c87950f788c212623eec4c5093111b63b4883708d90ade2658702856b0ad415b82f88e931d243ee85d6903f215440f84ea8337053c0cd50f58a960f2c291857ea17307d403447dd901a20e2038c5850bad01be3ee90b8800301bc0008070a1e70f2c2bc50b58566066a0fad0b50fa5079e0fa81e705f143c68508824872f0dbc1cb446d86de1f7c1cb446b88d6121c23650ef885e11a2876c6450a5a1422871c29f21c543ae414806d21d320343a450e78a4215fa872c67704e61712871c14721c51d564238754a1c714ec02a8188a1c3191435550df906e1da286ecfe70255436e262839f08c9410e02f9042a1b3132423450d78996179c37d5055868a415286ac30305fa0bfc5c850d3890611f41a086fe8d03053401e816e8cf70c9425b90948b8b1a04278867a8b83171427785c08f3f210c3cf50d18cbe198c64950cf8a6205da866c6450cf1432e322852d0cf10ac615882ad05f1067619f83430339432627785fa90571f04415415b828a00cc0ee815a813b01ec04e4f578d8a1b0c38d46ad8c8a19f2354c6a909f21ab27aacf551eae17fc7a95087866e421a863c8710f7f0b743e787bea18b21ac3dac84d0f69430e0fe82050396026a860c07b013542fe08f809aa17b10c432846f782a2072c012435b8dee0d6c38f50bb802e142285cc54507330dbc1cc439b86de01641cd50b7829e154c28447418f1e1d0252ad0b714b6197452a50b78cbe198c54647858f0a42d642a87428fb71f6c4298740a1670f0c1db8d0ca16311043fbc85d109a1fda857c5090d8e192c24c50ad8a8e15ea855c0070f06214c39150a985ba1f0c43387ba90b30c8c1a7473590b21cd4853c81109a9429618083509097217435a87378e6e212a851c36d06fd428642987daa13f05140ad46cd8d7a1b32323c6c70c8d42761b6850f077a0dfa3a7c74f0f0d191e3238498a137072403f80caa13319cc36f5097899204c2051c4cf068e1c0204fc09f0016028a84ad08b09a9424e36284c70d421bfa83dc32320f5424633786690a11423e35f868d0dcd423626b908b86a6422640b88190f95421e0e482350459419e19d87008fff117c3ff877a9dd70f7436484cb0bda1c0417585968dc31b0c36f86e10c8a149c2844ee9886e0fa423347298e861c9e00387290e4d3b7e26b86ed1dbb3f944074e93868a1c0a747c51102b501160248045009a012c76d8edf008e3a4c10d80d51dd203347478e951dd53a5e1a086fc9d2b0dac317825e9d1f0124022804d00963b6c0d88ede808b0354024804b008e01147478ee11dba3a540a78559210d3a3e024804b008e3a3c2ac814f008a419c74b908783620662842c6a10e3d3a5e8338049008e086c74b5067809201340239066a10711142238498a10313440a0507f8a4215ea83ec27705f141ee18183528e071b14381439386ea0e4a83cc375029a0104012507789f613b41c950758a460e2a839c529071520d64298834a0e314c4020838e8faf20343eb4e8f87d23a3a837c4e502811e3642a87848e671ccc3c647658e661d92041c11f010541b606681409d2b3a5410d8edca0cb05a4012505b87d241923bbd05b0eed41ae2e3822c8e7f1ddc39f9069901e135a833cedf07d23a42832c3e70459418e362819d0aa6155c3815061839208cc116505f8bf24176064822ca0b7219c4075059839208b282bd03d09ad415636284cb0bf21c02829c14f0ab20672828c7050e1a32823a7c8470e9d413e82787070e16337a827ccd9209b1c1466d4763906e1d8a418c8471061412e3228676a09312ac18c90478d861b82822c8550fa5410e2ac819aa08320c442387d48ff7219c3fd503f8eda20423cec85b0f3940f67f98810a0771fec43388569003206440047ff8e6e1ffa81cc7d7101a1e2a81bc135162540d61899016a0671ebc426876ea06304d464546fd8d8a1bf2817c7d310aa209a7f1c4eb1fc620b2816c65f06121b3a815c56702ae3bfa41ec83d0c1140a60e48228a04f15242bc50258a4219e427c85788b0713b435345818b0213b42c1502383f60be40aa8263050d40863ac886090cb02142cc90169083153c353483f90b2169439a883f0c1920f6432886710791ce639c8840a00f0c2c803501f9fca215a80ecff320230c1c808501b85720bc4118501982a2054c17c50178392080280ac2e30461404e2b3860a9ff71af47fd50118d7a129c32f86ce9ffb0c847fe500f8e721d6c06c47978f8a1db642d876c8ebb3ffc1a7473b8f96036439d875c8e4b1c943cb81c6a01b1f143d6c85b0f59402e1bc837b09314026329844ca00f129c2d286d0a00b09bc801c1c9062e0be2800c4a702453ffe7f987c4979f0c8c1908bce9ffb09941524ffb894e1b3a7fcc7830f1f214c3c74ff79fbe0d523e6c34f0e7b1cf43e6481d8e4a207427547a590861e923d0c8670f413fd6217844c9fe7216c42c4ff1864a3fbe1a98fed825a3fae3e18fe990ce1dda7f3c86f0eff20643bf4fe590ce21927f1c85310393f861a98fdf90ca219c3e14fdd86463f6e1808353011e1dce3e581250eb31cec3b94357811e049406c876d10b61d621aac35705a20d527ecc4a10602048a26dc4b7064a04aa26cc4db08e213627ebc59705ea12627eac3dd07f1) (ReplayFast.packedGroup 6 0x25401251cb8f5221828e4c75d0d9d461e25e9186a38f0d3c8e2cfff0da1470e25586dea383159c35b51bf82f20a8a8dec7b50ef546a625591a8a377065c82985f307f946e62a98196a36f17a41a2822900b608b28dac68f0dd6462435951b38a9e1b828d8cfe50dd946be21980f6a35b068479447f98eea1fe28d5c73d10a146a63879198a34f1a3437551a58ace18328d1c42f08cd4316347826502f61bac86282a2a3430ea4284519f82f60a8a8cec5670d65466e02d8024907b174441e4c278cba197c61351998b6e411a8cbc7c109a520f641e86eca32b0ccc3758fe70259464e4348ff30f9d464614a82f103f9463e2178448a31b128c32e86cea31719747fd501fa03e1b3a8c4c73710d51a5634a86eaa30f0cb48c2c68f0dd5460e1328768a303407c375517f8a9a065a400c80110dd45f629781709db707ec0e685ba9c4306341134e138a4a05c2707cedb1c26016402b8e0e9c273b6c71080551c253b6e024804b009a3b6a8b1d16300d945ee3d18216a2f3130c37f4519887e1462112c05b044945de27f867ca29f14c48a7464985f2192413d5175833240140cd5173807e0e328b8c53122df01041c9516d8f8a0d428b5c1d505f145a62ca81d4a2cf00b4036516581c60dac12f5163808a00028a7c041072120ae014853701aa180c415806a8f131e240ae484d841e2132878c53721e106be0d7914ea2bf148c8af485587de21523a2c7eb0e89458628e90a28f131e2408150e7807e401a3a0c54b0796439a0c3c5410096034c107806b0e82061a8afc3cb071d45762ac8198a2b7079417c47db8a7e013401480d507321f6c03451598e46455e3a68092a05f428c817856c82eb14bc0ba515588fa11a28a9c317202d454629281728fbb10bc3ee47d98fb21ccc0ae502d8a8e40b28a7c54d0a4a066c0cc8175200a05ca8a6c53102e9452e1758200a29314c40b9514783e205ca8a2c4c508c91e263b18788909b14ec0d28186844b089442644398872193407b44e9901e135203ec59100f900d601a84e88fdf13543d3881089d310443f787ed208a428427451438aae066213bc27721794506243848f07fd06760ce9138a27f03dc012513d891a125c1fd513b89ee16ea89cc4cd026144de2ca807d80fa075289ac5470a3e183c2bd51338a3e15ea898c34105f144be25586daa25b1e4c0c5512b8eda3f62894c4a9089543c61cc860321e143b601a909c8a3314641c05099899a0cfc098508f85be0ae23aac7550165418e2a4857ea0a309c407b502d8c2a15e23aac7550e55406e0398726a00f148c1c74fd7899e04c274ac33d203513a627490a29d1f1f0c1a848678a520e3a42dc487091e0fea429c21d109b154c0cc483788fa20da423c763000d21162ac83ac9087152c1d6483789020fea411c4a109a90d5e185835686ff0db41bf4821829e418a40cc6c91fad205e1ba90ec901b0514747480b8d864262404c4b9211d201e0768e94900b1c2c828415f828a057a0aec14502b9062e0a3818a830f051c0c346e98d7e1ba2377c6bf0ddd1bae35f86ea8dcf1afc37347f18d7a401a3e7c6bd20591b3e35e86ce873b0dbc1ce46d18d7a1b42376c6bf0dd91e063e787808eeb1f3c3ba475f8f9e1d7a3d4c8190f511f0640c88168e631f04398474b8f821d2a3ccc80d0f311cbe406872e8fc320343f04757901a1d5a3f3c8430fcd1e5642187948eb7210c3ad47e5909a1f923d7c84d0f5d190e42d86428f4f216c3d342dd90b60b723dec8670f791ec643387b08e5b20dc39643db908e0f6a3f5c8470fe11c8e42987228c87211432144eb904613aa3f4c82109d511ee405847a8f7b201423d47a9901211ea3d3c80708f50f6e3f483da8f331fac1ed42dd8f7a0b72136c7a904d91cb63d3826c838f1e640e340078e5a001a395c72b000d1c8e39180068e5f1cbc00347318e62001a0cec14f0339433e0a690cea17b1b1c85e415b8a2e056a86bc6c521ad425e08d9096a0cf1b14833507386ea41ca83ac37520e903de08e80f68ca31b1c32841d582a2075237dc6c50df51bfe36286fe8e031b143804199829e06620cbc14f032d05de0a6817682eb05340ba4171829a05c20b9c14d02e506560a78194871b0dd41c645978d92165a36fc6c30dbd1b7636186dc8db71b0c36d43ad86ee0eb213dc15304f510ee1bd843a82df05340b74131823604c2371c6c30dc53fee1878ffa871f0dd41c7438b86ea0e2a76fc4cb1dbd424e1a0909281471b14051505380be414a838c37520e1449e511868f145d0816217846483ff07fc1718204a24b12041ff51238bd618d2890c58d0b75447e2949106a00b0cf4802511d85560be21bfc03506fd43c6878856ca237053c1598557032d42d60a790b48feb216c3fa5119824e050288bc797069944560a3820f030d0e061b683808313051c0c45113805601b2061c0c3004942d62ab90b4a1ef163c24c482b8e9620ac2b64edf8bf23a4a231c46321ed21561f98498905f12d476f440190aa20ba1fec3fd091210023a8c8530ea11eee265900a8ed3219c3dd82dc8e8f1da441b8746a2230d9413050f38a9643ca887c0e90405443618b8294a087130427344e989d20e62229c14f2085113e227847f08a50e461ba8390a21715242bd47d3891e1224232406f8fa6215402c806ea213123c232510786ea00fc1c75105840e)) (q (ReplayFast.packedGroup 6 0x4b360b481fea59707f4964c28b05f14b1e26783470e054b162fa8508a5870a2c10152c18d32142295fc4170c694aa618192a906a94af6190875ca5773fec329844ea57317a42bb823d0c694ade25d812ca56b0cfc17c5147807a451a959c10f256312ec09552af894e488a956d14907ad4aae3f884a72042488a954c7c51fe64a9e25386d0a54b0bc410152a38b4a3dca950c1ff0406072412f529f8bba178c284529d882e18e294dc4c507fd4a4e0e481fc8bcb0e7c23545df8bbe1794284483d866220f28dac32d236900d61d88034905f1afc417527d898249f202cc3b700b11f6628d87d89a6b189469a526b8a7649aa925c3032495473e19891ce9ae7146c6b947db87721f6a426c04b10994586019916084db052c13646438d82190a396c14b0e59071e0a481c68e4b052439243db86e20f6a3ccc3710f31493e25e92928d2b0cb434a5039861e40e2333c52f249d14662518666807300e428c528b899a4a2a93ac37724e945260209148908b017c42250cf8082433a94ccfe5097a4a4c94bc68308d147a68f481dea52b1394212529386661baa34ac4b90d294a4626183410dfd4a3e17f834ca51b1294911528b8686032409852898aaa11841d65287896a1352942d2850a121b1c1399002a50b063c2f29028a50702f46f152818e42415293fc4b310451ffe3ff812aa4fb106c1ff848109cd211e0398031108d47ce26a919b9dba1baa710c33d1c41457626783470dfd44d684484d6a1e3179c05150bb845208b403d919aa1730c0c8c65039894e04927ebc1250eea218c3684ea38836139a6f4c73f0259378e1a38fd69b6f0c841a642a997b605ec62142a785520b541534d9f9c123a8c0d28e9a9ae70a140ae405980b243c26b7c1b9221535966db8d9f0762371a6a5c51d0076352a3ecc519050a1f626acc0192175352e8519039213d34fe82b86d081cf039c6c44d05807a49f2073cddd1a0a039a69ac6d31a530d9c38c4d059a2634a46a58d05091a35942a58d3f0b8e125c1fc862105da123469a8d3f0b8e1c0c6ac4d658c42147c0cf857a9a97188428f819f03e6352a6acc4e506ce1c7a6a5cd4b1aaf13dc2df4d4b8a3e18842bd4d3f833e44d46f14d35833e147c310910a9a53067c28f86211a2f15342bd40e781ce344c6eb81a51add039e6ee8d170a56067c0f9924f23e60104013803d01ce344c69f80471bae367c69a8de91a52033c85c8d4a9a2f345c68940e7a2ba016c0734d179bae069c6ab40e781ce49fa682cd65034235fa680cd051a02345a6a7c6a1057134166828d7303423562682c1a5034e353a680cd050346340293fc11f0236086c065527d8a5607e40b951f383e647ca93dc36502811e2628d82850f1149e67fc909ea4ef0bd4172811f0136027c01e81fca4eb047408f814f00be0092939c0a507f5457610d805b10a64572937d26f145149c627a838ea4df023c59b526d897a04b2935c50b034a15b28aec497091a343c1fc4d3d894e0c3c3684d319fd60d42694c3c11b3d343e02f915c90570f0c28881a7105533e63cf87c899eb33e467a80cf01a2343a67accf501a634c267cccf91a52035469e526982360502933c34b0281499605d80eea0df046c8374847908e040a931c37707f149862f582288e8b0124208874500d1465625e91949a9714646a5525f836e010a3a7c74f01251d0e3a18066a2c700a48b150b78b1a42da92ec37506ee0f4a92dc16903f5496685181f500d51f863f08838a4af12dc916525586ee100a929c32506a149461e581ba901712b418c880aa49f0a4c0b8524d8a52149c224524b893e471a924c351248f1ed43e352458d92164e2c98498839f073c11652438b6616b428452418cd619c4284523f896a461476e84d4a47b1a2432b86b4993b12cc25a8c9ca47712849115185865a461291cc4a1244640fc26a5237894248d69119233a07e135a918c4d901b21d7e3af881aa45f123c2448468a45b04b4915c77709a948a67f28fe9066647dc09685c7014a100a884c4c52212100a913c42f244b13141cf8466a4470c2c0478124a44312d425b8afca43f0ce41a3871e9f1b0efc1de8e549c733e1471c83c31f19487605d83ab07f9486e27684f72433170c31a52178aba06ea77bc2ff23c1386670c8f1b034a3bda0bbc52f02ed485626283ab080508be2fc822b845e0bac1155213817e17ac121822ca4231c2c905c5e92415483e2e28f78a41b0d04355520b868a1c02904cff32315217e32f830d0b4a1b3442e885f0f5e1e7c8f55207869e3f7c37552058aae065a901c49f0f9d480621b80f6a0570d9c81551ff862a411a8fec47f08d1065602d8194a3f706fc0bd8212a3f3114c1fe51f7866612f437651f58ace3dba8f9c52b02e545de823852722ee16fa863c6bf0d1e099486386eaa3e3212c7fd506b814a41aa8f7c4cb20cd47b62958170a3d7055c0f091e985b60a1a8f3c5d10dd147961328286a3c705c4297852b0dc5461625a9184a3c306fc0f151df883e17ac05f83fea3bb0f7c05b8082a3b71cbc3f451d98d321a7c8ebc5b50b5e14228d3c4b9234d47563298ffaa3a70c9c37546678612199c367484f89a61f0442751b389560c6c26187070682411c37f87010b6246ca8c0c4bb06661a348c0918aa3530c6c8d451cd812e47328e8c1c9046e02fc2fc83450459473e2e886eca39b) (ReplayFast.packedGroup 6 0x4a2c58641a9864e316c34791e717e902ae1e583190d86078c06685b70156072411c915303fa00f485f828b23aa400a055c5b7057e0b2c18c832706aa1f0c3e287c90f8e3fa47f287b10eda1e5439b830118b62da45fa86950d1e05ec8db8c07233e1ba415380ab04c6052c079826b0ba61754089876703520a5432986b30ac6272440f41a98632055414981a90dc6033c256812508e21294375868f18c14d4e3e293518eda048a9a7ce75019e3a9a9a2c79710b14bf634791e68417082c37451b78f860c9c8db8b6887970f2c66d483b8bea17bc97e47338e6620ea9a1c429021e1ffa0e8c1d126014d062478466a5eb4bd4233532f8c02036298cc3dd0bda165a974c0ad1d4d33e69478cf91ded47861cf83d0a2ff4ba423c812c83c70afc0f1504d8ef24c7a2cac2f91bc6165498c4bc589763fc25cdc6d5201649025b6d00b0dc1078e99781e28c271b8c32986b283c741348bf915b0796033412e8613214a1f143b682cb2682202c0f18bc5251a33a2309c71f0e42078e5fa915b214a1f143b681e3095a4d120f1c30122b642943e2879d0eda1f0c165831903c6184c5cd808f251a47849a18c608c27456c06686130281078e18c8b39011e06fc94681e326862db2309c7a102f6378c0528612a68716649a1517fa09a337406682cb04be4d3c8bf534199e22dd49a08567032e15347b7517fa2fe33629a0cc6b26823cc29a7c0cd0596097c39083550f921e543e2876d0f861ec43d0915b07960c04165831716d22fd462d904f02f6159c0d681ab02aa4d3c092849b094a33243398295089a098c217919f0d2633429a7c085019e07ec0de8210a69b07142e58216a6970bac10153498bce403a9a3c70520a94d16664928d176d4d0e33986e2a09b0334826814121e233729a0cb7502f63022826c3cb20994cf62ae86b2a09b413466e5059894a0492309c21905b6171c34192c687970334989861305960f2c36586e50e36033496743cb8c260c0c19383510f8a1b2c372871b0796416411c932ca3ab0d0c0a043cb86060c9c1a887c30f8a3fcc15f91d50f620b2c1e58b6918b641645fa817b0d1e0c5c85c82a31992098c99dc295265741c422743cb85960c0c19383510f861f147f982bf23aa2da420b8fe5064e0c0c2538c5b17ea1b442cc90b90d1e332437482db089e171c052863107960ff28dbc68f05b5184e066861305961b2c3908f67265e097a660c03f0895184e82c82cb0c26072411c8cdd0bd646dc1a2933b1dbd184e06686cb04fa184c15f82cb0606456c1a687c90f2a4cf46058cc118da2ddc032817b26554cf6066933d02814cfe2b586b6a67b0afc1658de322b6029462d85e7258e1a0c181834d0f862da416d8bf4a67742d48145339873e0ff299bc45308d50e9e1d3846aa66b09c48d7533382a64bfa998c5e9014541ae8fb906b24d94cbe0669312a65b3fcc3b684a720721b44042859922a54cae2b581aca5f71b240e682f8a5d33fa43d092fb0ed1301e25e92e8964f2c9c6035329a22e4002807c4cb0e011df6807877ca61303149845327821e12ec992c34d26373fac09542db8f621e840bd931a84170b6c10582a2818f0cbc09640c3818e030a991c11d04e2400a98ec4a7061e4c74091532187ea0fac1e7531f815a0cbc95b51bb832a46ea98ed0211ff54c6e8cf82db04214c6606081d4a61f475c9878508a62f080c31281faa62b129c7ee5041a08216a2989d28b02814c463e28354a61f15c431a530da292113a985c323064a2b2a593c0ad164d4c2606080249043208402d8de2a60f4abc5e0530586820ada92ac37924a919461398650a60716945db530187ba165a97fc27100494bf618b9003203209cc28446138c26321297dc211053204a2968c65305294b0634f92c08c27337461892d10c26416297cc64b0d554bde3b69038a5eb123c1fc52f381920502977c2cb04ad4bb62aa86aaa57f00fc1eb5285864a0c84573515b86464bb2832c79706a941661aa87c513331db49578bb68c270c5c95f899520ca16bc4cc861303e6189c31286210996435c38082e907aa0f5c14a83a1102d26662da85af132a26646c4841722b6187c82c91d9059631245f18b5702f64bcc1ea839f1a1e325c3498f2ea3b3179c265834123b21c0a82cc5e709960d1482c8e93250a4bba979cc4917c62d5c88d92d582f63c9a8adc5e7082e132c82a87010c722f8c1a085770ade31240cb92d716ad41968ad92bf132a266420b85e70c6a15c42b7814109960c5c362811b068e4b2c38182f10396073428486450c9644e4062829501ee419295fd2d5257d4bc61c983d6a5df40a406390b4a5db0c845ea5059868a4162975c27305f14afe95f915b8bce456c0a052e9815a04b2973c3830cea14ca972c4f109da1aaa8adc41709960c5c362811b068e43c48ad87030c560afc1ea839f07421aac87092e184e60a5296ed2a505291e1e4188786a57f179c96e92bf0ae215bc31484cb24c64b840a052e385f240640e68508a5c3132c18b86c502360d1c80c92cb0e060bc40e581cd0a1244e43228317018a10e48328294a4c70de493152cb862e4b2a96fc16b03fd4b7620b8636a2b70c5c145915aa5b700fc1c952d989961bea96bc17b1e614b562cc92a8a5a31c8496852d380fe0752968d05505964b3e12f8f66a2ff2da462d8bf50ace05ec7b7917f1e61))) (q (q (ReplayFast.packedGroup 6 0x3f9493691f7014a46fa39dc73b06a950c60ed87689333327c0668999028146fe2e3823093334a2c4cc50c7865a099425e924f232a431c43580a5037a1ed48df8226a85319143534c9f859a2da259cc59923fd26660668c9f133250a459c4999993e03344cc8140a17f0d0485f4999815630c44cc82cd1681196632c866109d545ee2a585089333327c4cc94310e120cec26587010b8e50dc8bd832f161950de0568b0ca86333740df8c9f277e50c43bc8c07059a2aa264fcc9f176d50d60558b8d060e38aca19c32306a61f0c3e28fe50eda473c2388124993f2fd464f8cf9815630c264fcc9f133233e4997c70521e145ee0df943122f533e609a9433286d327e64f81350156023ca1a8c1d18762f2c19181bf1bc633e494780a50f861f243d0875b265e085aa1acbf5026a50dc1918329286a2d5aa1bc1bf061650c43e2834d190950c6047876d286211d49114c9f826a02ac64f8c1d187630fc5e5830b06460d4c7ee87c308e23f948e74c9f826a2fd4a1981bf011e50dc911847108ea50c443487c5251e327aa1bd433037e0c143b5876d0f8a4a3c5ab8ca30d7e1da41329435858a312264fcc9f239e328aa19c3230662328a9e2d3c517aa0cb4605543186161db43ce82dd024209fe13f81dea85f063474a542d8f864a3a5a3c0cd24cd26664cc8b4728570334a14c2cd0281266666d813513321f141aa8c84a84f10cc218827a80ff088c03f54258d0646faa11c0f901fa1cc25a3cb3916ea129c911877510c602ac8088b46a84309d417c541f82ae0b5e73a86811e0908660e4886510d21de4835421584320b5c10a541d8a424df29e6c1572799506e26290eea49349247fe54198a46113aa0bcbe322b650561a694139ffe4042a08c307094a0404091540f8f8a36da94bc42f252d219618784a70eda3fcc432506b866641aa959c32b256550362768678a817215c3e74865a07221943685409850602142cc8769037a0802009c0130012026a8c9c4a72326461aa03c0a3043e378aa02c0ab171a4aac61d514d808245328dec10f09760a948de812aa01b0d348068286a8070c0c9e4d3c9069940ce8198288a80308040fe93ff807a05d29fec01d001e026a9c8c37b06ea1122998c705266133be677939118d933be347869319dd4fee0478ba4a7f34f443e153f785fe078282fc34320bd4b162f792c4a7eb100c1cf84249d573aac73c80cf1c7d4fce3849054a7e312f4199812aa7df0c6433984ad0dc549b6199926ca7db1e5c94753eb8a4219dc27c857a9dff3bfc11853e99cd61422366c3a507a907660ec86cc8bcb1a0c2f253e7873e4d76262935ca7cb171c052822aa3f347e411544f789fe13dc35553e38aae1aaa9f0cfe10dd94f7e0a8814f045145a60619168a7bb1ce430353db87ba1f722dec52b0b794bae2f885f70a1145a611581cf03220092735c6c725d538ae0478bb680ff01fc8b44e099c56382406780d31cd5485e0aa9216a7b3027c73a529d8aee4a729ebc2c9028146861ff83fd07ba46829eac9c7139600929e9c68308dd0e7602b839ca56b09bc95a53d19fca493a9e7c32706a5060e0c1818123b5082e1948fe50f62082c3b453cd811e4f2e0df81dea7933ffc7fd53c78aaa1a9a9e2c329066231b29b6c32f1fd21e84096821709624db29e1c709235a47ba22fc6930852043c22f53c18aae1a9a394c72900d94efe197833116554ed619d93b4a77b4b4c17c53bb892a02041ee916aa773149c2908630a76f1244241844aa76b1c349a4538b8a8e4e2a9d9c69308521ffe25d87fea74f072411981fca35b17b49d350598602416277fc453080502ae16480ab2765385670a8eff235a38ba70ace15034a069c77953b3859232129d8c6c322ba028c267854f16d94ebe3618317259607f424282930dc54bf619492fca75b38cc79881a11e094d3e18b828b269d385670a81a31c3d4eae1c99171007e07ea2a9c5530bf54ea626587010dfe17b496053a78be649029d2c3170ce216e436e53a38b8e47da9d0c68d23294e7e1879000a73b0e841fe539ba3ae4c0428453998d4e1a3c7bd53978bf208c29cac7210145437619984bd21ba47da9c9c0c904614e463468c649fcf0ccc7f3538f87ea11aa996c30f26593f5e18784a71fad4d3e0f682f89d3f4d3c7194e5b8d561bcc8d14e099c12396c06a8e9e9c57382470080d11c554e36856857b2717152438153898d1e46529c3c39f270b13141fc535785e207ea714d3571c514e0e26292f4a703147c29092dca6ff08946f1537d8af642b42a486fca6f710ec24c537989760ccc34a810f21b94dde1979366a6eb0cc48d35373a61209c417c5371839a4c029b7c4cd261204c29b6c5c70e013f9e0e48227205202942e38fe724d94dae8dc92050df94da67368e2d019e3a829b3c5d1180e3f9e7f391f690770d1441d53658972473a9b1c23903920f2e1a183caa6c313141a086a120b94d7e1a09348a6b346e49ac535d90b6119a9add20520a611aa9acd053032a0ff29abce1d034639529aac4cf068e20828f3d31723ab0bc414a51b786061b3a85fc6a10e0541762f387028ac7072418c85b704721b8c14981fc83c71f0c1aa40ab8156078c19382bf214a1f0c3e28fe50eda316c34786eb08e2488c5db43cb8bd641720d4c683249d02ae0f182bf01560d5466c87c31fca06a462d868f249e) (ReplayFast.packedGroup 6 0x67c82a936b13262c9e6cf91f5164d264e06b83eb07ea0f544c980651c59264e0558cbf1852408c5f547af84460b0c06b80630676067c82a936b27591e7e292937c8447035c0cf8063019a0d94111825e802b006c00a80ca8d03356400f80ca8447501c0a0411581ae04540558223033e0b3a111c115019a0504031834122ba378c15980630146045406680d7033e0984055943f07ea088c70a86811c561e6e7348e01034a39ba111c58121f64df208ac0630676045418a80ab01ae067c8f682c304461dc470a905526d51dc619d831526fa148416bc51f0db9088e03180cd01ae067c82a825a822b033416b814101560b5c3b88115059e0b5c055831d00c60d1c051915d0236088a08ac0ab05ae1dc416782d701560c7403183470146457408d81148ee3067c06b476f8c9a09ea2cac32b23790b5e05582d701ae04d4031833b0b2a2f0c594830720aa30249e681bf015a4db43cd459581ae067c2ca836500c60cec32f85671ef250747b7459581ae067c0558cf118762f0498393fb061e023c3b8876f0cbe1e7c3d791e884471b1415682f90446378a16bd4051879045636282ad0b290446988940a80c7337467c82d7019a050494590ab05ae02ac03182cf19b2321419382fd06a61f0c3e28fe50eda2fd49b2811480c742ac16b80ab19b20b3c06b82d7019a42ac12f8e3300ca018c19f91391dce0a5c0938c851d960c9c17e835301e21f0c3e281111fca3fcc86f87df206617449b28f77072e264a9ecc1a51e610b5e16b813527b20cdc11a82c328a14f6609a8cd927b22c32a19c307218d4f669bb8bf4980f0ea42354b7f8662301a16bc0ab27b20b5c61d8b8d05fe0d2c05580cd0282023ca19928b17950b5e85593d9015603341a5826105ae035c0a08b7f02ae3c1470991f485af2f0416b93fb96e6055c5e042d7811e0b5a5bfd43525162dfa983d30719e14f6605593fb27b23072a0fc65d186d4f6605580cd171a023c1b293d8a7f742ac05580cd01ae4fec8558bb701ae055c055808f06ca0b5a9fdc261174a4feca0f51eda2fa47b436e546b9cc239941428e70a88b09942af50ab833e42aaa13c20f1e61505e17e8288a82b131494c5413853e04aaa04c2fd05fe2e32030c3ab00c14fd617e8352a7630c0c36853118612082a981c4350931491e21b80f705e61262857c555215d485e34186b4a0bf0cac1998c6c993f06fc18282dc850313149fa929a83c31e7416e828103c1191e323867e9333336c9818cd881af2da464f80cd01ae050208cc265064236dc92382a281af266408c80d7039208cc82f4feb9fd636da889c31b05f142ae08c905501af2da40558c31193e266406b831b190a336c806d01d262140060b281fe90bb14b433e40d7993e03340a0885d01ae04644cc80ab18622fd4800811b0d8a0d1c80c84cf060202ac19183530f8a1db4a2289cb095a0b149aa8c5b2156403432986e3089a16c42dc8431284e142417c938b03da06ea806c3530f8e1cdc80692170d6540068008bf4a0674044604500186460c041a98cdb0d7a1f147f9876d0f8640e48008ffb28124a9a4c9c3f51e9d1e2e29585ba8abf0c1c2af40d7993e033406b81408abf40cca0842a5803a005c06541e98b9e157c30540d7815630c408c84cf068e046c152899904921b14055830710ba0b148ad8cd918b60d3413287c30f8a1ec43b68bf5288a27244e284ad132e378c05290ab054606040dc81b501ae1b8c22681e9284e0be206bc307069a1f1c39b87c90eb61f143d687c304ca075c32986d30512403435980f901fa15942b08993213e035c3c590e9222542ae341869321de33426fac5b10b724b024cbc3470d8a046c80c93b1208d264e0eb8085010e080c39781bd0f161da40ad880d1be9217664f8c84854b327c0668141015630c466d8999193e0b141248721060e046464f899903ae4574341941728d640e48008087011603e4a098329282a09941838993132e197c808885710ba1ec43d7873705460a9414386b300aa42ac4065413a8262f5483d8c48a76316c49d84ce78cc6339a811c30f0d7a0cec18986c528d640e40428d890cbe404442b885d0f5e316c19482650ed206f4811546b8eea218c80854698b3207fa8c1c3292305519e2658509258217cc38154658d4243ba88bc307222d518e43287c4a8c3193c21b827a823304645b44219846a0cdc1898218a8bf0c046db945d8d1e4fe208cc2cd023241b2a2dc233031a0cf47f3512588fa4492a2cc233031a0cf481453e1864e4f82a2bce331cea03547ad5443a8861bb208cd28b02315156363827905f1514e00d800d013551461838b0d218e316aa26cfe91fca41aa08ccb69023233729dfc2fd279d04665fa811901564efca288c071fd21f0c166944d180e3fa43e18307279e3212a28c119161951368528c1ca78b1a0ca0d411996d204d41628cdd0156321461893c502322fd2105c2652879046635f82fd06a61f0c62d82650415045619f811b2822334466484cd2899000e08c80030229513e1cf83d4a89b425ca25c6c3095a10bc42a8466a01b099480654498eda5042810d41120421462a23c2fd06a61f143b69445a8223322a21c30f1fc1510632d881ea87f0fac89c5033820240caa1ec6bf04171a3c105543b8b321822863c68f218d3ff63498ffca8731a3c8e9543786420c9c63651bf9fd2)) (q (ReplayFast.packedGroup 6 0xfbc1cf88550c961c0c16f82eb07ae14a41c993ab001a170c27f843a833301c42f3841f0e0a06647854f1585d20b7c14a4f0ba0ea02dc05d84d1095e132c93186c501be362478587da9e23010c82880249e17152c42188550afe10dc27a8525008600920ccc0710bce107c0cc8ef581be1f6a0ccd0f500e202fc05d856f03320ebc30f85e7019a1f8637285fd0e65192e2f384cb0c963c92399cf611ebe3c9c7a48e2d0b0a1504017804b0e9201a2038c70d00e2378c84045d79dea114a038c07107d218a4311862f0bce17f437285d7218200fc1cc45d78dca09f43f0815f9cda3d847af8efd1eba00cc29b85850a2e07742eb873302bd1f868b883999ec23d247718f5f1eba3d3429b858500ae0ecc1cc87e10bad3c1e0878ed08eef1ddc095407180e213443868de302813bd69b088449da312dc915812a80e31c3426880710281388e0478a14851f0a3c9644b158d8a09bc8984821972a48e452f478386aa1f143e58ff30f822c540f3c4b309a901c6410862b0c4a1c14386934f0596501c2f384cb01920d1c93186c504ae0794038838d071614b49e640718d8a132c2f3834701924b1c37285fd057e46ec93180c904ae079408d831720320fe42478fd508ce4b940389051261101c612b8317203209f4013804303ce09cc87285090a6a385c7118ed10a2205743c1878d106a209c2b68eeb1f4201c47cf4eeb881228a2768cf0f1e2a3c1c77a8f0b0a1e0162711cf9d1e22391c7688f871dd63eca70bd3731c2e068c0d38e229c2f385c0d28ef4a6e73c4472381a11e71079608d8317203207940b49372a80f032416585e709960fe424792c704ae0f3c15f94070c8a14b433b5407a2e24f341c9846725c94f3618b803f25b94d3e2f392c70e0a132c362855507de031408d84d1095e21549ee864b075a3c9615f8f24a61f179c265936106820eb434f8702a0c70bc4171829491af0c5c831487791aa21dc46b8fdd11b94bd63b690af86020492763d0fb0fb33c9c7b18e2d1e923b1c77e81a10fb12086386908109a21c1425784cb0bce498c362811b068e4b1c97a83172032208434e869727ba475c7ea86350a12418e2928521232120861a386c502364bd418b9019261e132c15f80c90bce4b1c2688705095e498c27b92e5215e0d1c362811b10424b1c97282cb20c618d49a793cca80b19748f853fb8642492a9e6d0ab1c2a2d7a97ad30f09960afc2f392c70236134438284af0d8a4f3497a93dd88c221529e6c347258e13dc97285c30c6a4e2c9a0c2cb0afd4c3e2f392c7068e046c15f84cb24c61b142689341062e40649e6839f0d3a1a5c7ea930ea79b0d1c362811b062e40642f392c70e0a12bc265926309ee4b9485783170bce4b1c1a384cb279a1aac9c59032a79b09cc32283d122e20a52857c3ef215d4d062f384cb279a0e7c9a09386a79b0afc2f392c70236134438284af0d8a13dc97285c30c6a15bc355864b10aa027c3edcf4d1ec23d4473687db1c594dfe2929062a6fb127c588536d893e46da9b5c42f0fba0f8c2335365a0e20a4c2275311893e3222976c7031cd64bb2983c40919654bfe80c92a7a5fe0be2924cea121f63b1c7b08e2d1e4e3d440158186a45b3ffc1aa51ed896e135a8f4c20f1ec1472624083f8a37b0c0c8e451b58ad61ae28cfd25719f20cbc1958bcca1f73d4471683bf1e91432685c83030eb9431e7ff928ea18b3d7c73681dd1df942ae7ae8e2d07763d32835c4b71fe12c5658a90b9164540ce79283ef07a9408e19792569ef30c8c83d928f15793cc62048be89e4b105c9c392ed07f13c16194919e9dd70efc3ec4ecb90361cf41aa4e2b893e12746664d9f864a04b40f1cfe903c535665a58b55154212ec195922c99f312dc192922c99e3123c2014ce7a66a4c2261dc7c109b12f0617f830314792ce65ad830d16692c9e7f28fe9039208dc19e906a85430cbc15047b7864e3f848d347b3895a132c77586db208e424416f85f30e011e96193832516550b5e16b9055059a132c83385ed0be604ec0318a2b1492295c19d86ff0d06419c2e382c314ca0994194817b233e1ecc3db876d1fe61e9410981bf14760c4c44a889328222a2c42f9011152521b69ee886c85af04ec16b4a91890a2ce40734a1982ae3c124c9c3a908dd217e25690910dbd0b5e166813500c6286452b8307152a0b5c1618a6513260cdc86342d780c62a5450c84bd14562a4452b82c314ca2c9c11a8a3b02ae217c549831523da1a3c2b38f25236a3c7c32982d71add217e52b8a2b10be28ea593c06314ae2a5425e8333149229948628a2a9327018c5488a951492174451585671eee3dbc856854721911bbe187876d1fe640e4953808528d1157e331855e85433fa43d8876902520824150432d8ba212f4132832d0d7e327c0df88690ef21bba3d7c42f25311e8e0c680bf044d1bbe3d186ef2826084a155c2f90556089a3b8c52f0cf11a061c7844e8447088c6738c3c8447197ca0f4175854a1a04284411587d63d6a06bc3212491018e06681150282035c0cf822300c6028c1a3937f033e3cc49d68e330f3e06947b7411580c61ebc06b819f04460454189833b026a1dc416180ab0d8a4154265936b0dfe385459380cd002a1dbc6c482f9213607b400481750db91ebe031833b01ae067c3d7879f00c6132c8338223022a0cec09a82c301ae) (q (ReplayFast.packedGroup 6 0x123c1ec83fd1a1e0f74931844b089a194c33a866d071e003c28485550e060c7c2508e170e922d421ccc4cb07fe120424783dd07fa343c9ce839f02660f6497384cb24c61134336850909420afc87087330e050a46959898c83df179c265815f083e016c1ff8481091e0ff403881ef052218d4225911f01dd0a462a583990afd07be382807102be016c2f384cb083e0ffc1ef83dd0902123c1fe9263273a0e8c3258635249a170c14886c50bce132c20f83ff092e0ff41d1939d091e1204099839f0c9618d41ee924d0b8645d493185d7062e1284077844d03de19b4976939b0e670c7c70b88a311ca3c1c46d464ba1ea112a223c81b0e7a0d54578405b82be038c38285e702be107c265882b07f201c4223848f0902125c7ea8733017e016c05e92630c6a49342e185d70c6a166432587050942029438691a31c2e467c6ac8a9f27f62ab2415c15f01c6057c386841f0bce111c39980bb261e02fc02d80bd014a1f6e25081988e67111c2f3815f083e02dc26580710c56187c39983f9091e12041cc864b0afe4e2c16f82eb03fa1f6c3f0ccc101411cce2a590f50afe19d4227444782be107c22383d50bce057c20f84470c563bd2148c14d052219b48eb44478742057c05b80bb0996179c20f926300e21b1439983d707060e143f086251b12111c38280df1056170c2818b39a66a0092415c31723ce0a463128d890d8a053491591d705d21bd485e428b852241e414591ae8fc3179c20f80e30c69111e223844510a91cce0af861f0c56179c20f80bf00b603342fe87328f070c049294733a1ea0ebc372873282bf1c34268815f0281192e838844a8ab719b485e444985d242f202dc05b21c90f668a4844a8733120424786750a461122146c00b0012032a0afc15f1bc50756937923082bf075431786290c4601c42f392c707d2105c26586e50bfa0a34838827d23460afc972910702bd0a362f386e50bfa0e620eacde30bce132c386870500e207541468fd50c96031406490e524c64b1c341834702361b1499a855b20e20f6418b901926de00fc98b82f1052a194c70b87831dd6450a3c1d1f116c50f6612b83d90a5218d22adc3f90902123c22543d984ae4862146c5e70c96031406490e50996498c963834702361b142aa855b075a1a5c9b2828d088e0f649388ce687b3003c1c4803f0a120f642d793cc87b3095c148cf5d1cda38b477e8f271ea23d84025882a851b4cd408d844f0cea0a3414883d92032027c021936e8c97132c1a3938b0afe19d4a0c41d583aa01c22ebc31722610f6618b92e283ab132c2f39263258e0afc0ea83d720660e142838ce683ab179c265856f03aa0fe472d848f09020aa6336844c83ab0e7c87a90e1089d06668cf8f5d1e4e3d4471683c31e4901c616585e7099601c420f819907fe0f741ef87e10486093c0ea862b0c4a192c1fe85d7092e123c1ec87050e1a17f415f9283072a132c06680e905511d2618091bd0cf62c42154c2a91c2e2d44715830106aa19ec3e28aa724122ab2154c6c50dca45c4147831f0dea11a47158b3d0e922ce43c18c4716aa1abc79c8f871c8e0efc15447e18332192c2f38071083e0ff42eb84cb07fe0f7c07787e10c6a41cc6828e1724911f8630f90750a9615fc292852111ae02840138ec68c97179c038841f0332192c1298577232203ba325c5e700e2107c0cc83fd073e0e8c1ca84cb0e0a1c343258e930e064b1c87283410fc218ac1278b4a967b0b4c1808f11096e3b4426a880f1fd21fec3de8b3d17460c3464d4b3d88ae2cf25aac7831e2212dc26a880f10223fa47f986cf189a4acc64d4b4b87ae45c470b8b3996960c0459c4b4b9c561e0c6238b550d262d2a3f0c071083e066407785e70fc2464631a8f0b07ad1f86038841f0332179c265864b07fa0e8c74990e5075e033430f90f50fc11f6618087738ee60d4a325c0710bce107c0cc83fd09960ffc1ef83dd092e1c1438686f50c9618ac121824f0fb1311e71587831e2212dc26a880f1fd21fec6418b3d88b64acc2148c468fb307541d190e50d060e7c26583d722e20afc97682fb026638ac70b87831e222cf45aa8b53169612dc19793428f0719ec3c1464b8dea01c420f819901de179c1fe839f07464e741d784cb07fe0f7c24b9263057e47e48dd86ab04e619143258295062e0284013803f0fb1066616581988e9339e47cf8fa11e6a3e7471f85850a82069402580290e92019a8a1cf911f3a0eec71f50e5899646ec8a183410e05066603880e30331156e362930f0ab5412e18b91909e232bd4570869315f65014579464b8a0e00f40508025062e07aca2a455b90aa15549ee92f8833301c420f85e7033218d432590731b1202dc05d80bf017a132c93187050e1a037c87283f91faa123c78885c3062e44c48dd855a9e2313d42958f108ab7179c038841f09961c3438280bd017e02ec05b81990c96037c87283f9091e3f5431a8d8924c61b142e18317209613e427e855b0cee1bd491591d503f548ae18b81ed02d24a9a825c3171b121c1482582eb0dea07ec0a691d705261942825c3170d8a1c0c80c904b23ae09cc73581ed052944c6362834120324762872c5e70c6a41cc05285d7261e38ac8cf8f5d1e4e38b487d8f25834a2a8a325c071033213443254f0b8a524b6a325c41f0e0a12bc1ea85e70c6a362438284cb0d8a) (ReplayFast.packedGroup 6 0x4d404d4c9d988e169a04dc2f309a2016c38d85b700e2133418b809b08060ff4240862f1e720a4c0fe82eb2271315e8c28c568b4f38d464e8e4681370bcc268805b0e3616dc04d80710b4e18bc314928b10ee0c5c165913905d607f48b885d68b4f0bcc08d84cd09a23d5c02d871b00e20ffc1ee85b709023ce477582490c56026c2b1887705261b2c0eb85fd0b4d3bae2db83170c6a15c42a58b9a813701c426682f300b6134420b939d07fe120424a83dd07be04d418b84cd02361c6c2db843b07e6026c7754e2b89da0eb2179c071099a0bcc898805b09a238aa898d3ef0ce6188c30883ff2257123c240844c8797105c266871b27de19cc256861107fe123c22642f380e20f2c30882f30c460ff4312861f251621dc16588a285e71844266862307fe0f7492a861f273a0f5c29485c30da60bca872c3d705e70c641799171001e4b8492150c38616048a828c4b50dd540ce250864a9e730c643714f25a32e21ba788d19b09ad3566180835322561f12673d1b1101d2cfe25a91d290ef4264829443b863221da1e5c36925164bbc16584d100e20da402d871b079617742f186190c2a4a2c21d88a3057e46e221dc36909a23d5c18c84cd023644e41ea83d705d20fb41cf9149052a1b543358b9b0932008421d43cb86d20b2c1e5487797361b8a1e5d28b00e2016c1e584170c52134438d809f10ee343c9b490ab14f121de43b86710716175a472c4b5064e423243bc31922720ba414a91490bad0f2e268805b0e360c647ab8071099a128408d83ff07fa18d424083dd0a961b8c5cd829302a2053c1e5808d10ed228e7a88e2d1eba3c9c0d288e48baf08ac7b08e2d1e923d747508f270782083c0d28b3e88df3b2c26c407180e201fe2688d5880e304d4268805b00e21844237836900fd15c60a68ce6825f0dd418b917103fa430c17585d680ff13440a0812f023601fc18b807107ee186c2ee85e307ea186430a861100b6134438d8f57275e40641ea8b9b209645c482581eb114501fe268836900fe0502145cd09034a359a03fc12f02360da4038807f0bc60fd402d84d10e363d5c18c828b1cd61284353846b0ae13c1e193882e953f2a7c91f8aae9deb122c24a83f8974f0c3c5d34eeb829a054498b4ec79a9638ae09a871a80e313440388d5986d205022adc2730ab520ae1e08f808517046c95a407180e2016c268836910560a2c38d8d4b8b6e4fba415c3690c4611be9f7871a85170da406280c1019201c402d84d105960afc38d8257032a4fbc339861f089e027c14541e589420d5a0afc37b0a0a13ec237407186d213440a084d102be016c38d85b710561334097862f24c63d5c0f28239049218ac36581d700e217f415f81950b4f385c5af8eeb1f3a3c3c7d08e3f1f3e142c016880d0b0a1e1c2d3482b89a220ac0a0446f8d4e11ba415c82b09a2057c064805b0e3616dc03882cb057e06546a5863507d2136440d873d1ab1311e6238f87076a3e526acce2d1e4e42ac7ae8355034a2d3a6a5c6291ea120ae02d8071057e20aa673c15103f933066238e35193b0ecc71d4c4787760f047be4ba9893a32025aac49d17e12d2e18193ce967b10dc8284a6d86464a3a3a3c7470225075617f93ce82bf0b2c038815f07d218a4317840500b62cf438884a1014a136440d873d14da136440a875b03aa036c1ab8065175529b61aa90ab14d92cf62688b3c82bf2d2c38884d102be2d2c38883190d8601c42688b550c6a16b48398d89013e050426680c901820314097926325a60a3c02192fe96ab41d404f88a29697134402d8b3d85921c6a472ceeb16bd236e839863491473d4487d8e2d1cda035453c482b91462984544882b14fd228e2048c51195632d4415c49d247d1d261aa84b522691d1629183908e670c9c8de4675a07a1b3a2b8c571247e12d462283270c970c0484a45718ae229dc64e9239175115c61aa87cb0f8213542598cd68adf488c55f4071859601c2188c041279901c620b807107aa0c4420b80710ae20e4c1e8431180e2105c1ea831102d20c5c268805b00e2105c138862b0c3e15bc0fe81cd0c950c46038841707aa134402d8071082e09c430f856f0ae20c440e8864b87e60da438d4311801e0044138828d023613341fc8fd50a1209cc1f9871b06220ce49dd43f3801e00441ccc31924821b8a138c47d2391057e979825680e301c43158625074201741bb841700b613440af41ef896a47ca0afc36b02821c6c7ab811b025e032406083192032095c0f2815f25fe4ccc0e692410529057e18c901907ae0c6401f93cd040607349204071859207bc20b805b09a21c6c03886350b664bc2038c4d100b61c6c7ab8417075e17f42ae861f21ea0afc229805d2182362418c837709a2050409780c120324ccc01280f708fe1b8c329829300e2057c046cefd1e4e0684716407188a609c4038808d1cd907be164839f07e60fbc20b805b09a21c6c18c83990c6a16dc36b86d31b1207bc95682948733134402d871b0742105c1d785fd0c3e0ddc2688141025e0e642ebc00f02d24ebc0e6924120950e66013809f04e33d447368ee31c5a03543a241ef84e207ba179c5b3072507be179827326f5057e5178a23230a462435c40719e4e3bf47a48e2d0342352a02dc2cb00e21c14386815f00b607bc312862b0bce107c2658243049e0e6494183ff0902))))) (q (q (q (ReplayFast.packedGroup 6 0x33da67dcd39034a33ea145c395092a122c939409d872a12542458d3700a700f40f8809d07f500d62fe89d102e6479c6f58395216606d424a848b00a600d48f8828b1bee35d428a806f80de0dfa145c48b092a06d41ca8deb13a247c40b990ed208a209c0b9850f0a7242cc69340358bfa00d40da861b1b1a34ec112828a9b530694684405393a218440f98d96806b014c06880348f171b24361878a82e737ac1ca86c90d8636ac6d2852502e647a46d341739b5636946f58d9d072a1b2424a848b0d8a05cc2fe86011b52360c2a385fb043e0fea0b9c17313a30e546f58ef482e716646d58da50a4a06d436482f70d8e0b9c0a685470a1200440b991eb0402185c4e851eb836a36ac6d2852523d543961ca849521c936ae8f38dab1b5a475468581a51ad107ce36486c30a5607ca8f8c22507f547ae8a38d82a3d316ec3078ef4a3cf37ac1ca90b3036a0f445af51918a5e46428eac6c70d8a155c15986a69a4f349c2b64deb9bd6362c3178df29bd737cc38bc6c30d8a1c5a2a9c6af1bd5087636486c5043a154a693cd27034a36028ddc36b0e39464636386c3276e19da859c3af237641c48c84db5a16634441dd8db49b47368c6dd83b11b9146ee8dd83af23a937ae3b88dea9b571abc3b88daaa3ab41c46d151c98b0a17fc2d451bba376376c8e2c14d0a4a45ea8ddc3c11a294276017909c87971b243638377079546c636386c50aae1a928cfc6c70d8a4f1a8cdcdc10d5e370a0dac1b51b151dc636386c305261dc20f9c1f30b85465e2728dc8a2f71b24363837722f5038601e81f1013b038404e45bd8c4e16f2035c02901aa01aa2dec6c90d8607cc2de497792ee1a344b251919a2a36ec1da8da2a31336443018d868e2f139438b4ba7862a2e9a89fc6010b0a07742d442a1864a0bf4132834d05421f0a471c327093e238a89cc49d250d44de2e8882ea26b0c9425b908ca1f70c342d2828e90771b1441d4de9896e127c6f448238f961f044114381805e14541c050f785264ffa85dc47d2345412e8258f9aa117393c7cd83b91f4d15162a28f9aa097393c1da8f8a8a8b3e2c1d88fa6873715141cd4f2786064ca2788c4b51e4a474a785c4b709ae3b749274ea1897e468a6b9c48709cd34fe54284091961339e25a8f1097b3101c2068a78974f1c4c36f4b9b89523fd25aec31702c24b7259cc31705e24b0a557c4a709a640f47fd4a9fa49a16ec36490f692bb159c35c48e38606422c94346d7909646da304c3030b4a471494745f18c121ce440a45e398761f2a2eec5f309960fe22ebc2fd0f6d117e19991a6888f0c1c09141d383a60ff20b8c33103dd05be0b78171001213b40cd443b8976117a1fbc3010bad0fce01b8d7283a317c40e843bda7be42ea1a4c4bd24510bd618291ea851f127c69f41eb870a2ce20ccc4b519ce13520afc32706460c845ec412f9c6a0ef472340b79d4202868f48f2680fb0c2c092407180e2107c02d84d100fa184430a85eb0bc6177430d82c905960afc38d8f5723720c649f780a10ae2066405e80bb016e0fd41fb834907aa4ebc17a8b9b08763bac23f812f02be43ec223412f85e204bc0f5904a825f04bc89f419989a20b2438d83190ae20afc16580ef02660d249d781eb2096490470b88e2814301f42f582cb057e46e430d861500e2107c05080a5017a0fd416484a107aa0afc1658198814301f4308805b0bd6186c2ee85e30c2a01c420f80ef02661344164871b226e0afc1a483f3010a0b2c8dc8f570b8e1284050811f051e38543ed84d50dae204497a8b5c8fb712d425b8aae8daf2a7c26a8edd23ed0fce18c8011001e00fc1f9803d2482121429993e88baf0c2c5d34447936225744db9379116d04be0b4804280ff44ac1fc407d80e2107c02d913500fa189412182bf09a21c6c7ab831901c604cc1fe912506920ddc79c86710cd601fc262929b2342125c80c407f894244c426a881b0e7a203c7f2835517ba320c9ba8c8a80fb0afc89a80710266016c268871b0fb60d2418c8f57083e0b2c03f84c5243a2cf49c1926307520e7c03e80b701be0fbc6c49019004a04bc31a90f50afe1494021412f8dae4c0c921407da7060ea42629263243a0c64892914101de4a6c234849707ba1a9c80c843b1cd6473403e407fa26a01c4099805b0fb601fc0529131094213548cf844680ff0b2c03884d100b644d438d87db083e0ff4892905300fe187c87a8f39052604ba0cac1e324d901fe03884d100b644d438d81950fb6107c1fe905306ee03bc16586350da63c2c03f85d68fb7107c05f82cb23f10656038813309a2016c89a871b0632107c9f78673095a113c30f9391089a44ac24384332282477c05280bb016e41e414a82cb057e4ccc0ca83850fb544d609d8070a26312d425b84b31649439624583faa04702b48114cf1898a100a451c84507f9031e05680c690ef122c24a83fe8eef13142334619890e33c2266c77709ad0f2e2ac850885e70c9494741d3a5360eb203fd39d21c901c6038807e825f38b47938efd0342492204dc1d30b2d01c6097809b0c360bcc18b86110ae217742f185eb0c321854266811b00e2016c26883691eae1c6c21d8b9b106e412c43b8161114504be04d861b05e618442f186190c2a01c402d84d107ae0da438d83cb025d3bae188838c9d8f14240e6939a81370bcc02d84d11d8e) (ReplayFast.packedGroup 6 0x1f5681f84d883330cc40cc47d1864e07ba30ec61d01451e2e208878b06ee0dd426b840507a11e2e0f389b089071a0c241477186ee0dd421183d08ebb199c20a850e8e2f12ac261870709cd1b4611a90348ccf10444d7462381da36222d3c8d3015a24ca177c2ef1e99164625f84668a8b008c44e4535866e40a226ec4ab099b12fc273441188220dd41bb84dd188e14d426645399e920ed47a644cd89e60dd41bb84dd099a311a29ac6292095137620884dd0a7218a429a453986ea0ddc825453586ee0dd42d344dd86ea0ddc6608e4709e6133627d83af0af1120e1bb837b228910461bb8375082238d471d83b11c7d10461bb83750a720ddc1ba8f81076a3e421e7c4b706561332011c02308220ddc1ba83cf090614d46b243cf86ee0dd46d18405079d120e1bb837906ea0dec241854509c2137424c44118b22008c20883b1077e0ddc71d44118b22104401183771f220ed471f45bd864a46f22c8c37508223e041bb83751efa008c1dc83751c6914e61df83b91ef9104620889ca892b0b2c33c4411892a26f4202841110221362208c375082114560a4814b05b91256202830f002213644088ff323190e060568ea886ff08e48a94023935e008c1c0851513c640841bf84948a2b145429c84e109c63e9a29cc515079e14e4260900a8a73371c29ac4e51bdd0f3e8cb8df287030e04011801086ff0ddc1ba85348047145426c837f06ea20441e785388023008c00c8011003e4f5229cc411137914c632e8aae86ff14541bf85310a721b2c1ba84af09b2104440845398a72154e61d88608a730c3c1ba837b1ff64634329845113790dfe29c84e509c20dfa29cc3751f0a36746cd84828a6326bc1bb83750a6214d620c83d08a631b2c279850506ea225424a80ab204219e422789e28a2b14544d740bd817a135228ac4050a1f0ddc1ba83d0892b2254055894a8907137c271900a817b12d425984b7096210141bb8379118e27e41fc83fb0bce02f44f8840d112110467f992ba881f179c1fc43cf8eda3fcc9cf843f1ff50e061ba837b22510dfe1ba8daf1b66137480542ef9eca116477142af855e4472149c58d0b2208b2145c4ed1aad019e0678066843714442b641f3861a169424f86d083e315ac2b28aaa83a7074c5b9856516c1074e2b3856b197906d62558ba681c3155440b409d815628aa01ac1b5013a00d4149914c813b00d42988483092211348b7406f861e1d7469e403988ce1aa201ac1b5006a101404e80391a1e017c037809d238a36340a6809d00720f2c29781b508a6364c15986af1b2900e601c8d83006a074c8598d15013a471401c8d8d0c0a4274822882703e100e60e9809d238a345401a90b300723694017851521461f543f580e10d861b14207841109a217f48dd8dfa81c302748e28d15006a034c06a8d4101c234da01ccd1503e635a40d2809d238a00d420290b3036a00e20f9c03503a6181468a90b3213a4114413926b1ae1074e04e91c5006a10141eb809d238a345401a8405216606d424a8b5f051607cc6fb81a51aee343c2ac805f10a6086c0e9428b813a471468a814d1b1a363c0d2852b0796359a0b9c601220501be4298053843621da01cc3d716bd00d60378dc900a600d485981b502e636646de836d0a2a14948c88d471b8200e43e8828b1b8a18a42bd428b8a6a151c2a4854d1b7e370c6b585850c7a051c40e417382e637248e2806f1bf618bc38b4173a38a3634037c06f013b00d46dd406f80de37241f38de680df372404e853700a617fc2c290b302e6209c41290450f1e20d48c8828b00de342c691803919f90a2e0da91051a1d01be8c89045216601bc4268d691af600e46a2406f80a614dc2c2806f028e06940258189052e4114029850b2166154c3b8919f1b5a37fc1b683810cae207a0f8d26b1acd05ce02990b30aa637b48ea8d7124d6345204ec0530bfe142c01a90b31b32343404e9045104e49ac6b591d50ee2466a04ed0b3036a0dfc69790f71b8200e46a3406f87d234e2029c0530b7a3782029cd8f0f16188c6cb40359bd600d40378d331b0e0e5424a848b00a501be6f591e702e600d40378dcd072a027414581f11b9e14e41b790b30a1e0dfc3eb8dd309061b0c2488d4908a210fc5d989b9199a167c32a87e8851707cc6c341f183ae05cc6f5803500de373428790b31b9e0a2c6e885850bfe07c4699904106fd07c601a8deb03e2361a145c0351bd601bc6e691e7072a06d424a848b0515027628790b3036a1254245852f1b0e07cc8a38dcf1a660dfc3ea8831013a075c8e48dd1051747c46b681a51a2102760da866680df37ac1ca8ef5006a37ac1ca806f0c2a3752037c6c90a8e125424586c50bf60fec10f8d86806b37ac1ca81b50d921254363848b0d8a05344e880350a4a151c284801122a201bc2fd83fb044a087c06482ef0d8a27747f388be80df185c30a8d96806b27440b98deb006a02746c6878b1bee1454859821d1aea4394070806f1a6d027601a8deb072a42cc04e83cf196102764e88035013a08743c591e70c0a35dc0d28d1c813b37ac67d89d0806b27446f581b5006a027468281f31a6e0a2c67b8d2a813b274404e861b1b1a274404e861b1bd633ee1ca849509160fec67bc1b5044a359c6d491e6813b00d44e891e71bd60e540da8495091618ec8f8809d051633ec0708d2d034a)) (q (ReplayFast.packedGroup 6 0xec0d880351a22341c68f8d030c0614440d180591a1a1dc402a8cfe8ee300d468181a30a76086c412878f03120a5c8cf8d2521c633fa286c6250b810f2e3ae8d190eba36346f983670d861b1438c875d1b1a37346f9803b036237e401a8d5b1aea0684029802d030e35041b380e30c4a37dc1e58249013e34dc06a81dd146d0f2e36186c5169e2d8c5b28a271696035497b87c480a71d74029421d993e1f120d8cd8b0d861b141b3861b0e31057601a85110a1a3582029cddb1a2a0f0c6e4403b9be600ec6c5861b043900ee3ae803b00a646246c6403b8eba00ec029c0531de900ee77a80351aa605146c88d8d0a6e14443b8814f0d860f2c0d8819f04363424413878d007600b40ae8d830a5a14a46c98d8f0c6a161466189b3288100ee01a8d530a2200ec81741b180be21142458491216a11a2029c1b100a51dc66c581b100a636d46e68d19077236f2029c0531a1d1d766f9875d0b0218ac6c5475d8372362a379c325060212843b9450f881a4232241c3a922111046008852b216d0dde6428cdd18620dd62eb8cd085032a742af8aa6817b10641eb4019a0ca5042008c0bd117e1bcc3ae8011094233e405282810032120c1ba4019803202f41bb8411116d0dde1bb837586ea1d7400886f3064e27e40f7437780321bcc3ae80110a1e26c41bb88910a8b102423743778a1e1d7400886f313f233e405283770a8a27c21bbc50f0eba00443798375017a33dc4fc84d510361cf44078fe512ee0a5c17991cf06ee240a287c68d06e9006605e875d0a1e006420c814086f7051428e803b23b50dde4918b2712c90dd6379875d0022128418088b5017a234c3ae80110de60ddc1ba83d1080a44d205ec6f3026e004425080bd16be26444ee83270f16206c39e90a4817b0ddc1bd84cf08ce04dc00884a10de602f440d873d25160c0442c891c8dfb1a348e946f380322612333c7c324a5169e206846e8a6b127c4f145059016352c38f450189424a1c844837889f7103426c44f3839208dc116440389861bea1bcc301279d006609d80188503199c1bb83790501006600c88848503132c2014023896a473a00cc0190d06199c1bb836905861bf42358976803f103419891368033007c16684fb00321dc200fc66700461b9c29a801f0eba140427d84f306f2141409a81750b4e0dac8f782810d49169e09a866700461b9c2d3853509f6140428284f30cce008c373817506ee0de43dd86f319e21a92379c66706ee0de437984028f773a9ca138f768dcf0cdc11a90288b4f007c3ae80110cce1eec49488a9081a128478586e7126514d600f802309f613cc29a8245046a15ec2d388d91252159c1b58fcc8b4f13ec27980230a6a08d433385010a0a04d40ba836b1d823f4c1078f468a6b008c333850109f613cc28281350a6a05d42d388cf1d49169e27d8501026a14142798667004614d40ba801f0eba00443dd8929115210342508f7b1d4a3c2c38485a6919f3cbc1078f74803f0da400f45458cce0ddc4d7401f8276008c09a89d1003e199c1bb837b0a8a421c05282c3119e28248ca877712ed1516011813513a2093428084fb09e614142a287bb02ea4ba446749d180461c4455782c913a127e63ae84a1002126de7929184935f107c1fe49a98e12419a488ce290342069c7a140238eba0044250813b004622123b8c2c30335008e09a875d002233042028771004624423b8c75d002212d466084050dca0b0c3b849119222234c25b92348ee3128426b880f10223f943b6923b0ee1008e01186670dcd008e09d8cc1080a1d7400881350045264625a84b313f1227682b87ce8047233c25b84a1004648cc44e496da89a41a237ec33b0df923c605f822a8ee324448c288f08dcf1c248f742af896a48e2110c221055d0bde17b8cfc8ccf199c3ae80108ccf171c4c8866709423c1c4c286671322171c5ec46678cce1b9c3b8896c8dcf26a4373850e9353221420489ae9323349c4b648b5882226da373c96d003e27742e3840517b225b42508405003e171c69589a9096a20bc26b8333101e22d47f288090dce264434184c9174d2f6609a8bd89a5725b420285c709423c1c693c01f13b9348e0ab8e649a17029404280ee9a0b0c0442c45f18b3217c426c497792ee1a3c34989f899fb00d40fe4cfb9f1a38e24b6c75d002233ec66084050b8e0fac67e814121322614212925d0aba0c0426c881510361ce439e860b1b6e25b267eccc1082210644d74cfb827633043ae8425059a13ec279857b24b928260118a0899ef12d425b88d29983104428789ae97b312844178333117d2e9e1bb837b08c9278e181909493af0bf47f592b287f7038c1fd492f894224ba05ec0bd09b124be1809134921b0c0c33d47bb804624ba207cbd91a7d007e4868705081e11f4905837700320de400f8ba6881f103c38287bb13c6411a3ddc6c50c4e36243dd490d8046275a44ec89d24762432623c05b269130ee382935e974f179c2018ba721e2032a5d3c41f081d2dce0d18eba919f008c467440f86ee0de4265840e96bf0ddc1bd87ea955f0c6c2db86dc95570c6c8cc49e385be4d223fcd4110ff2110a4e8c4f30a0a19e433e89cb895a26f638885b723fd26e62db929292973ffc92948c78ca6485a44ac5e70c6d21de32e91bc906b1c7c031483184ca1a4c2ca47eb8992119a3ebc4ad0895) (ReplayFast.packedGroup 6 0x157c25088c106a212b422687cb085e1f040f388c29a670994418855f111a2784476c4b709420d443ec87c30f9602147f487c1025a135c052840501dd2236256844d085e270243cc13d10f221ec43a82651062157c4468b9b11110a6619283211161076e01083510f8a3fcc0ed88ed2022242a0edc9d30d7a0d443e28ff30eda053c0a6806f207240440ed81dd126a0b7477982991db134be24f84d49a5b1acc1b0887d026634ae459814f001e053416282cb12b206ec49c82651062157c4c68987085e113c226915f2175008617e82ff11d9005e0078017004200749ea46b385961aca693c08f0241349624f91bc954f1b141a39018920348fc4d246b3858a03346c483610d6623d449c895904ca157c4c387890282265491d84a10ed61db43ba8fe51022218c8c29011134a26842678de32896079c4c6478992b224e427e84f50a0e04dc25488b31062263425f842f1736468c877844b0cf21a9c55387168d67053c0a682c50376067c69280cd001e007404c855d1202349c1aa87c50f8e1db439b8d2b1a5a10bc3c48905097e2e6c23486530d061aca3c4c14f029a023c7008e651cd23984731802d053e03c43c486b29a5b13d4283814d0cfa23f44a0808f28d534aea08928d11d92406066800f003a026427e85070d5624046934d29826e2302693c8ef011e39b2480c14f06aa1f0c7f48d271202023c7348e73053e398a693d2b3162a271a692c8f91a3f0d5468cc7c50eda48ea68ac4c70d4d3446878890e9a1b106c38b4d09868a053c0a892609a0f341c1a848518d6e214439e8db724a622c2683d1ab0d6d340e9fc837899ff0c342d28407051d33f674d8ea5053e3a421b0c35906c133de32f88ac99e3197c49e436186c20da46cb4cc591f2274c2d289cc998325bc2d2896a96cb39c40ee8f0086c30d845b24bef829e05347348e01034239925b2c15102a62d925eccbd9129e198c4f24bd98cbe19744a04ba782a2054c1898b659b120be24a6c94d0cbe27fa19cc339062a40625b1c50309ea05440a693fd0b76080a3d7c4bf0f5d2d7e190832312252d3e09b88d0962b04dc45d4aa789ea003c1e4838e953b13047514a27864a0c9c4684a0987ce11aa4fcc13f13010a46148895893e31db43e28782937304dc45648d5847226e22d6c6a11dbd165e04788d4891316b44f8870108fa122482382e30b2d27c616f82eb208e12042cb49e38a1a3a5a4eec69d125127462f487028a1319cc7fa422d845a142411349b3864a34c406349b1864a0c047f0475f8ebe036a033c0670dfd26be21b846893231a7434b81c0930b469c7ef837892ef12dc06349658606471a208c1c909e608dc1139017082207ea499c30126a60de2494c4c70df5248e255891d882a410a481cff320121b3a46cc4150e2d234e38383190dbd233e26184ab0dfe019c38048bf8cbe1b5a3fcc4a502021fe245bc5f30bda070201dc3bf0075062601681a1009649e40c448b58a9219340e048a980c6224a448c85b21b52216972910a805f00bc1df804b24b10716832922280cf153c823858d0389011e023802900cd217e1819252908f127426a483ba73e211c81c482989960f742f683fe904f18a42c046a58d562c5435241eb8a5a1b8a008c01103d520960088ec6873300441cc481f8022217a3d9c0110f651e2e0088df48ee70044a334771802245a23aec01125d51d1e00892c48def00448d646e18022468235dc011253d19d6008936e8bbf00449e1456d80224ea2061c011018514de00893088a23004441d450d80224b02285c01123b10ef600883bc8a13004485b448b8022475a1e5c0110bbd0e6e008924285a30044920429d8022473214dc0112365086e00886f683eb004484841c580221b820e0c0110a1100960088024836306dc9bf4059809203c43a3805882bb090c115406b893e12d40f784d505a219d202cc02d21f1014e25187328073122c3628491233e00e2026c5c52196112a01dd16103ea01aa002cdeb1be600d436283cb000a1444285815d1aa634d46ae400580b237cc01d81b100a60f2c3c58771000a012c14b8035009a07044128829214243a40e291671ac5071602580350d8a467c35484550736459c6aa41c18a761b0c362856d0bfa1c641b39188809b0f2c6f9803b0eba06c402980590f161dc4002853b006a1b0c362804d104e15b42fe868f0e322d941b381ba809b07140e083cb1be600ec0d8805300b21e2c3b880050a76051c026881e838b00ec02983cb00b21e2c3b886c50d1e26d20e0c03b079601643c586890ee10516854834e809b37cc01d875d0362014c1e580590f161dc4002829b053a00d435d86c30d8a1a3c6628b6503760d9c63f8303069e1f0c0268bb104662fbc0e28768809b07043b44005852e1e2c01a86c31aa235b46bc8d67028a144401686030ee614dc10d8005009a209c6b5878d233e20346be81d70d12207c2c2850d1aed1e2e01a81a5034e35423b8c0590796014c6f9803b036200d436186c50ee236446af8d7906ce14ec02581890f1e1c6441285fd04351dc602c83cb00a637cc01a86c30d8a14dc3c5804b03121dc43c78d531e1e20941b3860324d61c643128d5c8f170f2c02c8053007635b43b980491a991dce01a8d51005a14dc30190eb04351dc629b81890f1e209436186c5043617f43018d291b0d01661e580531be6))) (q (q (ReplayFast.packedGroup 6 0x242c1018599139a276448c84b51079232e00b831b019a05440a688ca921703349fe48cb8b6e4ff41014891838a259c31389fd01562524132899505fa24941a6943d0f85143e17e850e8c4f005c18d86c30c4e0cec38482cd20321ace54888e08c4f005c18d88510479005e066800f003a026400b4339896a48da152c4a5020224ca00bc0cd0d86140c27a86b3002e0dac18a833906ba406424291ff0b7e189c12082a519e9005e11e8017068e22443829348912308f406686b32516097211ec1c520d9005e44880170d661b0c08d8897047a0d0c452901905f626044ec84a111c9225e47c8981123212847ee48918d6607140668141019a4a2c12b4017838a005a359c6b3112e2fbc4704597873e2242225c32f116507160e289f8852312ac54e41c5838a0a4406693fd2352165c465823d026e033415288970896397a465c1c5052203349fe91a90b2e0d2c12b898d06aa1f0c0a78151026e232c16789d9067a46fc45d4597829e053435993ad0b2e39d2465c3191195241e19383231261232e25590470c4e410a0e2c0cd026e232c18d829127fa05440a681fb120e238411981c5054a12ac36f86c309ea141c18088bb1232112c4e684c113664d9c6a184bb13b2270438b82cb26d619f2483c8cb063605440a680cd27fa080c2cc81fb069604dc3618153033e039c12f82f9063e0d1448389d8919703341a5829127fa13f427a814f029a232c12e80211cea15ec70a8596919704dc148905513b20a4482a890a852304dc27287070e261c3c06684fd0a0e232c4ce89a511660ccc4608927249e465443780a50efe2504353829126ba0e7c4bd840b1f49250636184f5029e05440a9814d067a0ae41138d6f058a444446e831b1a020be2493c14f02a61a0c347894112b1232e38781370e0e289c4a188cb14020c0425e89b3120e249a4a1c7071286276458a93771231250e38389d90e0e04dc485ca27120f0c041a987c31fca241c3418fe5029e05444858943237e0cf44af4943829e054c4588941867a0ae2485c68f120f493c45d48fd9fbe4bf2477c9590652245219cc11b0d860ce2468c40d226d230648a887d133a22cc9b389a48efb1df444088a5881a27323bec881123225dc056877c86bf0b7c0a8814d221e091c1af88a5068222b609e871e914b140c27a85bb0da627ac1674899827227ea33fc14f06260dac1ae8d811afe406233bcecb24fd076e09c830117b219dc4a4894f128212849b6886110c6238c3e0873d12a6079c4238db7128612dc49a81db115919de09c867f0cee27ea33fcbd909ea141c33f889909420c044f29011111a4f2443088c1064e0c843e089e712c6079c0ed89de9133040476a4889a71e4b1a33bd02113c10b563298b9a853347f4273413982720b5415f82990cee2e6c32983012792274a33bc13905aa0afc14c830109ea141c33b889913ca129c1a887c51fe627ac47e8fdb1111226627a85070cee04e416a82bf053212944f588a512163f6c44c48a582720b5415f82992191222609e8888853304dc14c42d589ea141c33c8b9b17b20c0416a89e527920c9469442d5860222944a794110abe1db416a916c914b0c049e49021064a26e244bc08f11f104e64e988d102721c2c27e850721ae48349a4444b923222ec0568880838b0c941918137114d04e64778139038a0c9495485a5026e22920e2c4a70c1223e209cc8ef094e0c044f68907038a225c09c88cb064a12ec99293c900de043c4a682bf089523be253830102a2053447793c90fb201bc042859904060c5c67848ef894e0c04192813705320d543e28ff311de1b3a4f9d22d0fe127ae0a9814d2219226609e8898930b0c849f692ae91a327ac468832713ea26144f949f591a20c9c180890f2792197c15f8942921f0c9c4c248ef826e0afc67b48d1940a129c0a8814d11a2243c4fa876d1fe640e469e87cf010a1664477895293eb0c043e29253169d23462538301038a227c4fa87c524a604e446849f5894e3fcc3e782bf12a527ae1808153029a27ac50289f512e60c841aa93c90f861f14329865f1fd21db44a992b311a20a5418b890f255e04e444f49eb864e0de43e18fe5234e2702444c899231622224c6c4c32421252e3e18fe91fca24e2477c3170405232618192bd0d9d1b5e251865d0dad223624f830312961f3a43cd03d03cd125639e8b4a889733044774021804213d4283844b0929214608d8aa688970b1422588c910f2223401084fd21c22142461c10f276521461808299029e053409e81bb0aba263445888c30d2621424c6cd1513d626344b34d15860223b24c6c693021e3bba225c44b004124e693693e523ed112e27a814f001e141c0a682c5059619f40dd84ad085e112c8af890189fa141c8d18d1508d5232643c888d00420d8427a814f001e141c0a688b3058a0b2c09e8959127219f40dd8995106212b4250898d085e112c4648901098e457c8d1490192b213f42839399134923264ca895909fa13d446485790e0a2402464c4fd029e141c0a6857724a21c7c72d846a911b1acc4404021804221e635981331101076e19f814f02a6353a010cd2d0d660b14165829903b621e414c802106c2050446488ad129224d425b8351264a1f2c08787c1111a211c4a048c9853223244b384a106a21f143e5876d0f8250440f3888d12c523261328d331192) (ReplayFast.packedGroup 6 0x91400081871eea3d6478180371c610006007814f029a3bcc70f8f2d000209463c283f2830f003c0a6829f1dc23b647088ee5006f00dc0c34245801e053c7628ec9053e3b0a0edc13911261df443a41c5859a23820a9c2fd11c904e6007814d02a223840108139063607ec09e93fc8273238409f8139058a0b2c4d08789127a40844c3405b85960b1400788b112ce24d4446896f002e345443d403b96be23ba019c05b21e100be70c802f1e7e0684728402f834e068c712401d85da1234380400f803a140c27a824502a6076c07680e901c60d0c12882470476003c2df801d019a053c0a68033139a260447c891905fe0c8c1a987c30f4200bc7a2803b1e4100be0df85a30c02084c0e281dd1c3a00bc78441c59cce381c28d8e7680773af472b8e8b1f1e014401d400f801e13d41c781db072624bc122801d0686091c1ae85030b7e08ec12880e301da27344c089c711f2246419182ff06a607143e187cb13a63f943e084ad0046411c36d89d909420b7c17284cb0e02079c84189c107da4d72019ce7f1e1e3ac47c28fad00e614740ee803286bf38e467d8fab078239121a1c15311c1076e1b581da838b071430441db83b60d0c4c08139138d0d0e0ed824509a21c820edc01d0686076c38389c7026622ec4c084b706020d8c250909483b702fc0ed4343848a162438f4153803a038c0cf8245068600741b5815304b2076c456415386860074122836b084205440a9835f11221c842c4c13d003910860cf814f029a189c680435d89ea140c2df86c3198a37f21a1c4f5048a067c27e814d029e15ec0a1424586ba0d0c122436386460c94453435d8c560534122814f1c2d0d0e0a7814d1e7a3c640d08e4e848b007412988e0828724447148efb034a3c7a00ec01d028609044c08245003a050c1ae83030bd60d0c51383530f86053c0a888bb13b246fc19e895f1fca461a1a1c14f02a20d0c9c9424582860074120898d04890d764d489d2848b050406481db829e05441a293968287050c945801c8287050c268927a82eb13441a59312828700740ba836b262605d41b589a9028505d645489a90489050e09c8980803b050c0ba81db06c6050c4d4801d12b225cc4b7891312d641ec09c87c312ce3f94011401d83b6050c1ae89a90e3a22a400e825f06aa1f0c3e28fe51fe610848c2871d1152127c16587cf12a500760a181db134a00744ce887d122a0cc424f88d0884324ac502802313fd0d764d4814303b604e409b835c83b726a40ed8245827227e200ec363003a26a44d0892b12de091433f817b11d1076e1b2801d24f6214418b814304be0d8c4d484fd0a0e06e49ca87211bc645741fa83eb0d5624041ea908b03b625ea0bac01d135205d21b1c14306ca0b1412f417586c62d8a0a1c01d049a10840a18175049223740a7814d21e218ac70b4175803a0924126842111ba245443e81430a0613f427a8507029a05d445980ad0b1205ec4ac83410282130438587011d32185c5b94589849a053c74e870b028110860a1801d049a26a409c814110a20c5c4e983550f8a3fcc6788ffa8287276400e8143049a26020a1c9a913a626a409c8b4b0f8a3fcc3b687c31fca0c0c00e89070d7e17f40eb939f1ff634f4329851313d624f432d82830ed216242d4882d0286271c4398b3f129e14f440e41c5893e271a04cc4a90842139a00ec365038a26a412e850709ea140c27e8175001e00740a08099027222cc43e89a111ea245405692af011e397c3b5870b1fd22dfc4d241c5838a04d44c041c593520d2c12e8899038a241449290f1113d24964d48925113212841a5825d038a24147ee8d10924b22640e2834b04ba26a449590f111c624c2482c8e313a522664d481391132224c49293151209071626881c49103077478741c591020dac0e249e18cbe46f24efc40d21f5274680f845e93733fdc8c249af897e4a5a4d4c0171101265e0b293a6932b46e490286fa909703c402787228eab013c0398754835f09d4900405f80be06ba3c3c239202d145e24f865f10961f3a0adc51702b61e1c89f49638ad60194723494f864e12d4a214411867a072411381910d860c6c208829d023a5082208c31b0d860cf40e48d8920fa1042325c3250c952536180894b894219ea4a4c4c728c9250e17e8e8e82330bf408c4771867a1dc216dc32905b5230e19588c28dfb12d437e4941814a38223d1c33d0f4506be01a81ae899b12a4266492f89522472244c705091122d60a988b4924f13244d7490b868a274217bc4a9231d0b9e17382f683c30c140f04183828e060a476c6c316d90aae19e82aa91af1314a254771a7be1dc2370c4c50dc123568398eea904b1aec41248cf8a3e235a3d1c23b0f45035e17e80d68ee70d043b948cd8636265a2b6c3410ad9232e26389910dfd23062638067862a0cec38480671351229626c8edd08bd225e38388ce91231b0c889483d860205341a887c50dde226447688cc8e9f0d1417c46b39296494a019c0330e9e427a2a1d387091e436a28dc51d005d06262a1829f0a360622313c4fd09ea15ea225c265282d0d861808325096e24bc1a980d11fd90d76460844b122908f618d88d4838b225c4e34017838a03343618017063608f480c9269174e0dac12286b2847b08f41ae8360847b0c7c3138017063605440a6823d06860cfc44888cb114a)) (q (ReplayFast.packedGroup 6 0x376245dc81b0e7a1e0a450c897094222dc40089a68963225c25b84a109aa20543f3887508ba22dc1b7870902761c441b588a11406034425888bb1b09232e44b84a11be221d2460c52d071522ee1cf89b480cf132c03346f7916e276a22ec897096e128445d88c108ba20044c7445d912e128425b845d0dee231640089888def225c41688a70dee256a460c897096e22ec25088751be222dc38489f708ba22dc4f48975114e0aec4aa48bb938622ec44b84a110ea0b6416981e710361cf41a88982917712b444b84b7116e1284460845d10ea22ec1618974918322dc3e689f691771c246f848b7912e12841b983710d7e12d43f748b3a3ee49b492785c7014a1a0c44848b18f8a0de2456c4ad00421b6a454c42f2829229e1b987f8913f0c04993489b886a19420a8c6c50e02007416f81510932163c823455f84ca157a2edc31b0d3a122c02d85b902d64b72244c5db091122661ee85b11031225e1ae89c891271c8403146ff89961bfa444c8891bc52246917929a8f670e7c37686eb0b8e1a0c3d9487d87561dda43dc5e113b921e638290928dff1bfc38185e70e4120f641e88c509f6206c39e907b2516248243ac37306e212dc3f747e589b21f94409483d896e20f2439c347212d21463e09286907b0dc41b986bd093e1e9c4088d2e905b12cc24e880186e60dc426a8801101e0b4c3de4825893e21e43e7481f8f8213ea400c37306e2425416c87ee80cf12b403347cd8996019a3c5d0fd03811e160bd82a68e8f1c1c82a44b186da0dbc2b283c486bb04fc1ae898285ab3fcc16a8ffa86bb0d744004495897e43ba1aec4c106ba273c20d84b1137612a4273870b0e1e276c4ea84bd094e1252258c35d139e106c260874713aa12ac38784e687930e341c580091c550e061c590730a5a1b6a1aec12706b90bb617682e508410d763c2837306e22754416835d07020f244ed86bf09610f261ae882d07920db41b983710e0e146c6d884b18f521f2c3c1438187920db41b784bd13b61c5c383851b083a1e2c7bf888307d20e021aec82d060212ac3e684b1097a12ec4ed89c30e2e1c1c217841d06ba1e2c92688831fba23ec87785b109151f36192837306e20d4c3e187bd0f9a1afc40f89db0b322092416c301079226b4192836d06de12944dd83530f861f247f287e70f9a207c2cc882513b647dc2ff83c4904b1c1c1ae47cd879226b420587cc903f0f244d6832506a61f2439c85650c19205e1a284208f0b22f425383250d7a0dcc1b88783237a1f0c329865d0f7a26ec25d878490070e7c35647f98cc61fe21e4c3c9100304dc45e47ff873e1ddc9c1935d086a10dc30a9321048a0e1c0e04713873e1faa1e4c3c911b21c4a3fec4bb1b3d1c4e38989da800308dc00047cd827a220a389c41507921ff438989830f9a270c4d8845e8ffb248c1e447cd897a0ccc2a1d3e7014a04b48ca877f0d0621bc9d184150a851ece3e993868f17415448d47898f7a199a3c0cfe90efb1f0c3c147738d4211aa1e4c3c913a916f61b9837108f61e043ba812d01a204921e4c7730e8e26ec1e4877d08e21dcc2de86530f0b2e6c4e1477d8ee60c9418186bd06e60dc425387cd08f51dce09f89828ebb0e7c7cd474786da0dcc32e84a3216242e224ac6bd06e60dc424a847a8dc302949f3445d86e60dbc087845d10061e0495943c986e60f242c4c6930656043c3ff43c9879212ec1b9837112e21af409f895b094e1e9c3e2885e879312ec1b9836f07921afc346845b0ffa16242ef43c989760dcc1b886e107921af43d387a90f8a218409f87cf10be1bde15f893a87931b845038341098612ec1b9836f027a04fc44d89a306020f2422d86830e0626cc2fc892c87930c941b6836f0ffa200c3b685df0f0242bc6dc8da1025a034406783c91c7d1b8625389d48b131624400845e8d770d0421046ad8992468a33fc4cb20b9051619386bf037e0bfc0a24675a60e336a313c2b3245d177e1b883730f4d162623984710d1a116a147c30f051d15c602e88428adb12ac371453797662e1c8108bba8a3b08cc710451b895641cc82386db05be0c6429686ad22f114362f3841f049e16dc31b450b900e45941fe4507881a48da208c5270b1e005a000c0010821019e00080668a07000446044fd8002232a27ac00113c5123600088b6891700044c844218002225a070c00101c10f2e000917a80230004008439b800220921ccc00107310d8e000881e86bb00043d9435b80021e2a1a1c0010ee50b46000875c853f00043a3429d80021bda14dc0010dc1091600086ba83eb000433a41db8002177a0e2c0010ad9030e00080c28383000429b4187800214320a8c00111d9053e000850a829b0004245413980020f2a046c0010735016e00082d08077000414e403780020a6a012c001102d008600081f4802f00040e0400f804a0006000800f029e053404640018002003c7b34001801e2384010814d00020c6c09c81c50e42005c30f81ff27fa003c470802100020c6c09c81c50e421c6c68482c5007613d428383170cf204cc41e8d2a802f2384007814f029a06ea000c1c50272003c6c480011eae4062000c00f029a0544470802103f602142b881c5027213f427a814f063e0b140dd861f243e15e438f835b0e420ebc1a286f5002e1b4c0ed80eb01be000402d89588003003c0a7814d19fa) (q (ReplayFast.packedGroup 6 0x112379c707026e1a2232bc25d0e1905ce0b98cd086230f74010417399061404641865702622a04188888b0de605ca394d33102811bce9a386f325162c920b9ca8102621ca40b9431182622a04394831102e72c2c0b98bf2862304c42db831b04721e1c93b831119ad1ca69978cd68caf195c668427f8f3a0bf419181bf04fe327a344ccd716164ddc5f94657a626334c6418a8117e60c0419183530c87207c3e5442b81f61cc4275865708561a24321464d822e18f686f80068a7b16e42d8801688731034250873e8623072436283450bd20be4814867f056b0ad432693e281b70c9c68c928e808b036c30691a5008a15943944219860e04920b9c4b7060226ca098ccd5026204fc098821902e6320c1818a81094e04dc4258965237a0d4c66b8b0b137e144c3e187c5097a26c47f4876d249e1bb4096812b20724e7c31e853d0b0a02a4053808b118905ce54081371906129c4c6834509861b145858173064a072443a91bd0bf2194c21c900d264620f415f912b04660c440618efe8623129c62c8173064221d48de89650872194c2cc8311089d21d625391bd0cba331a400d2bf218108660988c83150204dc181880106a61f0c3e28bf3137e10e45858fe90eda3fcc253900d015a04a48578123217203c4043808b02060afc3b08c5902161c8a098c13106960862098c13102811e264468c2e82e7222c66988751fad04c69458cd1043204c40b981408ba72c2c4bb8bf282e72a040b98789063e0c9c1918c05188e174a0b9c43903ae00cc24f830302e62282098c219150204c43c4832318064aac5be478986060d4c3c487c48263050493482190e4204c421c45d3a01a2f2221cd00d185d04c624f81310ba61f143b68ff320724db49d880850ca616645ae92ce82630c5c1a384cf22ba028c2a7875d05e204c41918321057e2f4a098c3171a4a194c15f82950d5605a421c81c1026122864728cd6912f060c15143cfa1be000a10cc89719060f3c10c824106d21c36540809f111639d210cc3cf026a2c2c9da821919ad1b6e386920a879f334454088cb0e6a2a0409a83cf096e228459043cf893e1b6c26b8811061e48dc3b68ff3078a1f3c47f8b8b05762e6419583cf020a042c41d8de891972a0409a82350626127c39a8865161620448f647e98f321fa2462c0f1117b1cbc3f447898eda1e2245bc345188d229e204923691434aac55c4897990604d42538cd115022fcc8118b0a911f335c3478c589117023c5da473f896e1cfc4bb4883881a334243ac5a517691b1e363907c90970c9c1928b24907b0c0c1a98c2f265a1f12169c2d310951d56169875490770b4c41d437b85a60dea394c2d30e5119661698658905b0b4ca11418385a6060a395c2d30e55001e16980068e630b4c398472385a61c8a3f4c2d30fd113ae16984ea903b0b4c40e472f85a61cba393c2d30e4d2006192832315911fbe2b286b68fcb0d04399c70b269117562728f8a8ba741ec5a58c0482e70b4c24f8bf319ae26fc191907b096a1ccc92587c30a263f9437686eb0baa174c0b9863d1fc51ea61328f048f134abc5da475d9cd61a9239ac40d19a50d861b086f28def219440846db9572277c59041a99fca06a22ffd0c70fe116f618d84208a070c9c7f091ce88bb1cd43e743c5a31a40f44234373809e02bc1b7c76d06dd0dc6202871686df0b4c18784a7273e0494078803122b10db68be930c86bb0b4c32f804f20224c7443080f101fa1d6408b903920361d9a16cc70515550b4e1e286f7068e117444b835d06de1bfc34182d913460b4c623851712750b4e44b82d30966117416c898f06de0d74390899f06da140c4be42d9912e0b4c259835d0dee0dbc22e83c5068e1bfc34184a105b222fc1b88945188e27bc41e85fe86e3225c237835d0dee0dbc22e83c5068e1bfc350889709421a0c16c88bf0602258449f8321188e492c6838605139d0b661b789d485a70dbc22e889709420dcc1b887ef0d7a0b64169909513450dbe37b83c5265e273c36d889706de16f44e1450b810a1f621b7c36f0db6225c2d383c50dee0d1c08d8133212e235c445436f86da1bdc1e2932f0db6225c453882d078a1bdc1b789ad127e270c9458503073e11ac16586f10a163d3236dc45d130517fe1e28133111d177e1a086a10dfd16f625084b31001117609a83c588ba22f21b6c89706da0dbc2b284070fca0f12281c36f0eb912c6291848c88bb12c435e845d13a912c622e84b106020c1c18789a305922542258c37106e6225c25084b70f52218422e84b10b3234f44ea44b1912e128425b837106e611ec3ba8125010a11744ea84b1130616f4197891b0da223ec95785028b7b225c25084b70bbe204426b85bd0a0704ec44144b186e20dcc44b84a1096e1e2222ec897094221d416984b709aa20443b688b708ba049440d873d05b2495c6f883510962269a22ec8a108ba225c2508875096e10bc256836d06de140c2638df10e0a36e46d0844d21de43cc36986f11bb2377c6f285ff1002267a172c4c705be0b94380924509f9164e263842f095a1b0c36d90470cde0b7c17284fd0b261c02450c8970942231445082d310e9231644b84a105b221d2450c897094212dc26a88110eda049492b88cb096223144658897096e1284450870510ea0db41b788a71002267c49d82cb1b72368446f90f30ace) (ReplayFast.packedGroup 6 0xfae00182bf06020fac27d8db718b90fae3e2876d07d61284857808500060d1c08d831711121a7434b85db0a7a2ce497d43eb868e134443986c50236000c25787210dfe028c9ee83eb2116009c2078cab073a32ca1e7c417073e1fac9c1846b086a0afc4204027857e009a1cec55323150b1e579941115a50466317861c80d7453c0ff4055863611fc21a86df0cfa411a001c4d10282000c40184d1028200140018055058e046403585b7095a0c6c1ce83ce80d710bc26284d10e36128486c91a30d0601ac3c384d91f4e203c1f48fe5212e322c18f905082330b1c001805526c614cc08c439d823613141ce4533880a136440d873d085e131425090d923461a0c1f487d1213230d40af93f48233000c02a81190b6e12b418d83cf8dc619bc334839b048a0ea41fe83af8236235a08cc2c7000610bc25090d902321a0c035439d895a4daa08cc2c7000610bc02a84c509a21c6c86c91a30752046484c869b07ea0e6c0a686312772506208cc4c5234610bc86c868326c613440af811904920e7431b8599249619d47ad439d87ea09247ad8ea701a638ca163c0550bce4b1c34e8697073621cc001936111060b1c1f486ac858f0b3c036c2490ae618d2001c4d10006050202bc03d2181000e0018055265e015c53784a115124a1c40d873d277e294a02bc00300aa01b4555847f0e26015a036c055058e015e25080570f0e1364408876d182e111c0808c8080af0154001932f094201b426c874900ad01b6280881e80af20443b68ccf282230d2001c4d1028214cc250805521e2000c036805710224a1a001c055073a105c29990f1073e0ebc09384551f361fac778846b270610d4001829710810e7629985c5073a22847df439d80aa4d8c29990f10a7e049c22a85451f4e0a5c19f9099073a3bc41e787de8a7f207c30c87e2873b3bc4a1f83e91f7a3e6c29f839c8a6713440a0805509a21c6c2f38f57095e046c43992c727ba14cc20b9387091e1faa299c4d1095e3d5c08d871b10e601542f392c727ba1a7434b839b110617142994545894215144174533823620f49c1816d0c5e18a4299482f86022f3c1a887c51fe632cc61391b6833b0cc43c3882f03de3e9c341846b07560fa475b819d041e3cf208cc4a1023212d48e9886f10e21f0439e87e309ad046661a8bfb18be2dac0bd8118904732546119021195114ce0ff91730a65015e02b8a8e8fc7134433a907b1e61186625a882280ab134402a842f0c3201641cf87eb02811d9e1c283d28dab028c1fa88728c33134438f87211eae11b40a045ab895a0f742c2c0210899146637182770a79100618d84ad085e131434b869d0de214f444c840088db0c6c256842f098a046c439849907ba0fc496386970d3a14f4200c0210dc50e5e19193f480db1db47f9851911ca2a34a088a5a80b3134446e405794ba408454d405589a20154200805902820e7c14b83af08aa049c94582c504be3e6c77380038006015c2364059880201542688141004f489421a8493092211fc1cf846b075e049c02c93c110821a9c30c8549004e20f202cd225086a123c0518347287e12c2013ce0f004e1154468917102863bc402c83970fbe1f8c86f874b022601b40788e0c80b33b3478680591c79100602a839f09a21004842846a880301541cf84d10e3e1c8418d922508d611fc2498435086e1a7437a876f0de24bec29e848b0dc6148401288d080ab1344212840f1f4e134438f80550d4222240a0405589a21c84365871f084a103c00281d708aa05049348127251621cc44493550de21a7434b93830a7a0fbc23186d51dda3e847cf8f351f46144c02a85851d9e03c40898767080216aa476c3d507a2148c1c9474f8d8a07243a748e9864a4fd2472ca55236d12c61cf938723c212c41ea48e18a7a4dc41cc48df89a21c8446ec425081e3e9a46cce7d1c86033c75748d1a7060f4c21248cb882e23161cf9382917f09242f390d713ba1a5c0a6839b0ae618ca450d0d11842197460c488f881a321a441c3470b5e16d424584fd0c224b1a33dc2fd0cf51b8637091948a3329c453a8519149d21d623f915480d721d43e88a7500d6293a43aca77153622fc52e426f84de0ae2425cba9247e2f323afc75f09b1110e32e8442907b070421b88550eed207e2048cb48fff10d4234406b8cbe01aa3c3c40918e5080e0e682028e6b18643bb470d881a30ca33ec5b90cf91bce2db87868d13127c6714657a47e3132324c1c9047207ea2e9c49d1611017602e800e858f105c3ff4159808a0b0c0ac8131008a26f425682c705920112163cc59185e157c663415989a20114540837102b20b0c163415986b241541b884d11502056426c880f1fd2174a1b8c13500890d661b48044858f1284898815909ae203c7f28b0b111e493c66b41ad81e2045c07e863c82e70d64163864882b3220c39a8cec808b04c40b9804502531c3c148404599a604c40b980450e8e320c540830119ae0c9c1a987c90f2a1f143b687c31fca3fa44df8137161649b492791f7014a02a40538683111e1a1434585c70b920afca178e95185e2d9c0bc8567035a06ac0678159024220b4275404599a62a04641813102e612ac4df8bf306460c04379865706a60c6c3e187c50f92411c7f4876d0eb61ce42cc813716161a2405689b30d7604a42388c59020a42bc043808b06e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xea42468819002d268626284ad085e164c4a787d7089a0a2c2df83110bda007240cc3dd1031267e9a2941084ef061c13b414b88521fe20a4c14902961da2309cce5282230e21adc31b0d060d6c309499d8cbe0c244e844438852110a4cbc42923964632210c3190841109e25e86bf084e4a624c9d46310bd199e593866693230b6c3e1885892070c3c4814989815e0aaa173c59900dd0aae9ba898882e70a0c3b440e584161f0a02bc1c9066e093418986c30e2226f42db86f301ca2abc242805705ce514ca0082ab02e511f623e848123bd08761918265043a29b20a2c265028918f6a2e93be822718f4089498f830e1c0a4c4d3f124da493c07880b10d1e19324c3c713270d260e20a91e093030f8c23143118d860c44841497d85a24e724bdc31b0dc64fbca004975863616e429086e292e70c6c2dc8996907703c441d49718cbe500a4b7c3212065057e0af8a4491a31c1424488d109eb13b427a496b8cd219bc1a146718d32061c046867089eb178427a4967881a28524b0c08f172d257e5dd9223150d256e2e192b8845f02fc11d818d045d25662dc86d30b620d6c13b83428ac71b0c80284850ac51e8e0e487a28ea71c9c3a949558d2a4dd456046398c7218d42db871a91bf237c6db495386420c94572415d880e31ca02fc243017e17ac1fe912300be05721aed01110ae3fa49f8835d24d925463b688b2929f12b49268592928b0e1c2ba83d2884f109c3de493f85fe0bf4518493d9d265094115493b83923f94927868323ee171c7f4926d014a0d2424184530a7a4c044cb80169273086449ac44701fa03e43aa49319fca3fa499b89389257090c05f892a817302d405c800e925b06bc007492b883e47e2492c4d7080a207e05f85eb23f10bd605f85eb083e08fc0ae81b30c7108fe05f85eb083e207a072c315047e0cdc0e48aaf047a1bcc2db8925280206dc07241e18f5a1e740f082f4925302fc00049258b6e4eba36dc4c70db5248619491fa8aa7154c0f9491b873e0d2248cc41927cd24562da92de81cb03ac31d40b781ca02da489c1af03e924461ef916a86933f942628349249e123c9e94907961e101c57f4055885e0152482c11d248d227e195889e90b71c1442d406d8b6a01b202cc70500b11436382850c8a7f0c9429f46f386361bca0acc00302b114760e4851c80bf49d402f4901898a4daa47fc325264923ee65a840719c123e618d85b70dc523d6191832117a1153e191832515890e7699c839d0a9e165a477c323064e0c9456848e586460c9456648e186460c9c52648df9fbe4612328c70509120c64468805b08fe1b742d9808d0916194246ec323206522ce43487791165235685e808c91a30c6402d86de8ec71d8c00348a188324ce2441c5e306a521c614a8599254919c618c86710db9216e86b869700b10f8625a89b681370f8404d416782ce06ea2c2c42f095a1612425d0530eed20be2a584648d930c3c1e246339a1e446c23541998ba2066230cc6c927b50e761cf913d073e131499c861910b60e720cec4352449065e0cb91b90a9a18ca001c003033a3d9a40fc6390c6e0ff428f839f075215fa36ac6d508d50b9e17392ca866b0cd436348038152029c39747eb90ea1b8a02bc23503920c4c02b47e38d8612b43ee47d7885e1f5a1d2c3a50a9211aa3efc2f101ee086a3a4c4c7217d1c4e1ea83d10a4642b22c1c39f098a0f548f0938b21fd13c627885828dab10d435346ad898a42fc350938e8c3b131485f86a1141118661cf88368bf70134226453382ca06ea02bc6d100ae07f20b8c2f902e21dbc234452b8752151c9c2450989da44ea248c49302e1000e1b48002879f3b6c0ff439da48a17ea0fdc2010a5607ea0cec365000505c6248946105f1057e2068bf680b3122424580170bc224a2013c5f313b9000e2688141004e000c02c815f21e218720afc61900b313440a0815f02e2128402c802700060afc8788a5f247e29da0b8c4d1262613440a08059004e43c400182bf098a057c1e78171155e2aac299866b08fe1a9c1d4877682e31e1c87884a1073a212c0b88683180e06721cecc95073a32a202cc4d10282009c02c8002804f009c038c4d12625009e0018071004d11b62568508804f057c537815f111e1344001871f08da009c165825f1ea1151619083231481057e268814102be000c2a2861d02be186600184d10c3215162688141000600cc236c141099210bc23386c50daa11b43904533a74a2abc555866b08fe264c1cd415f8a8a13440a0815f0942000c2998a89247e19f615f8a608c530e2c29688d48a8b13440018545004f05042128027073e4894390871f243e11ac23f8435287e1a74470454589a205040018545004e050438f88890de223122a2c40f08dd057e26881410006057c2a280330c3b0afc2178317079e436435685550d4e50a4139933a8a8b13440a0815f000613442a286198e3e202c217922511bd15160af86c508da134439080a310e6057c1fa86ac82bf13440af81408a7f0c9c1908aec87d711dc423415f87d64d8c29f80030a8a0afc180815f06a5151629f83eb0f861f2c7f287c109b2000c15f85452272000c1e7881e8a8b315c667453f87d614ce019800287d74a2c1f544fb8a9611aa1f5c4d107d61c7c00184d100b3009c02c43eb8602000c15f83eb10361cf46db885917a1) (ReplayFast.packedGroup 6 0xdda142cc8502160c9ca238c3084ff12b433488f880c32cf49ad806084e712b44bd410b821603cc139813b194509ce286808c81e704ec079410b8266042a116c2d322ad042e0858cdd069603cc0468705155e2aac32984ad161a316c66488c3288a33440be8c308217042c1a580f310f23372085c34b01e63374010810b04e630c2046c13b0266023464241518bce05420efc42908b50236586827f18b6517c046822d03be3374405817d1992230c668427f857e02320efc70519b9063612185eb11e102365db8c31027604cc642818d011a08b462d8b0d0c7a20c466e805919a10636099818d190902d605a81ce831b09fc0ef822d011a00842568bf504860ddc0c6842f16d20f640ab8efc84ff08b4046802119b9077e04681df190909d613a91ae84ef1a0c346941b192d078622f924f278a325a0efc22d0042337453687c306ea22a4586408d827630c4099830503be02340f08c8f19462bdc624866302020994347828927a21eaa0f0c08d03be078413b93bf0c7a1f14a248c6084ef31b42af8ce8811b077c1168c85011a0786573855f162d023638283550f8a4d243b682df011a07820efc22d04ee307461b8133094a0bfc14b8ad9064a30ec61f84bd04fe0d3c47f87d90f8a02240ca876d009e077a13fc32505fe3f8422f427784ee337464282a5199109de1168705212609ce664814b19a10086382848909ea00820c6c18d06021acc5864267851644ca116c13b00ed08762d188bc842703c407f875483c3504430989d718c104863b6807d024211d413f41dfa82212944a387d90246024407d864c838b1b7c82385270389070e17482f104e608b202cc4890e0a01620a8c705083e132c86b9141224a0ff42aa815080b3226c02c84fd091619a4224408d8e0a107c2f3885b277216cc36e402189121c1445680210b6609dc046417d8e0a05f20bfc48b074d05f643d86508217122438288d121a61a7c338407781e605546428cd919b60c0c0be810b19ba12f403b8c31062e140c0e18bf480ef05fc62d84bd03ae01dc642417f990a0c0c0bf866717e905fe25e8c850606140a085c17d190a336c0858c31062e05fc0e1c237132505fe66d810b186205fc62d8c8517ea41ec3e187c51fd23fcc9598cd105962da49ad817b16d2336466d87210ace462c7a18cc9244e1602085ccdb02fa05fc62d81c323a22fd203bc265064a0c0c35e89c5019a0d5447f87c30f8a042c7f4876906de01dc09641c3990a075c35e830304ca0c9442c87c30ed2070c3e289c5019a0a84085836e82ff321419284a713c20a120becc85064a336466d85ff176d03ce079815582662c32079cc8519b203cc66e84bd0602140c5fa8155176e08dc4948c5b26f2334425e85030a222fd20aac2f30f861f147f2876d249e1a0c22f868f19a2316ca0d815481e703cc64291d117ea05f462d817f0602216444f87c519a21db401389a519921294a0881251862021414e417f82fa316c66c8bf506020c941a987c50f8e227c3b6873719a2206466484a5282204940918c31010a0b2c28c8b6926b6074c314858102f63ccc21f895c82fb3364180832506a61f143e3876d0e6e0b145b4856706b605566649411050903ce0798c8519b22edc17987c70e6e1f0c3d88fe9064a05f462d817f02aa33620bfd2b319a208ec26380bf0bf224f4132871282fb0bcc3e38737045e05565b485671dbe1a0c35b40f3990a2edc17987c31fd22fd426580f302aa316c9598cd102fa30c41658b6904b2265496b417d8abe26846644155976e2fd40df8c8519b20bcc3e187a1064a0d0480785c7042605e41628b6904b247d43cf93ac81e72edc5fa81bf0f921e543e187a11fd2336464282ff064a08745b482590ace03cc62d817b2566253c49081ab19a202942e3815526b622842c08e1481e7159c0df87c90f2a1f143ce87c31fd20bfc19289c502fa11c423a812d02560b7405880af01e60afc618815703c2099c0ef81ab0b461674048848482fb159c3e487950f8a1eb43b682ff138a049409180890e4e168c2ce81dd035605f40bf8285105a13ac32c8267050d1c9e0df879d27ee055c142c2bf186108763e18fe9176e0a142d1859d058a316c9598cd10e4e0c9417f81bf0f86253c05780b10f8a1db43d889c5024a048c0488713064a087413280f9105a1b0444b869109d50a160df87c50f3a1db43e18fe905fe0c9477b93f7011202441628c5b2566253c66880b1050a048c393c475094a0874664846d18610a160cf89c5019a0a143698713043a03e43938d1a850b067c4e282850e270b2c6184285843a0a1407c87271a4102ee05d800e8beb114c39a41a9835224c22f7c75502591446262831b064e1acc1a887c3253210d449d448582fe22f21dec31b039207f480b83450d8a4c8c0b583bd0bea17bc2888485073117ce25686e312d617b60e693188bb7088c907451988320e7c28c87130d3a176a28cc419073e1f4c4c3444b8202112a1adc341099612b41ad87030be617b418d84ad12d61462393c7270e85253e7f4917e8897198c225489b885e253a135c73104d613aa030c0df00c200ea37dd11728210a769d286fb0bda0a74246848b11351bee01384c50bb61bea4d2c31b0b2616c41b149a3883223120e5c1cb23b9176e34b85db0a7a4dc240cc4c5095a10bc20087d7089a081429686d30cd2)) (q (ReplayFast.packedGroup 6 0xb4a215c32b188910a62f5892a882715bc50f43ff86ea2e521fdcb2f247e2ba21ecd35110210e9e1dc8f9486fb38cc9ec8f6e86f73bb422c8f9086eb0c2c2508122860b1b5423342d7846e072418b925a85a7134494042a78bc215fa137c709101509a663e84071949089614e812a82fb0b240be421b907e07ca100cb31247e2baa00fc4a1003d060e2508182839b2cb450e82251579060e25a8199143648e455d417d81e600cc585894d190503ce079894d02fa03cc156846d262210f41978c8912fe05fe18782d682fb03cc0d5817d096e1b24640417d975232240be826f191505e615f8c4481e700cc15681ab060a0df421e837b06ea4df41918b3d1172238c58982bf15ca01bca0187d90b32194c042844f02f22adc18b8159049e03cc48a8201071e07340bf821a82f30c0c6db87c50eda4e7c01883232806195403785130f861ec43d081bf02f2167c04482690206060c3b0821105a6207434882a686fb0dec1ba937d064621dc584437b96220dd60be88dd06cf12d4589407b80f6003a1adc96709ad09ae206873e83570ab41ad81ab04d6320a150c4a1065e12dc768925709aa013c05788111fe60a82168d39d0a7906ae156835b05a206ac135836686e701a403b4367855a12dc1b38ca5061e0f14187849f13360cbc16bc4b71da2495c26a82d710210d9e2688721055a0cbc2509257014a24640ae835f9f4e03b47b342a18fe20dba0d5c35b055a06ac135c32f054106ae643835b05a20ab423684a1065e495c0528ed11232057425b84d510261cdc40a87390f2a2044057804f035631d415f85650c160b2c107935b0b023ca479b88071e8506ae15f891908da09ac165862926b616040f48c73188a2d442b2810502f6404c91e81ab1e66172c1bd426b83d231cc2b2860d0c16172c3b6897f188a2e7c082830b00fa02442d1826b02450d6e0198b0b00660ab4168835b15e20c8c268872126fa131418083530f8a1f2c7f987c109b210145888907237a42e41cf865316123d9c89583fa86b700cc15682d1060a2c3c1ad832308da174c0cc8b1308da174c18083530f8a1f2c3b687c1059642bc26c80850a32241a1adc46d06320d542e983230f861f143e587f50f82136426a840508ee11e455b8301120e2c240df91e10ed20df48b8826325a21102182c03315e109ae135842a85af1db414e4213896e084c42342ad850a2f1a109c4a1064a12dc40788111fd21db46ac84db025a084c857428585920a1214ec04f1076048a142c033050a2b1424f890d17b90a161648033050a0ab44a68be124fe203c7f492b305390b460199080855b2b0c33b8ac8850b00cc562828517f10a8625b9032853b0afc5e6428588da12dc5aa84d510361cf41aa8bdc831f00c43aa40338066063c09a8bdc842b13e4a064185830a085213dc64f04f500ce09a8033031e305a0d2c4b50a0d00ce0998135031e0a1415f8033008a12840f3880f1bc602941658c4516a21a4c16d4033800604d4019825d034a4d5443980a509420b2c15082ad05a20a7409a8a6e85a34b545ca42ad944a079459a42a198964b545ac429d881a0d5a0f2c40d03c90a160c78135050a322a144c159050f12840f7c68d03dd0a16250826f857e48fc6224225881a1f5491d418f8266063a0d2c34721321d24350826f057a08920c7c18f034a29120eccecb03cd06960c781a50cee05620d2cd1f16f5063e0c781a514a5063e0d2832303b2063a0f0c6930dad06960d2834b03c20c8c81984b5096601145448347059611bc2028583081d07861918033206612d454441a5834a12840f0803306023f7442c86431771078625083011fba21645de88510f9507660ac84b3206506960ac81a1896623720c7c4a11fba2e1a0c5c42d0205042e13283050f8a042c3d691e482f3129c35e942d00de50c43ec410b8d7a1f0c3e287691fe6076203bc32520f61f0c3e28fe9025a0dcc0954069864a17fa025c18f1c363c740d28ef8805300a403b836705ad00a6099825304aa093c2fe810b00be06842ae862d0c56185c7098c3116d232143d290d5069e1f143e4879d0f2a0b3c14b8bb702ae3c3c70e81ab02f200a41dc83bf1e1a43d47844029819a055c70e8f231df6078402585410fda1fcc3c7874b031601a401493ca8343090c129825502160684076805f1a1e1c6c1ea908b195d068612a824f02160684867841f00be1c6c1af83d7195d068602f825504a6042c38d81a083c303340ab84131e1d068e170908e8343050c5b4418f831e068c0d38e26831f3d040d08e528217042c1b5810b04aa0b5a085c10b00ed04be0978e3e82ab39247d881a51e75042e2f380e301da042c1a08243049e1b1402f831d099619fc41483ff055a125c488410b84a60b3a079c0972599023636182371b124012030c18f017e0b44115405f8276023407985b700be023407981550596352c0858c8f03c231241428c490266018457b88c3192d0a1604680f31a96323c12785b7063607fc100813302d22bdc4618c97167a086c13bc41f24c9078615f81548217042c19380f3011a05546a58133161a27145fa8cc906020d3c25287c30fb224cc0ca8fe91fca00c44c4405f847a1bcc01e841f00bd05560aa8285011a03cc2db824f095a23e4337865304fe042c143841f04ee0784122886b0c6a1cdc99e4287850a042c3728d03278a) (ReplayFast.packedGroup 6 0x35c09a88731742029491d81e50eea3244431932f2022324a06bc133067602241ff837107d612cc91c4089a5160cec13781330826022468f8bb2811321cc05284550066049c2508a39110e291c1918a6d037e1f646ac87c30122022407c87a1042e08442e392c70e921a0c53180d70302044a209c1330cee0dc21f5c13517410cee9458033053f50443b6881107d61fe2137c26f09420a7c09a928b08260cec25a843b17422f7c91d923706621dac20284091fca1ecc63a443b81b62eca19dc33b1929104e945813504de04cc5238a8f14e20cc425a9032853f0a7c137813519010ffe09a8a70853f12841378133069601149458033053e175c19dcbbf1fba300214fd28b094209bc09988e103de2a3a137c26f206212d414f94110eda2044423429fa51600ca137d28b003200ca0edcff70d29018611d857909f201820bad03b0875041640d873d04dd03ee082827d01f600cc0ba84a102fa0a140f3881b0e7a29b4578813b04fa03ec019817502fa0414259829e820b09f407d8033020a05d4250817d050a079c40d873d05923de455941058942041413e817501f605f42598033050a135440d873d03b609be5368af0820b09f408282bf02ea03ec0be8455006611cc21f41db84fa03ec0198175020a0afc0be84b309aa203c7f2895510221db4137813b082505d6250827d020a0b2415f80fb050a0cbc21e817d0966115492b84d51da202bc40788111036043c7f4876d0e7a05d453683ff00fa02442b7417582ea0b2413e82bf01f605f414284a1065e12cc81184d51da2206c087873d104229b4519410584fa03ec0be803303b649fc40d873d020a0a142208a6d06762bc2220c27d01f605f42598033050a04ec46e8ab2867704ec08241db857e076c13e80fb050a0cbc08284a102fa49fc768881b021e1cf4536813b1889076e0828175857e09f407d817d050a0cbc2598455027640cc288410584fa03ec0be84b3006604140ba81db061648e450b83c51439076e13e80fb00662ada0bac10504fa03ec0be8285057e0cbc250818324fe3b44408810f1fe629a48c58a62820b0afc0ba84a104fa03ec0be84550066041493f880f10223f943b689550826285491d8473276a2aca082c4a104fa03ec0be84b3050a0cbc08282c924fe3b4440d810f0e7a29b441041838942408a0bac2bf094209f407d817d096600cc1428175030649fc408876d0826076c14fd2391429076e18c827d01f605f422a8033141a11cc55d8ab3081a0cec384900f03b6171c2f886dc82eb1284082842d096648e45304105865e408c768810f146503ee2208105251603ec25083550f961f040f38b0a81f703ec217829f088212840ba8105251611bc1aa87c5162211f4481446f853e1104237810525162c444f98b0e88df0a7c220834b020a4a2c55e88e308dd0a7e9458105088203ec15f846d08e6146422080fb057e11b49f7880b0ce612b41a584d1053d11ce55c8ab1096625ba0bac1750883041427e443f857e2acc558826f247e2afa0f1c7830882063e3e189f10b05041615f8105087e063c25b82cb0486128445d8924831f0afc21f813b08e61284165843f020a090c13e813b096e03ec23681e3085624941fb843d031e203a0f1c46d08f1063e408818f03c511ce622842d19050b4e64d842d1899078e4078fe9085604aa082c2bf09ea09f407d843d040e11cc27a827d01f610fc1698301019a10f410384a1020a078c26d89f1064a12dc2c18e8e85a70b4c07d843f02761344256867310164fbc14fc71f068a113c2268529090e10c414f870309ee16fa27ac2bf05a610fc09d85110942162427a81e719051626268843f027603ec405871f27de19cc18c84ad05a60b2c227844d2292124c218828b20c61a9476f456f825a04ac02780f102061d843918957021e262a169c27d01f610fc066820708da0afc169856f087a11ca2b7c3010942078c26d8105096e0c9421e885f0f861f140c7c76d0b05041625b832503c604b426d84a1173a242408287d9031e3562169c0fb087e04ec236843d173e3224186856f10ae21843ac827d0276128425b8fe905a6160c09542d386660cac1698c4e8b073fa435e812d02920a722b7c1f3190d13d6407881109ea3fa47f9854d03e6312c9598c988a9b326c0878c4c8a232e542168ba289eb12dc40788111fd23fcc26d812b0656312c62687f1172911de5758b310d2a2c8a07dc47701f613d2281c33303dd11de25b84a10c9611dc5cf80fb8a064a2c07d85110a334a2c45b82bf06162c4c46f8ae48a230b2457845038a064a2c07d85110a022c4a288c503251603ec2508511057e2b92288d28b06423f6c190830b1b6e1f2c81987c10966136450a8b0b080a241c2fc80bf2671140e07d84fda51611dc578447386c2128419284b7251e35643e187c51fd21db426d812d00fa013c07880910112040c05987510ec103ee07d830b129503ee07d843f0276320207dc473096e211c25088110eda430c07d807d0122203c7f4843f027612dc10382bf188a25fc19585ef025513d69458ab6890b13449eb44798276322223bc13b087d11ce066843e82ff12dc26a88110d7a0c3c1e2851502fd11be1698abe88b74fc43aa926c88a7200c0e34449811e2ada220c30111fd10fe1648070885b0cac087858908e63b420cdc453033615341ea42d3916e))) (q (q (ReplayFast.packedGroup 6 0x3ec14f8210848322cc5de401b80360bcc0f2849d07d60bbc00c80fb1462090481182ac842312dc3648b9080370a7c1f581e505e612dc24e801901f62e3c518801b081a09ac4078811102a14c4156876d0fce2e441f28b93247e3c2c4528b8106922e2c160891b16660dd410843499fd24fc41ca845906922e2a177c30705dd0dd6206837483cb07941f5c3eb001a2c241f884b724710fc617983eb14fd090638882411ecd0fae179829f001a03ec06d84b72472294a1f2d3f300310bbe24e810105dd0f6652e822f14b10f1e58381a516050e8652d8a5919fe2942157ca0f055e2b7a19dc33b24fd0dd60328569078d0ceea24881085e704ec00c42ef896e0f6426a423f988248fc60941f3a89a13a20e7d31115e2305c64484b708b906062ef82ce82e712cc84a415b86462b3a0a8d37d15ae278458841178f12335205ac5d714a501662c585d90f3220e200dc0fb108e2e2200cc05902e6045c05a8019014a016400d817302b600840a840b582e6128402c815b191612dc05a415b896e128407d815a82e701641774151894210ac92b4115983610b46064105853e324a081cc230666495a00dc019001a016400d80bf15e202945ee832f0942495a051cad315e6408457d407d86660cbc5f34059801a13440a0830100320294835800d156e003400c807d017e036c0518059201a2c4202cc00d01b62b14250800d020a0a7c0f38b0900b22c2a051c019017e028a03ec00d156e003400c80fb15ae02fc08a87c50eda50440c08b0880472b6c56f80230559006e5cf8af1096e29bc447923680330034268814100fa006c00c810302a2045e25b84a101f6429c7f98c1724063222081c01b05dd006600d8019001a488417784a1191602d619981ef190622a4274401b929a003403e801b016a0c0425080fb158a2b5c55b854f037e29b46ac87c30f8a3fcc0a88b110d7a05cc36740b5803602d425b800d11de40ca05ac01b014700342508ac5156e2c4c0829286803701f400c824300360d142f481cf083e450489287e101dd006e03e824300321344051842301de17ac913939d228244943f0800b003602d43b882e9103e15dc94e91230e361aa436988d4814701f4121801909a2107c0c685eb07fa45048928559108a4a6c1ef85ab0fc21c6c051823e815f22345f6407d8206321c0f982f3020600641d08b9f096e2f74197897f01f6305c25080cd0542495c76884d5191202c4057880f1022205440984ad1fd21db439c873706ea01f401880f9105a021400390df06e2311408b833b083203bc1628258867725fc0ae8c730aca07a419d43a1819a12846458199045e2de219dc60b0c1a172c2d1865909d61a1c358422f896e128426a8199012107ce0818c8706760bcc0818019173e128425b84d510261cdc4088ff3101e3fa40f98c89095a0dc46228edf045e1a0c8e08b5086e34acc641842f098e113446384688677128417984b709aa20443b6880f1fd2081c08180cd01f6322c9f8926d012223cc49c8b828123203c7f493f110221db4250830b06ea01f404880f11fd21afc199814908b50bce08182ef801a2bc2137c4ad0899094e070844c83cb003455b4181801a2adc00681810229040e00c84a1020600341aa81818f961f0493f84d91616489c4834103887a12dc26a881b0e7a20443b683251da233e4179867b009e03ec4758fd9215e00c4078810300e61d8a00cc0190942003407d8af1096e056e26a88110eda056a00cc94d003105de00680da8033003406d80191611056e0ad8ba128222e0a0adc3751902040460b411594da2b1206dc0fb15ad028e12980ee8113021410c400d826a036c1a380a30cfe1a0c2f3932f0266022407d809f063a378c064803302b6101400688c50a2e134433a8a86801b0d1c33f932f001a06040e091af04ea09e497286ab219a0e8489585dc801b0d1c33f80c9018a4cbc26786c50236003413a81150381003697281e5219a0034340415b8266036c0518de3265e032401984a109b220443b68ff32406257a08ac5e70cfe1b1400681e5261e1a7c34c827107f23f5400b848f071211442978042814704cc268928b04ba028c3908f668147045404480a30266027c207840501f6036c945825d099e1b1408d84ad075e0dc47368f67030207048d7827508664d542268855093219bc369817705de0f741f888b51ebe3bf470a815b1ec106061c2826f008606dc1eb41159bc6036a051c13309a203ec04480db251609740c0833b0e420454051433b813e133c362811b09a212b47a883e50f1610941f483850ece010c0db826e830304cc04f80db2516097484c887306e212cc9b484a1030109be1c2844f22fa010a0c0c18114dd0846528923b1709079627b876f2779060607d893f0a8a423206dc13503020844099808902360114264842f08ce43bc2aa928b244e085c01981e504de10243c380db175509be2508683096a135c7888ce710220cc47f9920317c9079604482110266011426490ef09421a0c0c087d114dd060609a8bbd023602241088133008a10bc264846721de155410b8689030207946454217885e16ac3f1421181f608445de8b870bae04d45cf4211896648e409a8211026603ec0898a52842312840c0903103cb3f749458bfa830304cc54441138bae29ba06bc6930fdd0226099826f06764a2c019808907fe) (ReplayFast.packedGroup 6 0x93c2db84890e0a2abc165805b045e065c2f080b68143028c011800d049e12840ad8151129a02841568c0d18420ca40bf40a1894212dc26a88111fe60a7c8088c4d05a6324c5f2832b085e179c92b884b01410546011813302b605440e7415b8a1a0032051c0230682311c051414f9a0a2bea051c0230266003428680a3001a008c28684a1096e1354408876d129a053c1568c21065e05fa0a7c0230682003412784a109a20864042841f0bce053c2f686ff0c6a07fc29281868147054457d8ad3014620944a48af482a3153c0a840f790361cf44088ff32022056c9fa4061989a21645eb4023827600340118133046e018407b8c7f160e05761928d1481ef03dc030800d004604cc65881f304021284628945f0d1e05747854201801a04cc0f98237000a0cf43d18b271fce1f0c0c981911b1245d463993bf184907ce15a8929055d06a60998afe80c304ec07b8061026606a420384d910361cf41aa8c8a8353329c4a68b2e80c304ec0304199896a12844b6417d896a12840f94061896a00340118133046e03dc250817d080e15941f084d3101e204440d8fe51fe61cf4030825b03320ccc593845f02fe08fc63482cb0351066625082010019018607b84d10e3e00347da858112e601820bec4b5001a04cc250923f09aa203c408881b1fe61cf40be825b03320ccc593817f18dd066657c88e3165905f625084b5001a04cc26a881b0e7a20443b6880f1fca3fa491f8207019a06641998b2727e2117c9368969189605f46338213182211b4631419995f20fec9df808d15b5008e09d80f7004623ec26c881b0e7a04cc645830111de0d4a011c4b501ee1284066813309aa203c4088fe50eda008c03e8ed124ae117c0bb817d055a25340cc8c1e82fb3f947f486bf09420c1c10c8447029201cc01880f90509008e25a84d510361cf44078fe5058209cc37e817d00450b0657c819915850ad657789b915c50abe57788e3160903de006824f083e0a9c0e485eb031a02fc90983fd22820ba442283ab01de03dc01d42a782760a9c09984a1055e2c4c25b84d510361cf43c18c8a855f0ab425084b5066207bc0bb82aba066305a153c133094203341538b13096e135440d873d04e6322a153c30709421afc25a84d5101e204440d8fe91fca1db439e8219088e09cc01880f915e201f493693f10a2a01cc142c2ab0ea909ee598932d15bd08061008afb265a2b4a100c8e315ba0afc100425b8266404412d8ca911d22cc212dc00d026612849df825b164e2bea139c8ef27e9096e9df865684834fd47ff9202845f0c6c2db87050dba18ec31b8521054d084620f824f0bd602fc279833d042215dc31c41cd8b6e09ca05dc0950175071621b922483870c6c25681c512b20c6c2f940b98d8a08dc1a281cd26460ef405c85b903863624801421b8946110a108c243103d006e8d8801a83e30cfc489407d864a01f20e6c09705ad072e22a817c834b0ab45e5417784fa05f207ac0f504f5055e13e8284812b02540e540fb8652225a033c11b1079006e17882b480331c1c28d400d82ae0034033801905e6006c25080fb146e2eec5c38ab7096e20943e7813110ae21847f98fe90f82031c26b8b7b080a1b6c120415780ce003400d82f3156e12dc25080fb146e2ee45dd8b87081a227200dc0670032006c250800d095a1f341798ab7177a0ccc0ab81a5244e05da0d2ca3708122eaa0bbc1ef1769055e0338019003612b43e6800d156e12dc5de84a109ae203c4548bb5114a2ef206dd19306b9019e06d84b72472006c033815705e603ec0bb9227026105de5298825150d055e17980190036036c03384ad0f9a12dc91c84a115120ccc91381ef150102463a5916280cf036c25b82f300ce48e453c406781b60bcc25b801901f6019c04893b5096e229c250845d09422974199817e81231b2c45384a108ba0e82033c17701b612dc45382f3150e019c06d84b7114e1284179801900360c5438884ad0dbe194c26a8a29039a204a033c0db096e229c1798a870036006425687cd0032036c1798067096e229c25084d5101e3f940488a99230a0b04533409181b612dc17988a7045e2a22033c01b095a006418a80db096e229c17980fb0b02478c03381a50f9a160406d84b7114e0bcc00c8091040e096c1618a19144628b41968a2e812312dc45384a102ae13540488a2e834b12dc453870902ae28b41178a2e80cf019c1ec4177859a00620abc1570ad60da478f40db85e605dc00684a101b61f3c43087592476285206dc0db001a2c4206dc019059a0bcc00c801b001a0694711809f0e22036c256831501f6478c73381571549073639b91b4834b0034587800d034a0bcc50a92ab162106960d282f3003600340e68a1b094248ec3b6881103ce489c59041cd803612b400c87cd001a0bcc1b38507142906960068b0f034a0bcc00681cd160a4aac50941cd85e600342038553039906960d2801900ce006a0d2c019001a0bcc10881f1059a06920f8ca1b165e102419c41a5801a0bcc10881f107ca101c2b4821b1662069450e4211878e284a0f8c2f30032006c00680fb062a12b42c091e3069207c4157821114161f6c91c434995aa0d2455143e58fb62ab467f8aa286eb101c259884f01ad0d262b3821182ae40ac78f401b87d6006c5d941e59fd20ccc93684530ed1006e1f581e50036)) (q (ReplayFast.packedGroup 6 0x3400181310966127c18786bd276a02f406d840d09ae0a3c408859b0b421db47f99039273e3fec0458087104a03dc259849f09ae205439c880f0d7a0f140f4865501e503de455851505760ca445740f38fd213ac3de87650315036e41282c915b502f624f9022816f02e4000800d000604c405e80b70592283a05bc001016d02f6000800d000604c41978825093e05fa05ccbf9017a02e4250826b162102f60008a1d001a00040018131085a0b0c53440b980024ed45968183152d02de4128a1c81431034587408d82962fc2044c14b14fd018611c9028804717ac0c680bf1145000609d800d0112474406d8c8b001a022411b808d059602dc0118419017e47e42e383170002036c03080bd21ba21a443289190a99023600080b701b6018425b800d011208dc01184a10832023405c83330141036e030800d011208dc0ae40bda30a311205ccca9189e404419580da816f0004030800d0112072411b833d057e057405b82750172101408b40b9896e128426b81991022308c80e8ca8816f05f44114001801a02248e8800d0112072411b831b0046134407980b9016e1c7c000808d274a4eac1658419017e47e485680bc811b01840068089046e008c20c80bf02ba4f9c08a400181e601840068089046e12840468001014a057408140f3801a022411b8061053e057464080b980460034044831b09a212b4082871f208e1b7c2dc85b10cd20d8c20c80bf12f9018609d800d0112474400680890266018405c8afb01ee2b4c18b823715fa0afc570918510ca21a205cc00d011204cc07b806115a6134405c808d24422bf4570918510de1f04282884715e50186006808923a203cc07b800d011204cc11b8061062e0afc1aa87c30f8a3f94432827b230a2baa07bc13301ee2bc2082c1c9046e108c11e827f039a05942bb81390c7103de044800d23a203cc14f800d011204cc0e48237004603dc082833d04ea106408bc0bf01de089c0c8803a820b0c1c29f89711662237c57540f7963a238c58d40f3801a02248e8800d011204cc01184a1046e106405f892901de14fc28540b7801a022401184d10421022609d8089055a02dc19784b701e605dc216903302f103ce05b8089055a0cbc25b82aa816f04ec044813315e20ab409981a102ee2b5a044c13b016e008c15380f3065e0a7c13e800d09a2022412380f7022e0414649882503023232082c1050045045e0118127244e045c13e81ce822f0c1c13e84a1015e045a07bc2a7016e008c079829f01ee3204082c29f060e128483580af014a246466340f7801a0a9c05b802301e60cbc044824704fa070c16740898046106414f815d011232049138c82811312840f39257102202943b6808901dd03ce07b813b01e503de25b830709420334192906b11fe028c3ec80a500e6013c6ac8919016603f407c891f0ea503ce14f800d17be489c5f0842d104a2f340e18be481b7215c4308fe90eb204b46858218816f04ec099829f1612008c09980b7244e2c2a05bc133060e12840f3881b0e7a02dc0578af0816f0d5456140af864605ca051c307094205ca050c4a1001a07bc050922723c222cc08291710ddd028664d898b01b5018656e88e315bd008e006802323a202bc0518061019a028409d80b7055a25344bc8c7b054231f205bcc73111a32ca050c13b015e028c03080a1129a30540d5842d057e310a050c0a300c2008c00680cd053e02dc0798c750996070c621842d014231da079c0a3065e0a7c18384b700c2008c25088e902e61f2c7f787c1014a135c2028cad10524d741d48585195502de18384b70942245c5ed832511d21f1447f87d91fde1db449a40af804604ec05184b700c2128405b80f7015e0ab4197814f08aa03cc6168c15061e1e0c47f90c9031d053e156832f094205fc63e8cbb113e3152057c02300c2028c006813b016e03dc12784b709420c1c14f80af065e053c0a886bd111a40446218c7510ae218c132842f1fd2179c42587bf025a08241068f2a82a30184006813b065e093c68a8c7c829f053c446882518ed053e63e8173197503de1a080f7055a0cbc250817f188e30b207bc4a1060e0a7c057832f01ee31f463a8825129231da07bc88d02e632e44a48cba815f02bc5ed40b782b6008a051c1a900c3008c00691d102760182050d0ef0d3a10044d2406180c2028413e81ab02ae028c216894d02f1028e93f881b0e7a204c39b81331a0a2be415f80d715c1028603080cd09a204cc05087210146253405b82ad183e24dc1508c20816f128425b84d510223fcc808826906bd028e05184d9080e2be459688e504822b6a051c8111fe6028c569901115f5028e40d873d01ee0ab483d8adc8143028c4a68c170142028c4a684a1096e13544098737101e3fa4011829f188a320425683708147028403081330942028c408881310361db439b873d06aa2be41638ae10aca0dd435c8af50ca610bc13740a389b2101c58740a1804602844a68c17001a0a7c0e18c8081430034011806102660284569829f03862bca050c30101420ab456d8323080e220a050c023001a0a7c0e18b19158e101c2f1839680c3008c250800d0266028c050827d02ee072c0ab927f10361cf405b814f085a0cbc768817f0a9a0c04030414fa4fe206c39e88130e6e12cc0a782cb02a22b845508693267d05461918534816f) (q (ReplayFast.packedGroup 6 0x4445944093800204e46424075894e0c0c35e87830fb2500c03787c30f8a196c332859b0f4205243b6939f01f203f4141876900ea024c3a687230e4a207405885cf0309053e0009021196d04e609e812f201a000402f8cda825f00046184117897604568648325094e0c040f1411385ce18da085c001027a017a082c60f1189040e7258fb307863e8a07bc5e7119503ce0008a7318f2258c5ab40db825e036c7ce83bf1f0d036e1e1882a81af0004a0440bd817a2dbc32f8b44817b19743318b488173000452b8a4915262a540888a64816f000464240b58002176a057c00117e902ae00088928147128c304408d86420232048c4bb0d7a128c4cb408d8612042c1a7407d864e469a038c7f70435007e00080aa80370004677400d897626ca001c00100c629ca000c01f2516000c000848480070004038801f001a0234250807d00ae006c09a80910006140c56e401b80fa01c400f800d00ae000c00d8091188101f6038800d0146000c00f8c1706c24d8c56b407180e2028c04684b30942000c38684d700fa203a051c00314a501f6046801f01424a2c03e40a19fca117a03ec00315ad01c600d8c35000700040508071003e006c006808d0006072493f880f1fca01f40518337046a0244a2680ae8147023493f880f1fca01f434a8501188901f6046927f101e3f947f4800d0006006c03e809118e24acc057407d811a49fc40d873d00f9024600f8159046a0c4c37b927e80e301c400f833d0142003404681c9046a0c4c09a927f10222194048817d1621028605a80a10146007c19b800d011a072411a927f02fa02dc40740a3816a028400f800d011a028c250927f101e20447f2876d0d2a086404286f318ba02f462240a3811a12d425084d5101e206c7f2873d0d2a4efc52f40a1803e02d4051800d011a0c6c0e484a124fe20443b68219010a02e400f800d0942023493f88110eda086404286f3101e006c26880d70e3e003400f81c906360cf425686df208e19a429e8193237e4a2c0508af081af003400f84a1011a49fc408876d04320214379880f03920c6c19e84ad0036134438f86df208e19a429e8193237e175c00f928b142102d605a801b011a49fc40d873d00fa317c216903680fb0d5403e40b5803e1284006808d0636072493f88110eda086404280b5017308d43688d8903f616c419a8017032617dc37340b5803e0034250808d24fe20443b68219010a1bcc00d807d016a169c67040af826a11da051c4a1014612d426a881b0e7a4efc04684a1014612d426a880f1fca1a540578c45003e00340e484a1096a13544078337046a513405bcfe50d2a04d457240af858601c6038801e8147028c00d808d017201f41b08b132516007a051c01b206e006c1778cce814302840a940338b6e23e40e4823928b2500200fc08d016e02bc051801f0066175c5ee40bd896a0c9c287408d80020232057c01b17f6028e05b80af019a00340ac80a306620a1a057c0a3003e00cc000800d02260562051c01f00660004250800d02b2028c17e80ae8173006c19d8a8e816f04d400f40a3803e04d403ec01b1915007e000801f158a003403e8331051101f606b801f801a056400f80bd06660a1a00fc07d001a056400f89770efe21bc22f89771fd2203c048849f03cd024600d8ce280fb00340ac801f01220ab44128a4a803f02dc00f80a3011a01f44e5800c80fb006c03e82ad01720a1c00d836117cd028e00680b7003e05644e58d4b01460cbc14340a3865e060c00d8a770146297205cca4d0bae290a05bc4a1001a056405b81830a060ab400d82ef180102de04880b70559024600681590942024419781ee81230cbc0068159003649fc40d8ed10e7a043c5358355058629da00fc091161e006c05c80911626007c56240d780362c4a05cca15012302440ab8177065e02e406b89770efe21bc8d3801b19c1035e05c809102ee006c54c9379057e299a05cc09102ae10e40bb80b526f219f205bc2ef148d024604880b902be02dc05e88a517e502f600d8bfa817302dc05680b926ee46543468cd28173006c21c8ce0816b006c5444091816e2a0400d8091149a057c452409189420cbc04880b7150210b400d81ef058629aa048c0b71502006c53780b51511006e00d928b01b502260e48317046241842ab8eff092e1d7200dc001003600cc05e401b8002003400d80b7008a024404480b901b6070c94588f50145024604480b9095a024416c800c8123006c05c80db011203cc643801b016e0114447809125162f72048c01b001a0c6c256809103863112048c4d9102a1ce40f488130e6e1d6c40787b10d26035c3d486b50ca60244a1d86e28123099419485cb0546051c10786590ebe024406c40f3803629ba05cc001011a49fc765801b0171036e00080bd8036420205cc29f190102de001800c8113006c0008089001a000c41280448113003404480010942006c00181d900890226644801b800202240068003046a0c4c76f85f90dce362400d874e811300040448033055a00340ac82c915ae49fc4078fe912ee294a044c13500020224046c1590019022625984a1016e02e43e684ad011a02241ad88110eda50445844089894209ac04440b98966128405b93b50f9a12b426a88110eda504466540b7826a003405c80b70002000c0988825055902de05b80b90002) (ReplayFast.packedGroup 6 0x12948648cdf05a612ac18c871701d204dc40b9047080a19ac5878bf7015a0d5c0758bb881bf09f40ab80df030d055e6198187027a055c6698187026e2c3c1928a8505fa175c4b8800d19c2337c3a38bf682af061c08b834b05fa0c941a687c30f8a1db4a088ccb01fa25244548ce0829b04fc0c340fd990e317407e8c330642061c4b8814d05a6338431e8116829b0c844b88cdf030e04dc587945f106233841728cd281fb31746438321030e03f40a6813710162c3c66f9403113e194c5cd8044829b03f40c38117190e0c046db87c5030e517c44f8ce1008a0b541694117826e2c3a07ec13d030d03b6193920681d7009c29e40e98956234a071c4bb0449037e09f8c86817f0fa46f140bb8a7238b2035d07300d502c609b8a0c812f07bc02f81f280a719740294095882a055a049c70f124501de436880880df2d6c5a1902116a500ee55b85a5162100d63b68301011e4abc09082068037017c39040118276004401a8093057e04cc02f82cb0076006c16c827d00de0a1c1138117058d01be11f889f045d006e0c5821b051208f408786930f0a1ee43bf92b28023004420f824f006a017c0e491d10bd602fc0c69213004604ec38d83fd067a4a741d1819a8023004400d4043894e267200dc13b012500460088133006a017c16582bf05921c8401d806f06fa22149d68f7b02d6010c00d406f85920afc1658011006a01bc4678d1680df017c390806f23a2006c3548f7a80df017c39093591ede10640e94043a15a4b6201dc1d9039a072c44f81aa8023038c0768029057e08dc12393590266017c1258721006a025401d8011008605ac074803c808715ec856939c807b0c5c9c0401180760f541eb83a3002245c40a181d9039a03f444f81ca806b017c09d8035048e093c07189190e4200ee2c081d31f6900d609d84c5007a107c021803500de0ea41d5839f00ee179c1fa80ef007610dc90081af08d209e435340778c6a06dc292857e80df107c262935d08ce4e0c21b8435017605b41224035806a107c26285b50b5e07e40fb81ed1b1203bc037846708d64e0c21a848b05622102037c5af0b6a13141d4839f07ea053421a84690362122c31c4043807a107c09d8133098a017c02180770b3216d4307861f1b124e0c46282f507520f2c2bf814d059622fc16281b3086a02dc23480af05ce1a0c3dd80a510aa126c058806f232a05f203bc1ff01be025c9ae83ab039e00ea021c41f289e017c02180758c6a18ec2f3871a8087107c02f85990086021488f80db1fae060a021c5af0b6a107c262809501de068413b9201001e010c83990ef2346122c1fa8638807b04ec09984c5012a017c0eb803d00ea05940ae817301d607fc0d085092402058c0d483cf0b76448416f84ff05260f7490a81fd00ee43ba0d4c0950a4e14a42278c9d075607f20b9c09501de4d7404b83a90756003c0e7911f01b6058e28f857882bb017c01e8075027604cc26281d7017e037c0ff81a10a12480405d80430a5241cc1e785bb224243bc8d182df09fe43cc03bc721201e1a9c15982c500ed01d61cf841927ce268c1ea80df02a207fa01ec03d00ea071420c80bb27cd01d601e8035098a025402f907102ca01d464e80db07560f8c0758623001e241459e8437240221d43ef82e103f60cb203ac1b70b0100f601a81330276017c06681d7007a05a40b68163008206a407791e1017e160406d8183046a05740b9815f04260cbc03a41a99b12131402f841906520ea41f1857d065a43bc43a864700be06a2196c463095e43342274329898a468c2c08c9d029f060c0a7815e83fb00ec00781ff20e6010a0f1c3e30931073e21b92010fbe0b840fe41a983a6088c7b641a185c24d5a03bc05f019a1c740a181ab039a078c0d481cf034212f403b42ed883e2252172c42f09561b0c25f82ed0b26226c24c858f05ca122c1b184030aa20812000c001261500a6000802880bf000402f42238002088a04ec00101390c5600083768627000441a41d38002074a031c00100c50c2e00087a48613000482f42f380022662177c001286d0b9e000928485b300048ad42d780022012169c001209d0b1e0008c648583000453242bb8002292215ac00118110abe0008cda855b000453942ab80022a0a153c00119c90a8e0008bd485430004607429f8002316a147c00118a50a260008c48850f00046354285800232da13fc001151509ee0008cc884e7000458b426f80023182135c001191d09a60008bfc84b70004674424180022c7a11fc00119a108f60008c96846b0004580422f80022c32113c00115cd086e0008af68427000463c421180022e32106c00114ad08260008c1c840f000461e4201800230fa0f9c001147507be0008bc283d300045db41e780022e920f1c00111cd07660008b70839f00045a041cd80022aa20e5c001169906ae0008b56835300045ba41a180022dda0ccc00116d1064e0008a2a832300045b0418f80022a4a0c5c00117c5061e0008cd8830b00045944183800232fa0c0c001194505fe0008cdc82fb0004679417980022a520bbc001181505ce0008cbc82cb0004657415f800230a20aec00117d5056e1858d2682b30b5443489af249d055e25e854282a716d480041518a3e4482088c001027a328207ec00100c628ac09d8b5681f30b7c8a540b180022b2c5738ad91656))))) (q (q (q (ReplayFast.packedGroup 6 0x1f147f2876d043211c4a1c40d781ae0c1c104417382e650ac0b840f3819a03ca0b9c171030e0abc00f813500064cbc18a4171855e05ae02f82aa81e703cc0f4416785fa023c0904163803e064a0afc0030281053e8a1816302d638ea0a2c65f0cc633aa08ccf690c023daa08bc4ab00bd0456099818482070c841aa82650fb21f0c23a876881ef000c02240f3811e0aaa072c08f151103160478a788183152c90d40bba0ea236a055c541222902761c5907303d501b625487dc808313949c14035806a062c1988180806b0c9c1918176800704dc02080ab00da4a2c01a81a5000602ea01ac0ab212e0c7c03680352516132408d80c1013a25c48d1817d0752085a060c0ab212e0c7c84c928b000603040d482a281830c041a880c10f8a512413740c1860203941a84003a13200d400184c921de468c1d49429089d02ae09a80b6808304d405b806d006a000c099928b026a132402082bb02ee069418993bf01561f14a24826880830c8c180806d006a04d409980030992046c1a887c50eda3fcc060820d2022504402040c186460c041a887c50eda0c4c055808281770c8c18080b986a21f143b68082815743bc8d187d7089e43341f483f50e364ee2041c0830341027618081770402267c12d4083894a09ea036c01f00cf04cc155403582664a2c09a8de30d5a222405b80a50d0601b46f186ad251604d405b82d911121b1400181330236020c01a80b900ce02ac46b809d193a030204ec3e9013a4f72033c1352516222434b869d1bc61ab49aa8067017200d4001932f01760c7406292d309de19e42278223029e3d8c08c80da818b02e41a384c9006a04d405b8de30d5a1b14001928b023605c42488ee90eee215404ec0db0936027205dc39b049214ca05cc0670372132401a8889026a02dc6f186ad0d8a000c099928b023602ec05c93dc8177468c05d80c182be0a3c2af828481730b64041847f09361ddc1f48f510fb20354716409d85b2057c14789e10abe060c46b828480cf378c3568135059d00d608d81331bc61ab409a80b725160b6404180a50d8a000c1cf922508fe019c1e884050e760214167925f07a5000e099928b026a046c00186c51bc61ab4444869726aa04dc05280c1018a1a0c05b82d900da0b3c0418035073e489407b847f091e10dc0558067096241e401f8945079a122c0dd811504b901b600f82cb05760b0404e8301132100d603680031bc61ab409b928b026a02dc16c88890d3a1a5c099811b010602e41d7838901560e6c01a80ae8173046c09980031bc61ab409b8135016e4a2c16c8083059e01b444493550d8a02e499780630de20d543e2876d084a4e0c9ee849b034102e611185c5015643c40a7838b0a46059c317810280db000c26483471bc61ab4362806703ea11fc774877707ea0e3408d81331bc60d1c09b8135016e4a2c16c81f5167a020c16783af272a02bc1c7806d006b0d543e2803503d1020e160820d12e2157c020c18f11ae09fa001c13702664a2c09a84c90106010400180b92132425c0b982e905be0ea407982ad05760b040bc83011b6e1f0c105820d052a14b4a1490ef071503ce2648135251604cc0418003017242640b983a9212e0b7c01f811b0626007c16780f3042e1c6c74f8249033503ce079871b0446171475f8e59019e3a32079d073071614b427887ea800748949138387086a000c15f80f30626105c12288c481e70ab4470818c80070e7c23583050a921b3420b83130e3e000c54282bb058205e447e83788173132409a928b026603cc0b983f507d20294041803f0236045c87783af0d0600e49ee849b028a0ab415d82c101720c044c882cb0139051638d83130336007ca2b8249059d045e2648135251604cc0b983a9071613bc294852d09e221d408b871f0e3623e4371839905f605140c9817f05b20a7c0c881af834a06a62af826883270824144855f04d506461aa87c3053e1a3c10580ed042211c47ed4145855a0aec160817903e6051410641178a52148c318831321e60aec54281790ba2045a0b9d1a308d613c41c540f381060104099928b026a132416282bf0c6603cc3bb91a308fe41cc1c5852d02e61b8c18d825720ea3854855819082e71c6c1118fbe81e74a2c162863301060104099813507d20fd487a817301e611fc23081a320e60e2c0c9852d0dc61c6a0b9c041026a0ebc38d817281e70b1487a813502660afc08d80f3000a06a424d885483530d543e2876d03430c040918101825e040413d4193828618c418981928107020c0e08437038a1ddc1d481f1124e44040d440838992426484b82e905d648040d881a10756003c1ef8083035e45ca0d0d1a3034211aa0d8c39f244e41dc18241afa1de13c41c741a9924e46bc0d0c4f10721066e00f80b7025e0a7c0f480af028a05fa0c6c20d0df609fa0b9c143033105b618b91bd12ca194c438416b876e391a0b1c3c3074d05761a0898e82af0b7c9a5414d85ce062c197821a822f3f3c7e486051f5d045618d85b1040503f609e801081d72c2c074c90f1625037e0c3814d027a03a4669818701be30cc643890f19c203ac62e80fd199607844618cdf161e0d1c21040eb830e037c619813706822c3c21083250976045466f40e9950a061c64380e919c2045c06f8c3328be0afc62e40e9830e037c6198c87057e317407e83211996) (ReplayFast.packedGroup 6 0x5ec11d82b503160004051417b80be016c1b280fd05e617040bd80cd034a06ac0c3843d0e4219742b38fd127d63f1a0bdc05f012e0644157409781fa0d940f38325019a025c864805a80e301c48c6414d835a183202dc27b026603f40f9825504860534217805f055e02dc18080af045e07a42a7928f037e05ec3e2817f0326107c9b085e7224a0a7c052805a829b03f40f98255048617f40fb805701ae05320fbc2bf005107d6414834283e7017c07e83650e420bcc2e08fba83e309cc134826f03e20a9a0a6c14d016e0a7c057822f047e07c625d810f263621620f7c1ad1f3907b6180800c83d706b454241e5863614f495041e1944a340c51741d984121edc10041d3873e1dca018c569006107461e0803080cb019401841cf881600c20e6c3bf0061072e1dd8030838f0ee401841c1876a00c20dbc3b3006106c61d88030835f0f0c01841ad8aca00c2019c563006506a617f87b680d745cc03540ab8e0e0b9201ec5250079008e20f802280a3014405541518c1e05420a9c24902a506960888a74834310840b64117822e3ce20cdc30f0539048617e81208327129c481419180d2061a0c7c25901fa097a0c6c359008a47fc098409b898a3f541d581d10136032a0c0c415106e247208cc635150a3d540c081188307035471741819eaa180c3028f7081cb03945de40db81b60f5c018416d80be007a08bc1170956007a0b2c0110555053e1ea814f0061020664e803080bb020402e41298022007a018c0c5006231ca086c36900c5031609f8144806f10bc54f403182ca04f40948cb502ca04dc0188323006e0c041a987c506962bfc0628045021a05b48648caa82db00dc659410d831e0592062c037060200c408684bb001a21fc1b98a7a806f0594018832306020d4c3e18fe914f2031401b403180622fa2086c19b14f20434628812902ca32d43f280de821b0c04190834d0f8a1db40868cb32192403425389852072500c6558c2517560214329932b02d904360948cb502ca343406f40e386a61f0c35e8149094e40343e2876d1fd2038c5e24031806205940c68747196500c62538165031a263408683250062182406f410d825204340b28137160d04360b2813d006205944c6928b1606284c08692ab160904363a381648063060c094816500622ec44c6810d0e8e2eba086c10d175900c60c18aff02ca06341a285bd131a0604066818306960c940c9804503221e0c3e18fe9256606840188cb28343330c4b88c2a83230c941808d31256606420c9c1650f061f140d082d5032506860b287c51fe6064c85c8caa83270d142de8cb2831f0b54659418d825232d20c0c12902ca060409e8a7c830305943a3818114f647445d7418182ca263453c818123a22eb20c0ca7903064744086c10d156904a60c7812903020c9c2538fdb175504a60948cb2830304a46598193184a0c0c19383530606063c0c087c50eda3fcc81c8d3d010a16640c680df097a26cc1bf8be883270c9c4b881290326060c582419382520604661818f05fa0c9c25e89b317da072411c819318a20cf4a268942832704a40cd81650696275c1aa82a5008a1f0c3d78cb8831f063c0cd812914f60c9c4b8418f833605940c781371425063e0c7945f18a1063e0cd819282530604658812902c9060619386bf02ca060c0d0830106a626ac0c78aff0f861f1425e93771fd23f940c08ff30dda1bac7f8812b1fb600dc85781230b9a172405480a71966022c07881e51a7a1cc431f85a109d5068653c819b827a05920cbcfbf1f6a1abc7e04193852e064452840c7897a0ccc7f286eb08be1a0c0634191857e31420c7c76d1161063657f8183826e05920c0c165019a3f947f4834b08e2129465580c5196a474c341868d018f125402240c5894e32cc2388165018a04dc57f40c582ca031c3a38be8806f1f143b680cd09561b2c85780c50636060465a8707102e233401b8afe83031f143b680cd215e03148d480df010e022c9118301024626ac3e18fe50696469c022804f00062bfa027c6bf1fca3fa4180926d27e2493c8fb937728be013c07886850b9206b4397826d03c905ee181832706a21f0c25e88ff0f8a1db486484a712e2160a0bcc47f1ae505de25f829882e7112450a40c5818a2eaa01bccb3006e2fa202dc325129e3a3a01bc16509560c94180834b019a0d4c4d9800d0f8a11c425e80450f5a3f7465a8bab0e0e009c18d8037134a411c36f8c51195616c402d844b184904360348baa806304f41a581d715fe0114003c4a709760c9418186bd178a0d4c7938965237a1f0c3e2859b1fd205243b6812b2072043408380730062001c1b7872f0e5600340e383db05ba1e9c32082830e5905161b48144803f007c155414582e6018c066813505864ed40a2417382760aaa0a2c22f053e05149c4817e828b0aac05680af0556051402b85fd06260d9400f812f055617f41898337286605fa0a2c01f028a215c7f2918702fd0516808812e819303246f141018e1e1372079c1451865035e181830d03cd015e1578171030e05cc00f80d70b6e03cc388824d1396015c0cb817703320a7c0bd81011d8905de0d782a282df02dc17e812e81e705cc0b8801f059d035e00f80cd01ae0664097809f01e607a46918e1302de1e6a06bc0cd06ca095c394801f025e035c079829f016e05fc177834d0f86)) (q (ReplayFast.packedGroup 6 0xee01d8a8100f228d4155830101ee28fc058846d14624efc3e180c700062832058c03b150201e451a82ab060203dc51f8a3d02b202c207bc2ab0156252451e8a3305aa503a029c2ab00762a040298a3900f228d407b8a3d178204dc506815905aa28fc3e290931b6e28ca029c079146a03dc51e803b1502014c51f909314660c8486440f780f228d401d8a81060203dc51c82ab095628d425f813709ce28342028325026628fc84980f514662a142af835114621f2482487390b3246941658a2082670aac09b8a0d054a517c51882bf146503de51a82ab101628c409b80ab141a28fc04bc097277d00ee01d8079146900ee07b8a3d178204d450683250076038a07bc0f714620aac18c813314661aec4878a3e826b04dc155413381ee28c444f8a0d0266076c51f4133868e068207bc2ab01ee28cc34982650b2a02c207bc2ab026e283419289710bae052c51e8a3f147212ac261870700424a4454284e70d0623a43e38737082a048a07ac41b276a107c88c40ed86120c2c10d401f803e04d4064401f826a04cc00f8003062903369578058817312e407640a380ce033409a8035803e05bc0a080a302c600d407a80f6806b028c00f816f262600d405c416383b203da051d3b50146008e0b1818d004605d4265890b03ee435a011c1f103d21b2c00893b5083e063406484f725ca07cc4ad802283e705d40b1818d03e64d240fbc5fd025107c60f4801102ea4ed406b818d02c603241738429219207c20f9c1e90d960044014818d06821bd427b92e50b860bb20bad3b5031a08f41358163043607a49da80c9231605d414441e98bfa015c1a081e905ae4d220f4c5fd00ae07061a580c8831b17f40c6936100ad063613d93b50192058c0c6821b03820b9ca01418d83d203240c6828883d30cac86480b683831974584418d85ce43220b1d3b50266028e00f85fd0192015c25386cb0556088c0b188c9014505360a680872059045e0e780de822b1c64278856d067a405207fc1c11f3502fe7c08e3f03823e42043c1b9022e3d440dc85230aea021c1f480ff1e99021e16681b90366148c2b98575031a021c390805f017d021e08a83e7010d063620e80bf8372148c2b98575025a38b47a481c11e9a063405f41d58e323d9a05fc2ab062602fc0a0418d89ca3d9a08bc1170ae6037a0b8c1cd1c91045e0b88029022e1b2c28f8573031a075402c87212545075609e8170836b013c5cf418d827605c608b8575039e0aac09f81cf14de0b2c8068a52822f15d40e78521022e05c415581b5150d05c609d81178aea073c0b88575039e04f453785230a3e148454384ab12ea045c8978707146e294c54481d50f8a1db4a0885d714fe0bdc0c641e7835e062c0e1d0751f6106fe0dc8266837b371c0d78dd6836f197458841ab8e0e424a0d2ce49038e3e5a014c13d005106467c481d11f61061e25e8186831707347c441878d1e481a0bdcfb5035e3e9a0afc15f20ea059a0afc4a902bd059e7c58fa7039a393a0a6c6150b0104b67a48f51039a38b2064c0c9016e0afc09c4129800204a486482d28253000418082d3045e038c11f40c9816e0aac00f80c906aa1f14057805902ce04ba064c0c90281048e0d686b6823717041798f72811b197c04641159e963d3c0e08e328207053c2728e4f1f36072c7da40ff9c5a07047a440fd9eba3d240db8f4c80b3016405b40fb86f63e9207ac14b04d50176254842f2346017424c40a3854240841374091858a1602043c22b0f7602ba041c1790b210166027803300b20a7c0948321010d016601980590556020c15f808792e204ba041c325026608ba02cc0cd201a007c0974033809e0d2c157810b02da0aac019831306aa1f143b680830386042c155834b030e0c4c02c8347023605b4097829f04ca0c8408582ab06960d543e2876d01061f1c39b87c30f621e840b7831b0d86000c02286931ffa04246f180a5012203d43a782f9015e06f49a6918302061b04045808701f6158433086b8812312b422686530d690166085926680670abc2fe8057069601640bf816d025e042c155831b062a4efc3e187c51fd23f943b68083095a000c1178b7f23ee02bc2e3803280b305b4097810b0e0a00848498045029609ea027c091146e07a402c87c3009e2ef407e8ab701fe263438587e521ae2dec5cb8683014602b416d84ab09522cdc165853681ff02440f4804f177a0d2c07f8bbb0e0e1d1c12e8f6681ff0c940488a3703d20c0402c87c51fe61db48c694032072038c5d986531736222a07ec13703d1028e54e81e880b307a409b830124a62ada027c3790f86013c7f2807d176a02440f4834b0006031c55b404f86f22ecc0488a3703d2129418088f70f861f147f2876d00fa42bc0918bb50116021c25f804f026e2ada027cfe500fa12f44d9924f23ee013c213868b00b1025e06387c2812304f40f44079827e0aaa038c39f0301016e0e7814c807712ec19283030d7a462c038809110ae218407f8fe902921d64958812d207201e4116402980520afc1b28097007604cc10d403b81fa025c051805b094600ec0c3824305b221da01dc0a300be04cc01d82e712c9028e02f8114812f016c1b2809702f6062c05b805f055e061c19780a2831705ec1b2805b016e17f402b84a3065e21da0bdc17b048602ba0bdc097024e0d9402d805f030e) (ReplayFast.packedGroup 6 0x1c6038800080bb0174000409381260002063c0c7000104660c08000822b05e4000410182020002036c06d0001044e0bb8000812b025400040ab81560002088c7e5000104364c1800082172a7400041038e8e000207ec733000103de16a800081e715b400040198032000204cc099000103b64c6800081af133400040cd925e0002064c717000102f65cd8000816f49f400040b1897e0002057c4c10001028e2548000813704f400040978e1e0002048c70b000102362618000810f1c1c00040818e2a000203ac137000101be20d800080d7139c000406989ca0002033c4e300010196270800080c7137c00040598956000202bcf4903a238b202ac10b0a1100ce20a80008047045c003402187a6020200fc91d000100460818001803e0aac09d80110001006e2c080870af10006000801f0556006c014816b0235000600f82ab000204ec05b4011803e0592000c011033e007c1558001069600840648428804300840bf4011803e0aac0cc82cb027100060108055069600cc0008023002225c415f82008047179c0108055003e0aac20f802300ae129c0198001069617f4014816b237a2594329859905da01d4094842f089a113c13882cb21e9015e010805503820d2c02c829f011a04ba02ac34b003e17f40b5817d0192015a010c02106961b9402a83030066018c3db824080c712f41a586e500aa0c0c00f816b0e360c9c155841f00524f842e3811280431b941a580210021012e71681c71e99004600f80550556004406b80b7009600cc117817f030e0a7a02fc8430012401a02ac01f055605ac02a8111003e04e41554055857e007c0b582ab022205f4019818528be0a1a025c0ed0067019c00fc145016e00cc2fe906d003e015c1aa87c50eda0332019c10d016e018c1a58721168e05b436583550f8a04bc019808f02424a2c0574031a2e207fc2949120804b074c001c02100be04fc012800308361874048803100960754162818e8097106c2709295070202c2020c31b2386411c29e86450ffd00c60108003083604fc02f804100620b1413040318006008402084e1004a106c02f929500620e0419e809101fa416c17182bf22ee470a020c0310042000c20d84e100be4a5402084c5057e0c6c02a904708d21a6c29e40318042000c20d805f252a009415f82c50b8a012c0188fbe8097000c01080250836017c94a80910b8a3f2c05e8a5500ca3952020c6a3180d000e0128021027e017c262800309ce05dc25582bf02be028c865914f058a0acc7df81430179000e0348025004204fc02f8003098a138c00280410b2211a434186a100d600d406d88550932453c01f88c120e60e2c1f682bf058a189c025806f022a063c70481188097012c03c8e4b1d56034c75a406f81b6453c04b406b804a0534048862b017604b2020c02100be000c247843500d60534048862b0c3e010494d809b0752005c291812c80d710d4247802109c601a4004800b004a04fc02f8003029e036c15f83a908c2453c01f82c510ba03cc3a4929b019601ac38c81e5013a1b641308119022e3d42035c0db0e1e01bc11c806a80df0cf405280db229e124c002831d04420ae413182f10452189404b804b050201bc0ca8fb901ea2cea04bce17012d03d678b81dd1d0903ce21a80db10ba00fc8a7814f07ea03cc387861b0c2238240ff8a5500762d947dc40f3829e0fd406d803f08c2002407981a310a638240f58f5c81e70fd401f8461013a1c6476f818f016b3824003406980d200840bc8025016a02443a2804c816b00941c680da80d321f405a8069001f047c08e800e816b00842628025027e017c273838d0147057c06d406980421314234859110fa138c002846307be24b2026c62b025900960108025057e506c35184a91d4210bc2628b9b2252013418882c50e8200d2012d41b0d46008421784a91d4204fc02f84c508360f9c1f1800508c60afc5cd9129004a432c162889904c2362202fc13d004301a4001802128360afc16182c505660504014801106da4eb40cc402180d20afc16180210052017c05a4069814625241618068806302f401880f28163393c2ea81d11f69028e161802100be006c011871a80d3007c0344097817a1c3c051806880f3078450540698e36017c0a040538b02021c8134035837a344a010c2ab006a03241894007800e01e45374007800e04d450a802114a6517c33e400785562a2402980070fca2a12003ca8900a60084529834103422a1c14b8135142a01a404b80071501014e09a8a1514c2227c540809700a62a1a04bc301026a285492987c5064a02c41554021826a285403c8a6f064a0aac4b88a87004229fc152814b0abe2a2454081ab14c1008609a8a1500f229bc1928971150e0aac07b8a85012e2a2407a802114c103de1558135142a01e4537832512e22a1c47487c30f8e031c39b8a890e0e02ac540883114c24a44341892f024503d607b8a1501ea0aac0998717150d04ce07b8a1505561c2c07a898d148a0cbc9da8a6f0556432453f889f099a2a0207bc3470e660aaa029c2ab00a61c1c54440538556298425f83550f921ce407b84ab00a6139c5428405151202ac53f855f14a641242cc91a5059628a207bc3550f8a0c841558a870163432416a8a7e80a70a44155403b855601e451a8053060200ec51c8133147e1c1c51e922d2319))) (q (q (ReplayFast.packedGroup 6 0x22c85c88630e7a41ec562408b80ea0314578407f818a01d403f8af100fe0024062804d0116024c644408b9916010e253830f0d7a12ec34683330086460422f919510d221bc3b685150efe066c095407f8012024c180804d00f2022c05080b9064a17f403f40a1860201340458ce3012f0c9486480e2811701d4074804c80ff0c041a987c31fca3fa425d8bc52562041c22b807f08be338a03fc30106a61f147f9876d0e7a1f0c35e84a7237a4abc81c8d3d029211ec289808b1006161c41985a8809b0134036c0c500d7026c022403b81460aa2004c06f009a01b403f809701b6002408580a307910026026806d018a01fc04b80750122036c422809b008a002c8388009007601e405081b500d6220473c406b836a01ac0588301178a06a458940b195e24e8464540a181b641c4048809b008a092411c80a11c2e2d42050c30106aa03ac00687c301422fea03cc09b000d00ee06d9071013601e40ff803a812f026c2b880970c5602d204bc05f02cd01fe04b814f017e01fc83a4097829e0314036861f0c5602fc83890c503fe06d2036c06d010302fc873814e80db0134028c09b00260eb442184ed220e036a026c04d00a201b446090750102024403a809b071a03b4146819701fa1be405b408180a20134036838b22e6230483a800309e2065c04080970c52054c167409780a2000c026806d071613c403a809b016205cc026805100da230483a8197012e45cc7428075036e2c22058c04d00a201b4460907500060e2c2788197010241cc004917320e2026c058814f000e01e430d8891014a03440da80bd01e90346072938912c102f674386af1d0102c6034819680f3044c31a404d80de01440b3806700de0144085804d01b501b6037810080d703440698e0280a3105c91288c5289e185408a404791b2034406a8e0a806b097401a402f815e0fe2004c009005e011c0e38f9e8013002401781a51f25011e004802f034a3902017c0691f7500267dd806900f2011c0048df71b4e148c1e54009808e0024035806d1bba032c83883e907ce211402f802f00a101b66ee83e300da070a035c00900d23e3a004c00900d6062c7c1406b8012011c6ee806b016201b483a81e71f5101ae023806b0163017c7d840519e363ae47e18f3f1f8a3b5c0288ff907e501ae1ee83ed07de120402383a91f6202bc035809b20e2148c8039075053600fc2c280bd0c8a156c812862b03fe382401dd0c5007500260238ddd1c6e394468e852307160e3c0518009108602c43ee83e321e601ac3158f5e808f011c72440cb918202bc1f19082808f032c0d7855d01363e7c077884502aa3cec1f483e71d6641c47db8f13109a1e443c9878d005a43a4406804703ae027c74140ef835e3e7c6f08ddd016241c478981a701de028c21781e281df41c478991731d060fa475988c11da6011c1288fb8819715740c840c19f4e393c0e38f9a80ff028c085407982e23e7a031c547003501867278fb503a23e2a02bcf8b01fe393a02ac0af00d500d602b8f5c801701a400580630022053405f90730c3e006c28486d300fd002e02a884500161b4c090806300ce01a4002803501b641c48398867223e11140048a9f10aa0eb404080910c4a03bc7048215037601d415f8e1500f1015603480368017026c02a86250c22025c090806700d2036c838907310ce447c22680bd001600248a08845075a030403080750195018632482df00c10156090806700d2036c838907310ce113405e8009251221141d680550516008c0eb8f0f1f4a3e8c7768f35031238fa090c54b0c3e006a025c09b00d202fc0a79071200e002c0048121004618ac0254121800e01a473c8f0f1f3e3d4475581dd0c560dac0da858100ea08cc06540bf817e048471a81b11c7500a62a4812d005104be0dc8826825b01a47e04029825a00a401185491f4904b62a4802906ca18ac3168115228a011407d812d0a923e640e38e4c825b00a41b285490c5a18ac08a9145008a3e6c094c4591de1048605f81c7039a3df2032c06513010416041854b020a4d02089c3f51c11041629180830a96006c001810509e2013408941058106152c00d80b10122149429085231e2a1c0430b812c810702c415f810509da148c1e88083060a024400d4105820a11ac2a482cb0af5041608280910105041615f80b1020a15241824105816211943e981150c2a4e12080c039017a10bc3bb80d701c2024408080b121de1554a1482bf219503862179225085e046c05e80a3013a1ddc01a861901c2506a05dc09d0036123c295409d8162006c029882e807310bc08d4037806e00e4082944f007300dc001809d006a053c06d8101016202ec051941b085e02f401c85fb0aaa19b42089082817741cc06d409d806e187c310860f01ae02ec0b34037816200dc02c806b0da61b6405e809d025204840ce853c8243026c03a8037024204bc058805900d61b6436980bd013a06fca27412f8162016403586d90da602f404e8529025e16fc2c688c4825f14a41c980090162016403586d901924eac0e4909b073904a61d286cc824300dc058805900d61b6436980bd23c2027602c809d01b6047e00d805309f500de0588509023e006c01a80db20e6028c01b411fa89e05444624079a24e01e2020c02904c100060208000823b3a8400040838106000208dd1290001) (ReplayFast.packedGroup 6 0x740468091035a0014010814d00a6120c00d402180f2027c756401d864a2fe48648bf0802b0d2c08086c5023a0f9c05a80990039003e09380a9002a008408e805d0756003a010c0a9071a02bc06d83e90041009e00581270066009c059839f020200dc02b810d11da17b4291848b1dbe02a4021402780161e043be87fb00660c0419284bb256e0294414800d1dbe17e434183fd22820e5404b81df004e3332006c78101460c0404b8bf880170d2c0058065024e0034019802d01661ff47d3806f1c9d00b6019811500e200e41cf81c5021a21f401f8030801b0d2c03280048017018418d8301064a0d2c3be8351017a02443e487c70e721cdc0418c5f013a01b400687fd17f602940e4833d005a14745b585670d72194c07985990016181c07385c70d8e00f429e409da44e000a041c091113e01b42178101080a00cc0d6809d00bd018618d8301064a0d4403087c30f8a1f1c3b6873700d203040638ccf282230d404180b7113e0afc62f4083873e020c02b40c792361edc05b40c1812206b400580f30ca61ae205cc0b903dd00c6066801f00660464138821f006102c618b82cb0161000602c8087003e0002004c0fb08d601aa003c009000d008e0048022809b002402640bb801202ea04ec009013902be004811e8037002400d4031801200c203cc009022e01e202dc05b00f10176057805c817f056c03c409b8136039205ec09b018d02e60e78078801b003403c4089815e0222023c04700f102de04d83588167026c09840538012014a058c00901364a82056c9b300f102ae7ed80788153026c14640a7928201e200ac09b0029028e98f807881434aac03c409f8012026c94a4099813641ba04ac0a700f1024e0548078811f023c03c408d815a01e203fc09b013d01ee06e807880ef036403c4073801216ea037c0d300f10196004871880c7002403f8fb480c3016400f80048073002404d803300c20e7c0708098806b03e40ab81610069004e004803900c604bc00940278146009a030c0330739012601988c4808700cc2cb4041801202c201dc431007500f6019939c8033031400c40398012160201ac009031d001e04d8033000e4adc95980a50046040c76f85f9105244941fe9141004e4abc666402784a6046a011c09b000e027c0138c5e803300a401c80c900ea322c57880191902008c62280a10136052ca088951016d008e04d8019190200e4014807515e20324645800901be4de4347855f016e1b8460b8023035a041402f40198136001c014803900ea2bc40648c8b0012038405b9379274231140528019013e009e16280411c11006604d8029000e00e40648c8b0012037c03a8af101c202dc9bc8c4526ee2f7419e93a1014a1a3406388490636516c0e48b510ace4674329812301e6166407380770d8e171c1684001815e016400480870156040c013807f0032000401a403980660122014c029006600f401c80da807b026c03080b700ea2bc401e8c451062019460b82cb16a100f604d8061016e00f4051806f00ea2bc40148385070600e40218c8b011a3224003800901be09d41628b510ace01cc41481f502ba10c42fc8193209a2f72039c09b0012030c400818f1ea6060c737406f806600a2030c029244e00f201cc029007a018408083cd0071018604d8061188a02dc037807515e220c41658c1680df01846228b510126019604d8693007a028c00480df000e32249558b9f0086322c418810f2566165460b87790ef6098c18b81930f6a124c3c2874f17b9018601e804319160234004834127160b1483f94190af500a604d803d0012037c0218c8b011a012c029801b00c601349828205188a02dc34980291ec9012e0d6809b0012008c02f403d8136010c6458c89061e129c00480df1902462c4308759024a021401e8023035a012c02fcf9d00d23ed2025c01b00fe0134284804a807b026c0038c89094e0c3c640918b10c21d6409280852042305c00480df25562e7c0218c8b011a017c01e8061188a0d0415e938c80c3026c02f807515e23224640918b10ae3fa48108c17256602dc019839f0105017e04d807515e232246409021182e462c42b8fe9057e311495980b700af00cca27404381360024644807515e20ccc3728719008602dc04a8004809301a4002403f807e01ea022c333012900b60668004802706cc1154005800a03040b3801302f6393a009c05f01ae41d2002cef1008a01847278fb500263ed40e58f9b1bde001406581968027393c0e58f9b1bde026c00283e90aaa019475b9071108a0eb41f38f191e7a3ef4016853b041e004a022c045072a015c037809b009202dc09480531f81012608e9074808b02e47cd4013828e0124062804500263a24067807301661d543ab8109225902e6037804c816f031402240b58146240201ac09b0069011e46c80471cba034c70240b186d6010204cc28d11d9024e03a8af08123002406f408b8f061e5c82c407f80a6018c96c404d8a96006a004c0750012105c03f80c901162c44049808b00fe023400484170122026406480ed009a01e40f68bff118604445eb4093809a022c004807f011a024404c84170192031464988c302223132045c07f0116024c004808d0122026402680c51902230c0a58c4501430afc60b4093809a022c18180968117002403f808d0122026407680751612)) (q (ReplayFast.packedGroup 4 0x1ac3e38737001602442e380490245002e1aa800500160c9c589400b800a1f0c7f286e9162500263468b12800f03140038053009a01e4004400781720242002c00b000e031403c800f00220c941808005010e0d4c3e287c9012206d47f9875b0fe2023c03b80a5011a012c5fc80130019004600280870051003e002800f00320ccc35f807906021df43c18fe91fca05243e287c9012206d493693f123ee493c3b6875b0e72023c05f8095012603c42e485cd0d0a01ec02d802b0439003e03c807f013602440d68069001a39ea003c00b0066001c064800f0202011404d8ccf01160062007c00b000e031403f8033019201640358055001e0064180889f178a0294011400f80d61a349d080a5014e011c02082c50d51001e00380c5006604040148325012206d4050800e800f03141fb80b30976004421e80cd00ca00a43728325015a1df47f48091036a1e0c05087c517f21db40034011816603141fb8029064a025c027800f999a1294055400d817601e473c80510101002e00c800b001a0164043801f001a002c0438004801b002c013800f0166003403c8edf00a6017c0d68090801f009c00586c5001e41540e48edf0b5a17e41a280910022029483085f5046100460298079035a008403480670022372c9ee400f804e002c362800f002a) (q (ReplayFast.packedGroup 3 0x129c050900d009e2b5c00385f91dbe0d1415f92e509ee0224991895300e6030c0b487d9010a02c2003c005018a024400680070006002c004900d15ae028402784a70602153c1a98965237a43243e285990ca62c243b685ed0076113c8959039070602142468017006a0adc2aa802e801b000c01981ad00d2018a005c059010e007c0d68062801300145884001818a000c0008025000a0c0400483211b6e1f1458890c901ee2c22004c00515c9000e00280c500160024019800d0d1e1a34035800315c900360028b1280130314005800900d617940034009800a0024005c005018a2bc40028b1306f203143e18fe500fa) (ReplayFast.packedGroup 0 0x1d400280c515e2001406280030d8a0004048800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31516 : (runProg 6 (evenMask 217) (s31516,get4 s31516 0) p31516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 53] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6459 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6655 := (m.poolC false [51, 53] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h44 h60 h64 h76 h80 h92 h102 h103 h108 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s31516 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1145,Z4718,Z1145,Z1145⟩,⟨(R u103 Z2028 103),Z5571,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2843,(R (R Z6719 u24 24) u68 68),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4014 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1316,(R (R Z4870 u38 38) u102 102),Z1316,Z1316⟩,⟨(R u109 Z2315 109),(R (R Z5718 u38 38) u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2998 u124 124),(R (R Z7016 u44 44) u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u14 Z478 14),Z4346,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5272,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2516 113),(R Z5974 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3261,(R Z7509 u24 24),Z3261,Z3261⟩⟩,⟨⟨Z953,(R (R Z4518 u38 38) u102 102),Z953,Z953⟩,⟨Z1736,Z5431,Z1736,Z1736⟩,⟨(R Z2679 u124 124),(R Z6448 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3467,(R (R Z7741 u44 44) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3773,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1186,Z4784,Z1186,Z1186⟩,⟨Z2073,Z5606,Z2073,Z2073⟩,⟨Z2879,(R Z6809 u68 68),Z2879,Z2879⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4047,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1381 u28 28),Z5197,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5745,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3044,(R (R (R Z7111 u24 24) u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4399,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1554 29),Z5299,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2550 113),(R Z6019 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3316 u124 124),(R Z7560 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z992,Z4546,Z992,Z992⟩,⟨(R u103 Z1797 103),Z5457,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2745,(R (R Z6543 u44 44) u108 108),Z2745,Z2745⟩,⟨Z3536,(R (R Z7799 u44 44) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1236,Z4814,Z1236,Z1236⟩,⟨(R Z2157 u44 44),Z5652,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u49 Z2913 49),(R Z6858 u68 68),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4226,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u92 Z1444 92),Z5223,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5782,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7172 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4442,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1592 93),Z5335,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2588 49),Z6148,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3351,Z7620,Z3351,Z3351⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4598 u38 38) u102 102),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1834,Z5499,Z1834,Z1834⟩,⟨(R Z2784 u102 102),Z6592,(R Z2784 u102 102),(R Z2784 u102 102)⟩,⟨Z3613,(R (R (R Z7832 u44 44) u64 64) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3878,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1253,(R (R Z4840 u38 38) u102 102),Z1253,Z1253⟩,⟨Z2229,Z5688,Z2229,Z2229⟩,⟨(R u60 Z2961 60),(R (R Z6905 u24 24) u74 74),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z382,(R (R Z4278 u38 38) u102 102),Z382,Z382⟩,⟨(R u93 Z1485 93),Z5247,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2476 80),(R (R Z5813 u38 38) u102 102),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3208,(R (R Z7335 u24 24) u75 75),Z3208,Z3208⟩⟩,⟨⟨Z920,(R (R Z4479 u38 38) u102 102),Z920,Z920⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5377,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u60 Z2639 60),Z6392,(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3412,(R (R (R Z7669 u24 24) u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R Z1117 u24 24),Z4654,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1917 109),Z5536,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2818,(R (R Z6636 u44 44) u108 108),Z2818,Z2818⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1160,Z4732,Z1160,Z1160⟩,⟨Z2048,Z5579,Z2048,Z2048⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6736 u24 24) u68 68),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z255 14),Z4022,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1330 u28 28),(R (R Z4875 u38 38) u102 102),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2319 109),(R (R Z5723 u38 38) u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3003 60),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z528,Z4361,Z528,Z528⟩,⟨(R u29 Z1507 29),(R (R Z5278 u38 38) u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2521 113),(R (R Z5984 u24 24) u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3294,(R Z7530 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z960,Z4527,Z960,Z960⟩,⟨Z1758,Z5436,Z1758,Z1758⟩,⟨(R u49 Z2688 49),(R (R (R Z6466 u24 24) u44 44) u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3493,(R (R Z7749 u44 44) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1196,(R (R Z4790 u38 38) u102 102),Z1196,Z1196⟩,⟨(R u45 Z2084 45),Z5612,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2883,(R (R Z6817 u64 64) u68 68),Z2883,Z2883⟩⟩,⟨⟨Z305,Z4200,Z305,Z305⟩,⟨(R Z1385 u28 28),Z5203,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2356 109),Z5752,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3048 u124 124),(R Z7136 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4408,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),Z5305,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2554 113),Z6030,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3320,(R Z7572 u24 24),Z3320,Z3320⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z4552,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R u103 Z1808 103),Z5463,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2757 u38 38),Z6556,(R Z2757 u38 38),(R Z2757 u38 38)⟩,⟨Z3560,Z7803,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3858,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1240,Z4821,Z1240,Z1240⟩,⟨(R Z2183 u108 108),Z5658,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2928 113),(R (R (R Z6864 u44 44) u68 68) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4234,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u92 (R u76 Z1451 76) 92),Z5229,(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u109 Z2421 109),(R (R Z5797 u38 38) u102 102),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7236 u24 24) u74 74),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4450,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1604,Z5350,Z1604,Z1604⟩,⟨(R u113 Z2603 113),(R Z6204 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3357,(R (R (R Z7645 u24 24) u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4603 u38 38) u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,Z5515,Z1845,Z1845⟩,⟨Z2789,(R (R Z6604 u44 44) u108 108),Z2789,Z2789⟩,⟨Z3617,(R Z7839 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3882,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u29 Z1266 29),Z4847,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2238 u75 75) u108 108),Z5696,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z2978,(R Z6959 u24 24),Z2978,Z2978⟩⟩,⟨⟨(R u80 Z393 80),Z4306,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u93 Z1489 93),Z5254,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2490 49),Z5846,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3233 u64 64),(R Z7362 u75 75),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z926,Z4497,Z926,Z926⟩,⟨(R u92 (R u80 Z1651 80) 92),(R (R Z5385 u38 38) u102 102),(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨Z2647,Z6412,Z2647,Z2647⟩,⟨Z3427,(R Z7673 u24 24),Z3427,Z3427⟩⟩,⟨⟨Z1125,Z4671,Z1125,Z1125⟩,⟨(R u103 Z2010 103),(R (R Z5542 u38 38) u102 102),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2822,(R (R Z6642 u44 44) u108 108),Z2822,Z2822⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1169 u24 24),Z4773,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z2053 u38 38) u39 39),Z5594,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2868,(R (R (R Z6767 u24 24) u68 68) u75 75),Z2868,Z2868⟩⟩,⟨⟨(R u14 Z264 14),Z4028,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u92 Z1346 92),Z4894,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 Z2323 109),Z5734,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3008 60),(R (R Z7056 u24 24) u75 75),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R Z533 u12 12),Z4368,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1527 93),(R (R Z5283 u38 38) u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2526 49),(R Z6000 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3305,(R (R Z7546 u44 44) u108 108),Z3305,Z3305⟩⟩,⟨⟨Z979,Z4532,Z979,Z979⟩,⟨Z1762,Z5441,Z1762,Z1762⟩,⟨(R u113 Z2714 113),(R Z6480 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3500,(R (R Z7769 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1200,Z4800,Z1200,Z1200⟩,⟨(R u109 Z2115 109),(R (R Z5620 u38 38) u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2887,(R (R Z6827 u24 24) u68 68),Z2887,Z2887⟩⟩,⟨⟨Z317,Z4206,Z317,Z317⟩,⟨(R u92 Z1393 92),Z5210,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2382,(R (R Z5757 u38 38) u102 102),Z2382,Z2382⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7151 u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z776 u75 75),Z4418,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u29 Z1568 29),Z5312,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2558 113),Z6070,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3327,(R (R Z7577 u24 24) u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u92 Z1020 92),Z4568,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1819,Z5472,Z1819,Z1819⟩,⟨Z2769,(R Z6567 u64 64),Z2769,Z2769⟩,⟨Z3572,(R (R Z7818 u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3864,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1244,Z4828,Z1244,Z1244⟩,⟨(R Z2187 u74 74),(R (R Z5663 u38 38) u102 102),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2942,(R Z6869 u68 68),Z2942,Z2942⟩⟩,⟨⟨Z357,Z4250,Z357,Z357⟩,⟨(R u29 Z1468 29),Z5234,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2435,(R (R Z5802 u38 38) u102 102),Z2435,Z2435⟩,⟨(R Z3182 u64 64),(R (R (R Z7272 u44 44) u74 74) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4463,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5364 u38 38) u102 102),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2613 113),Z6352,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3382,(R (R (R Z7660 u24 24) u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4608 u38 38) u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5523 u38 38) u102 102),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2796,Z6616,Z2796,Z2796⟩,⟨Z3632,(R Z7847 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3886,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1286 93),Z4852,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2297 45),Z5707,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2990,(R Z6979 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z408 1),Z4324,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1493 93),(R (R Z5259 u38 38) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),Z5864,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3242,(R (R (R (R Z7382 u44 44) u64 64) u75 75) u108 108),Z3242,Z3242⟩⟩,⟨⟨Z931,Z4507,Z931,Z931⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5403,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2666,(R (R Z6424 u44 44) u108 108),Z2666,Z2666⟩,⟨Z3455,(R Z7678 u24 24),Z3455,Z3455⟩⟩,⟨⟨Z1133,Z4680,Z1133,Z1133⟩,⟨(R u103 Z2019 103),(R (R Z5552 u38 38) u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2829 103),(R (R (R Z6651 u44 44) u64 64) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1173 u24 24),Z4779,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2063 103),Z5601,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2874,(R Z6801 u68 68),Z2874,Z2874⟩⟩,⟨⟨(R Z294 u78 78),Z4042,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1374,Z4900,Z1374,Z1374⟩,⟨(R u109 Z2328 109),Z5739,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3038,(R Z7094 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4386 u38 38) u102 102),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1533 93),Z5294,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2530 49),(R Z6008 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3312 u124 124),(R (R (R Z7551 u44 44) u64 64) u108 108),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨Z985,Z4536,Z985,Z985⟩,⟨(R Z1788 u39 39),Z5448,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2734,Z6536,Z2734,Z2734⟩,⟨Z3524,(R (R Z7780 u44 44) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1231,Z4806,Z1231,Z1231⟩,⟨(R u109 Z2128 109),Z5638,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2891,(R (R Z6847 u64 64) u68 68),Z2891,Z2891⟩⟩,⟨⟨Z332,(R (R Z4217 u38 38) u102 102),Z332,Z332⟩,⟨(R Z1412 u75 75),Z5216,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u45 Z2394 45),Z5772,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),Z7158,(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨(R u80 Z812 80),Z4426,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1582 93),Z5322,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2578 49),Z6120,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3335,(R (R Z7612 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u92 Z1033 92),(R (R Z4593 u38 38) u102 102),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1825,(R (R Z5477 u38 38) u102 102),Z1825,Z1825⟩,⟨Z2778,(R (R Z6575 u44 44) u108 108),Z2778,Z2778⟩,⟨Z3578,(R (R Z7824 u44 44) u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1249,Z4834,Z1249,Z1249⟩,⟨Z2209,(R (R Z5674 u38 38) u102 102),Z2209,Z2209⟩,⟨(R u60 Z2950 60),(R (R Z6882 u64 64) u68 68),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4260,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1476 29),Z5242,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z5807 u38 38) u102 102),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3199,(R (R Z7308 u24 24) u75 75),Z3199,Z3199⟩⟩,⟨⟨Z898,Z4470,Z898,Z898⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5369,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u113 Z2617 113),Z6378,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3393,(R Z7665 u24 24),Z3393,Z3393⟩⟩,⟨⟨Z1102,(R (R Z4618 u38 38) u102 102),Z1102,Z1102⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨(R Z2810 u39 39),(R (R Z6631 u44 44) u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3998,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1299 93),(R (R Z4859 u38 38) u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2304 45),Z5712,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z2994 u124 124),(R (R Z7009 u44 44) u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4334 u38 38) u102 102),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1499 93),Z5264,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),(R Z5958 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3255,Z7498,Z3255,Z3255⟩⟩,⟨⟨Z936,Z4513,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5420,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2675 u124 124),Z6436,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3462,(R (R Z7686 u24 24) u64 64),Z3462,Z3462⟩⟩,⟨⟨Z1140,Z4692,Z1140,Z1140⟩,⟨(R u103 Z2024 103),(R (R Z5557 u38 38) u102 102),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2833 103),Z6660,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3724,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1146,Z4719,Z1146,Z1146⟩,⟨(R u103 Z2029 103),Z5573,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2846,(R (R (R Z6724 u44 44) u68 68) u108 108),Z2846,Z2846⟩⟩,⟨⟨Z244,(R (R Z4015 u38 38) u102 102),Z244,Z244⟩,⟨Z1317,(R (R Z4871 u38 38) u102 102),Z1317,Z1317⟩,⟨(R u109 Z2316 109),(R (R Z5719 u38 38) u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2999,(R (R Z7017 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R Z483 u12 12),Z4348,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1504 29),Z5273,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2517 113),(R Z5976 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3263,(R Z7510 u24 24),Z3263,Z3263⟩⟩,⟨⟨Z954,(R (R Z4519 u38 38) u102 102),Z954,Z954⟩,⟨Z1752,Z5432,Z1752,Z1752⟩,⟨(R Z2680 u124 124),(R Z6456 u24 24),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3488,Z7743,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1190,Z4787,Z1190,Z1190⟩,⟨Z2075,Z5607,Z2075,Z2075⟩,⟨Z2880,(R (R (R Z6811 u44 44) u68 68) u108 108),Z2880,Z2880⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4190,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R Z1382 u28 28),Z5198,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2335 45),Z5746,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3045,(R Z7112 u24 24),Z3045,Z3045⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4400,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1555 29),Z5301,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2551 113),(R Z6020 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3317,(R Z7563 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z993,Z4547,Z993,Z993⟩,⟨(R u103 Z1798 103),Z5458,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2747,(R (R Z6544 u44 44) u108 108),Z2747,Z2747⟩,⟨Z3538,(R (R Z7800 u44 44) u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3830,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1237,Z4815,Z1237,Z1237⟩,⟨(R Z2159 u44 44),Z5653,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2916,(R Z6861 u68 68),Z2916,Z2916⟩⟩,⟨⟨(R u103 Z342 103),Z4230,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u92 (R u76 Z1445 76) 92),Z5224,(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u109 Z2411 109),Z5784,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7176 u24 24) u74 74) u75 75),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z830,Z4446,Z830,Z830⟩,⟨(R u93 Z1593 93),Z5341,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2590 49),(R Z6166 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3352,(R Z7622 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4599 u38 38) u102 102),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1837,Z5501,Z1837,Z1837⟩,⟨(R Z2785 u102 102),Z6596,(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3614,Z7833,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z147,Z3879,Z147,Z147⟩,⟨Z1254,Z4842,Z1254,Z1254⟩,⟨Z2232,Z5689,Z2232,Z2232⟩,⟨(R u60 Z2962 60),(R (R Z6920 u24 24) u75 75),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 Z387 80),(R (R Z4280 u38 38) u102 102),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u93 Z1486 93),Z5248,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2477 80),(R (R Z5816 u38 38) u102 102),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3209,(R (R (R (R Z7336 u24 24) u44 44) u75 75) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z921,Z4486,Z921,Z921⟩,⟨(R u80 Z1646 80),Z5380,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u60 Z2643 60),Z6396,(R u60 Z2643 60),(R u60 Z2643 60)⟩,⟨Z3417,(R (R (R Z7670 u24 24) u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R Z1119 u24 24),Z4656,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2004 103),Z5537,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2819 103),(R (R Z6638 u44 44) u108 108),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1161,Z4768,Z1161,Z1161⟩,⟨Z2049,Z5580,Z2049,Z2049⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6746 u68 68),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z258 14),Z4023,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u92 Z1335 92),Z4884,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2320 109),(R (R Z5724 u38 38) u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3004 60),(R Z7030 u64 64),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z529,Z4362,Z529,Z529⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5279 u38 38) u102 102),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2523 49),(R Z5992 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3298,(R (R Z7532 u44 44) u108 108),Z3298,Z3298⟩⟩,⟨⟨Z962,Z4529,Z962,Z962⟩,⟨(R Z1759 u102 102),Z5437,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2693 49),(R (R (R Z6468 u24 24) u44 44) u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3495,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1197,Z4794,Z1197,Z1197⟩,⟨(R u45 Z2089 45),Z5613,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2884,(R (R Z6821 u24 24) u68 68),Z2884,Z2884⟩⟩,⟨⟨Z306,Z4201,Z306,Z306⟩,⟨(R u92 Z1388 92),Z5204,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2358 109),(R (R Z5754 u38 38) u102 102),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3049 u124 124),(R (R Z7145 u44 44) u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4414,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),Z5306,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2555 113),Z6032,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3321,(R Z7574 u24 24),Z3321,Z3321⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),(R (R Z4553 u38 38) u102 102),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R u103 Z1809 103),(R (R Z5464 u38 38) u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2759 u38 38),Z6560,(R Z2759 u38 38),(R Z2759 u38 38)⟩,⟨Z3563,(R Z7807 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1241,Z4824,Z1241,Z1241⟩,⟨(R (R Z2184 u74 74) u108 108),Z5659,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u113 Z2933 113),(R (R (R Z6866 u44 44) u68 68) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z347,Z4238,Z347,Z347⟩,⟨(R u92 (R u76 Z1453 76) 92),Z5230,(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5798 u38 38) u102 102),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3158,(R (R (R Z7237 u24 24) u64 64) u74 74),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4452,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,Z5352,Z1606,Z1606⟩,⟨(R u113 Z2604 113),(R (R (R Z6206 u44 44) u74 74) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3359,(R (R Z7651 u24 24) u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4604 u38 38) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,Z5516,Z1847,Z1847⟩,⟨Z2791,Z6606,Z2791,Z2791⟩,⟨Z3618,(R Z7841 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z164,Z3883,Z164,Z164⟩,⟨(R u29 Z1267 29),Z4848,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2239 u75 75) u108 108),Z5700,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z2979,(R Z6974 u24 24),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z394 80),Z4317,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1490 93),Z5256,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),Z5848,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3234 u64 64),(R (R Z7369 u64 64) u75 75),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z927,Z4498,Z927,Z927⟩,⟨(R u80 Z1652 80),(R (R Z5389 u38 38) u102 102),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u60 Z2648 60),Z6416,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3451,(R Z7674 u24 24),Z3451,Z3451⟩⟩,⟨⟨Z1127,Z4674,Z1127,Z1127⟩,⟨(R u103 Z2013 103),Z5546,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2823 103),(R (R Z6644 u44 44) u108 108),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1170 u24 24),Z4774,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2056 u38 38),Z5596,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2870,(R (R Z6770 u68 68) u75 75),Z2870,Z2870⟩⟩,⟨⟨(R Z270 u38 38),Z4030,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u92 Z1348 92),Z4896,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 Z2324 109),Z5736,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3009 60),(R Z7059 u75 75),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z534 u12 12),Z4374,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1528 93),(R (R Z5284 u38 38) u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2527 49),(R (R (R Z6002 u44 44) u68 68) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3306,(R (R Z7547 u44 44) u108 108),Z3306,Z3306⟩⟩,⟨⟨Z980,Z4533,Z980,Z980⟩,⟨(R Z1763 u102 102),Z5442,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2719 113),(R Z6484 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3505,Z7771,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3816,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1228,Z4801,Z1228,Z1228⟩,⟨(R u109 Z2116 109),(R (R Z5621 u38 38) u102 102),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2888,(R (R (R Z6828 u24 24) u64 64) u68 68),Z2888,Z2888⟩⟩,⟨⟨(R Z323 u39 39),Z4210,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u92 Z1395 92),Z5211,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2383 45),(R (R Z5759 u38 38) u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z7153 u44 44) u108 108),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4420,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1569 29),Z5314,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2574,Z6072,Z2574,Z2574⟩,⟨Z3328,Z7591,Z3328,Z3328⟩⟩,⟨⟨(R u92 Z1024 92),Z4575,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1821,(R (R Z5474 u38 38) u102 102),Z1821,Z1821⟩,⟨Z2771,(R Z6568 u64 64),Z2771,Z2771⟩,⟨Z3574,(R (R Z7820 u44 44) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1246,(R (R Z4829 u38 38) u102 102),Z1246,Z1246⟩,⟨(R (R Z2188 u74 74) u108 108),Z5667,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2946,(R Z6871 u68 68),Z2946,Z2946⟩⟩,⟨⟨Z360,Z4252,Z360,Z360⟩,⟨(R u29 Z1472 29),Z5236,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z5803 u38 38) u102 102),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3195,(R (R (R Z7273 u44 44) u74 74) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4466,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5366,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2614 113),(R Z6356 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3384,(R Z7661 u24 24),Z3384,Z3384⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z4614 u38 38) u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5526,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2802,Z6620,Z2802,Z2802⟩,⟨Z3633,(R Z7851 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z3939 u38 38) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),Z4854,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2298 45),(R (R Z5708 u38 38) u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2991,(R Z6980 u24 24),Z2991,Z2991⟩⟩,⟨⟨(R u1 Z420 1),Z4325,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1495 93),Z5261,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2509 113),Z5868,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3243,(R Z7489 u24 24),Z3243,Z3243⟩⟩,⟨⟨Z932,Z4510,Z932,Z932⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5408,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2667,Z6426,Z2667,Z2667⟩,⟨Z3456,(R (R Z7681 u24 24) u64 64),Z3456,Z3456⟩⟩,⟨⟨Z1134,Z4686,Z1134,Z1134⟩,⟨(R u103 Z2021 103),(R (R Z5553 u38 38) u102 102),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2830 103),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1180,Z4780,Z1180,Z1180⟩,⟨(R u103 Z2064 103),Z5602,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2875,(R Z6803 u68 68),Z2875,Z2875⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4043,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1375,Z4903,Z1375,Z1375⟩,⟨Z2329,Z5741,Z2329,Z2329⟩,⟨Z3041,(R Z7095 u24 24),Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4387 u38 38) u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1535 93),Z5296,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2531 49),(R Z6011 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3313 u124 124),Z7552,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z986,Z4537,Z986,Z986⟩,⟨Z1789,Z5449,Z1789,Z1789⟩,⟨Z2736,Z6538,Z2736,Z2736⟩,⟨Z3527,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1233,Z4808,Z1233,Z1233⟩,⟨Z2133,Z5643,Z2133,Z2133⟩,⟨Z2892,(R (R (R Z6849 u44 44) u68 68) u108 108),Z2892,Z2892⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4218 u38 38) u102 102),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u92 Z1440 92),Z5218,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u45 Z2395 45),Z5777,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3105,(R Z7162 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4427,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1583 93),Z5326,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2579 49),(R Z6124 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3337,(R (R Z7613 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R Z1038 u68 68),(R (R Z4595 u38 38) u102 102),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1828,(R (R Z5479 u38 38) u102 102),Z1828,Z1828⟩,⟨(R Z2781 u102 102),(R (R Z6576 u44 44) u108 108),(R Z2781 u102 102),(R Z2781 u102 102)⟩,⟨Z3589,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1250,Z4836,Z1250,Z1250⟩,⟨(R Z2210 u44 44),(R (R Z5675 u38 38) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2953,(R Z6889 u24 24),Z2953,Z2953⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4266,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1477 29),Z5243,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z5809 u38 38) u102 102),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3205,(R Z7323 u75 75),Z3205,Z3205⟩⟩,⟨⟨Z906,Z4471,Z906,Z906⟩,⟨(R u92 Z1639 92),Z5371,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2626,Z6380,Z2626,Z2626⟩,⟨Z3395,(R (R Z7666 u24 24) u64 64),Z3395,Z3395⟩⟩,⟨⟨Z1105,(R (R Z4619 u38 38) u102 102),Z1105,Z1105⟩,⟨(R (R Z1894 u38 38) u39 39),Z5532,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2815,(R (R Z6632 u44 44) u108 108),Z2815,Z2815⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4002,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,Z4866,Z1304,Z1304⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5713,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z2995 u124 124),Z7010,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4335 u38 38) u102 102),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1500,Z5266,Z1500,Z1500⟩,⟨(R u113 Z2513 113),(R Z5960 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3258,(R Z7500 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z941,Z4514,Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5422 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2676 u124 124),Z6440,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3463,(R (R Z7687 u24 24) u64 64),Z3463,Z3463⟩⟩,⟨⟨Z1142,Z4702,Z1142,Z1142⟩,⟨(R u103 Z2025 103),(R (R Z5558 u38 38) u102 102),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2835,(R Z6672 u64 64),Z2835,Z2835⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3733,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1147,Z4730,Z1147,Z1147⟩,⟨Z2030,Z5576,Z2030,Z2030⟩,⟨Z2852,(R Z6729 u68 68),Z2852,Z2852⟩⟩,⟨⟨Z247,(R (R Z4016 u38 38) u102 102),Z247,Z247⟩,⟨Z1327,(R (R Z4872 u38 38) u102 102),Z1327,Z1327⟩,⟨(R u109 Z2317 109),(R (R Z5720 u38 38) u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3000 60),(R (R Z7019 u44 44) u108 108),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z524,Z4350,Z524,Z524⟩,⟨(R u29 Z1505 29),Z5275,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2518 113),(R Z5978 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3292,(R (R Z7511 u24 24) u64 64),Z3292,Z3292⟩⟩,⟨⟨Z955,(R (R Z4520 u38 38) u102 102),Z955,Z955⟩,⟨Z1753,Z5433,Z1753,Z1753⟩,⟨(R u49 Z2682 49),(R Z6459 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3489,(R Z7747 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,Z4788,Z1193,Z1193⟩,⟨(R Z2082 u102 102),(R (R Z5608 u38 38) u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2881,(R Z6813 u68 68),Z2881,Z2881⟩⟩,⟨⟨Z300,Z4194,Z300,Z300⟩,⟨(R Z1383 u28 28),(R (R Z5199 u38 38) u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5748,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3046 u124 124),(R Z7116 u24 24),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4402,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1556 29),Z5302,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2552 113),(R Z6024 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3318,(R Z7566 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z999,Z4550,Z999,Z999⟩,⟨Z1799,Z5459,Z1799,Z1799⟩,⟨Z2749,Z6548,Z2749,Z2749⟩,⟨Z3540,(R (R Z7801 u44 44) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3835,Z88,Z88⟩,⟨Z1238,(R (R Z4817 u38 38) u102 102),Z1238,Z1238⟩,⟨Z2170,(R (R Z5654 u38 38) u102 102),Z2170,Z2170⟩,⟨(R u113 Z2921 113),(R (R Z6862 u64 64) u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4231,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R (R Z5226 u38 38) u102 102),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5788,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7215 u24 24) u74 74),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4447,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),Z5345,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2591 49),(R Z6184 u74 74),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3353,(R Z7626 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4601 u38 38) u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1839 u44 44),Z5502,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2786 u102 102),(R Z6600 u64 64),(R Z2786 u102 102),(R Z2786 u102 102)⟩,⟨Z3615,Z7834,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z160,Z3880,Z160,Z160⟩,⟨(R u29 Z1255 29),Z4844,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2236 u108 108),Z5693,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2964,(R Z6947 u24 24),Z2964,Z2964⟩⟩,⟨⟨(R u80 Z388 80),Z4290,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1487 93),(R (R Z5249 u38 38) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2481 80),Z5838,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3211,(R (R Z7339 u24 24) u75 75),Z3211,Z3211⟩⟩,⟨⟨Z922,Z4492,Z922,Z922⟩,⟨(R u92 (R u80 Z1649 80) 92),Z5381,(R u92 (R u80 Z1649 80) 92),(R u92 (R u80 Z1649 80) 92)⟩,⟨(R u60 Z2645 60),(R Z6398 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3420,(R (R (R Z7671 u24 24) u44 44) u108 108),Z3420,Z3420⟩⟩,⟨⟨Z1122,Z4666,Z1122,Z1122⟩,⟨(R u103 Z2007 103),Z5540,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2820,(R (R Z6639 u44 44) u108 108),Z2820,Z2820⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1164,Z4769,Z1164,Z1164⟩,⟨Z2050,Z5587,Z2050,Z2050⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z6763 u64 64) u68 68) u74 74),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z259,Z4026,Z259,Z259⟩,⟨(R u92 Z1337 92),Z4887,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 Z2321 109),Z5732,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 Z3005 60),(R Z7035 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z530,Z4364,Z530,Z530⟩,⟨(R u29 Z1509 29),(R (R Z5280 u38 38) u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2524 49),(R Z5996 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3299,(R Z7538 u64 64),Z3299,Z3299⟩⟩,⟨⟨Z967,Z4530,Z967,Z967⟩,⟨(R Z1760 u102 102),Z5438,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2708 113),(R Z6472 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3496,(R Z7758 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1198,Z4795,Z1198,Z1198⟩,⟨(R u45 Z2096 45),Z5615,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2885,(R (R (R (R Z6822 u24 24) u44 44) u68 68) u108 108),Z2885,Z2885⟩⟩,⟨⟨Z308,Z4202,Z308,Z308⟩,⟨(R u92 Z1390 92),Z5206,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2361 109),(R (R Z5755 u38 38) u102 102),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3050 u124 124),Z7146,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4415,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1566 29),Z5308,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2556 113),Z6052,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3323,(R Z7575 u24 24),Z3323,Z3323⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (R Z4555 u38 38) u102 102),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1815,Z5469,Z1815,Z1815⟩,⟨Z2762,Z6564,Z2762,Z2762⟩,⟨Z3564,(R Z7811 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1242,Z4825,Z1242,Z1242⟩,⟨(R (R Z2185 u74 74) u108 108),Z5661,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u113 Z2934 113),(R (R (R Z6867 u44 44) u68 68) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z353,Z4246,Z353,Z353⟩,⟨(R u92 (R u76 Z1456 76) 92),Z5231,(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5800 u38 38) u102 102),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3180 u64 64),(R (R Z7264 u64 64) u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4454,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5358,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2605 113),(R Z6244 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3372,(R (R (R Z7653 u24 24) u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4606 u38 38) u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1856,Z5521,Z1856,Z1856⟩,⟨Z2792,Z6608,Z2792,Z2792⟩,⟨Z3619,(R Z7842 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3884,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1278,Z4849,Z1278,Z1278⟩,⟨(R (R Z2240 u75 75) u108 108),Z5701,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z2982,(R (R (R Z6975 u24 24) u44 44) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u80 Z399 80),Z4318,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u93 Z1491 93),Z5257,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2506 113),Z5853,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3235 u64 64),(R (R (R Z7370 u44 44) u75 75) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z928,Z4500,Z928,Z928⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5398,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2651,Z6420,Z2651,Z2651⟩,⟨Z3452,(R Z7675 u24 24),Z3452,Z3452⟩⟩,⟨⟨Z1128,Z4678,Z1128,Z1128⟩,⟨(R u103 Z2015 103),Z5549,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2827 103),(R (R Z6648 u44 44) u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1171 u24 24),(R (R Z4775 u38 38) u102 102),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2061 103),Z5598,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2871,(R (R Z6794 u24 24) u68 68),Z2871,Z2871⟩⟩,⟨⟨Z276,Z4032,Z276,Z276⟩,⟨(R Z1358 u74 74),Z4897,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2325 109),Z5737,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3018,(R Z7060 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R Z535 u12 12),Z4378,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1530 93),Z5292,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z6004 u44 44) u68 68) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3310,(R (R Z7548 u44 44) u108 108),Z3310,Z3310⟩⟩,⟨⟨Z983,Z4534,Z983,Z983⟩,⟨Z1765,Z5443,Z1765,Z1765⟩,⟨(R u113 Z2720 113),(R Z6488 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3512,(R (R Z7776 u44 44) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1229,Z4802,Z1229,Z1229⟩,⟨(R u109 Z2121 109),(R (R Z5624 u38 38) u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2889,(R (R (R Z6841 u44 44) u68 68) u108 108),Z2889,Z2889⟩⟩,⟨⟨Z329,Z4212,Z329,Z329⟩,⟨Z1401,Z5212,Z1401,Z1401⟩,⟨(R u45 Z2385 45),(R (R Z5760 u38 38) u102 102),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R Z7155 u44 44) u108 108),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4422,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1580 93),Z5316,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2575,(R (R Z6074 u44 44) u108 108),Z2575,Z2575⟩,⟨Z3331,(R (R Z7605 u44 44) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u92 Z1026 92),Z4587,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1822,(R (R Z5475 u38 38) u102 102),Z1822,Z1822⟩,⟨Z2773,Z6572,Z2773,Z2773⟩,⟨Z3575,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1247,Z4831,Z1247,Z1247⟩,⟨Z2189,Z5670,Z2189,Z2189⟩,⟨(R u60 Z2947 60),(R (R Z6873 u64 64) u68 68),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z366,Z4254,Z366,Z366⟩,⟨(R u29 Z1473 29),Z5237,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z5805 u38 38) u102 102),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3196,(R (R (R Z7275 u44 44) u74 74) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z883,Z4467,Z883,Z883⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5367,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2615 113),Z6368,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3385,(R Z7662 u24 24),Z3385,Z3385⟩⟩,⟨⟨Z1091,(R (R Z4615 u38 38) u102 102),Z1091,Z1091⟩,⟨(R (R Z1869 u68 68) u108 108),Z5527,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2805,(R Z6628 u64 64),Z2805,Z2805⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3982,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1292 93),Z4857,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2300 45),Z5710,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2992,(R (R Z6981 u24 24) u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z452 65),Z4326,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1496 93),Z5262,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2510 113),(R Z5954 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3244,(R (R Z7494 u44 44) u108 108),Z3244,Z3244⟩⟩,⟨⟨Z933,Z4511,Z933,Z933⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5410,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2670,Z6428,Z2670,Z2670⟩,⟨Z3458,(R Z7683 u24 24),Z3458,Z3458⟩⟩,⟨⟨Z1135,Z4690,Z1135,Z1135⟩,⟨(R u103 Z2022 103),(R (R Z5554 u38 38) u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2831,Z6655,Z2831,Z2831⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3765,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1181,Z4782,Z1181,Z1181⟩,⟨(R u103 Z2065 103),Z5603,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2876,(R (R Z6805 u64 64) u68 68),Z2876,Z2876⟩⟩,⟨⟨(R Z296 u102 102),Z4044,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1378,Z5195,Z1378,Z1378⟩,⟨(R u45 Z2330 45),Z5742,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3042,(R Z7106 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4388 u38 38) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1552 u78 78),Z5297,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2532 49),(R Z6012 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3314,Z7554,Z3314,Z3314⟩⟩,⟨⟨Z988,Z4538,Z988,Z988⟩,⟨(R Z1791 u39 39),Z5452,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2738,Z6540,Z2738,Z2738⟩,⟨Z3528,(R (R Z7797 u44 44) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1234,Z4811,Z1234,Z1234⟩,⟨Z2136,Z5645,Z2136,Z2136⟩,⟨(R u49 Z2895 49),(R (R Z6855 u64 64) u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4219 u38 38) u102 102),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u92 Z1441 92),Z5220,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u45 Z2398 45),Z5779,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7166 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4434 u38 38) u102 102),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1590 93),Z5329,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2586 49),Z6138,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3339,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z1042,(R (R Z4596 u38 38) u102 102),Z1042,Z1042⟩,⟨Z1830,(R (R Z5480 u38 38) u102 102),Z1830,Z1830⟩,⟨Z2782,Z6580,Z2782,Z2782⟩,⟨Z3591,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1251,Z4837,Z1251,Z1251⟩,⟨(R Z2211 u44 44),(R (R Z5676 u38 38) u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z2958 60),Z6899,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4270,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5245,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u80 Z2470 80),(R (R Z5810 u38 38) u102 102),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3206,(R Z7324 u75 75),Z3206,Z3206⟩⟩,⟨⟨Z907,Z4476,Z907,Z907⟩,⟨(R u80 Z1640 80),Z5372,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2628,Z6384,Z2628,Z2628⟩,⟨Z3397,(R (R (R Z7667 u24 24) u44 44) u108 108),Z3397,Z3397⟩⟩,⟨⟨Z1114,(R (R Z4620 u38 38) u102 102),Z1114,Z1114⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5533 u38 38) u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2816 103),(R (R Z6634 u44 44) u108 108),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4006,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,Z4867,Z1307,Z1307⟩,⟨(R u109 Z2313 109),Z5715,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2996 u124 124),Z7014,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u14 Z476 14),Z4342,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1501 29),Z5267,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),(R (R Z5964 u68 68) u74 74),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3259,(R (R (R Z7505 u24 24) u44 44) u108 108),Z3259,Z3259⟩⟩,⟨⟨Z942,Z4515,Z942,Z942⟩,⟨Z1712,Z5425,Z1712,Z1712⟩,⟨Z2677,Z6444,Z2677,Z2677⟩,⟨Z3464,(R (R Z7734 u44 44) u108 108),Z3464,Z3464⟩⟩,⟨⟨Z1143,Z4706,Z1143,Z1143⟩,⟨(R u103 Z2026 103),Z5567,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2840,(R Z6688 u64 64),Z2840,Z2840⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1148,Z4731,Z1148,Z1148⟩,⟨Z2047,Z5577,Z2047,Z2047⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6730 u64 64) u68 68),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z249 14),Z4021,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1329 u28 28),(R (R Z4874 u38 38) u102 102),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2318 109),(R (R Z5721 u38 38) u102 102),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3002 60),(R (R Z7020 u44 44) u108 108),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z525,Z4354,Z525,Z525⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5276,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2519 113),(R Z5980 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3293,(R (R Z7524 u44 44) u108 108),Z3293,Z3293⟩⟩,⟨⟨Z959,Z4526,Z959,Z959⟩,⟨Z1754,(R (R Z5434 u38 38) u102 102),Z1754,Z1754⟩,⟨(R u49 Z2687 49),(R Z6464 u24 24),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3491,(R (R Z7748 u44 44) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3794,Z35,Z35⟩,⟨Z1195,Z4789,Z1195,Z1195⟩,⟨Z2083,Z5610,Z2083,Z2083⟩,⟨Z2882,(R Z6815 u68 68),Z2882,Z2882⟩⟩,⟨⟨Z302,Z4198,Z302,Z302⟩,⟨(R Z1384 u28 28),Z5201,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5749,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3047 u124 124),(R (R Z7117 u24 24) u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z724,Z4406,Z724,Z724⟩,⟨(R u29 Z1557 29),Z5303,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2553 113),(R (R Z6028 u64 64) u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3319,(R (R (R Z7571 u24 24) u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z1005,Z4551,Z1005,Z1005⟩,⟨Z1800,Z5462,Z1800,Z1800⟩,⟨Z2756,Z6552,Z2756,Z2756⟩,⟨Z3559,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1239,Z4819,Z1239,Z1239⟩,⟨Z2179,Z5656,Z2179,Z2179⟩,⟨(R u113 Z2927 113),(R (R (R Z6863 u44 44) u68 68) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4232,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u92 Z1450 92),Z5228,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u109 Z2420 109),(R (R Z5796 u38 38) u102 102),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R (R Z7231 u24 24) u44 44) u74 74) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4449,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1595 93),Z5347,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2602 113),(R Z6200 u74 74),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3355,(R Z7632 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z1065,(R (R Z4602 u38 38) u102 102),Z1065,Z1065⟩,⟨(R Z1843 u44 44),(R (R Z5512 u38 38) u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2787,(R (R Z6602 u44 44) u108 108),Z2787,Z2787⟩,⟨Z3616,(R Z7836 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3881,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u29 Z1261 29),Z4845,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2237 u75 75) u108 108),Z5694,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z2965,(R Z6958 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z389,Z4293,Z389,Z389⟩,⟨(R u93 Z1488 93),Z5253,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2482 u108 108),Z5845,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R Z3232 u64 64),(R (R (R Z7342 u24 24) u64 64) u75 75),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z925,Z4494,Z925,Z925⟩,⟨(R u92 Z1650 92),(R (R Z5384 u38 38) u102 102),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u60 Z2646 60),(R Z6404 u24 24),(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3424,(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z1124,Z4670,Z1124,Z1124⟩,⟨(R u103 Z2009 103),Z5541,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2821 103),(R (R Z6640 u44 44) u108 108),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1167,Z4771,Z1167,Z1167⟩,⟨(R (R Z2052 u38 38) u39 39),Z5593,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2867,(R (R Z6766 u68 68) u75 75),Z2867,Z2867⟩⟩,⟨⟨(R u14 Z261 14),Z4027,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u92 Z1344 92),Z4888,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2322 109),Z5733,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3006 60),(R Z7055 u75 75),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z531,Z4366,Z531,Z531⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5281 u38 38) u102 102),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2525 49),(R Z5998 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3304,(R (R Z7539 u44 44) u108 108),Z3304,Z3304⟩⟩,⟨⟨Z969,Z4531,Z969,Z969⟩,⟨(R Z1761 u102 102),Z5439,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2713 113),(R Z6476 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3498,(R Z7762 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1199,Z4798,Z1199,Z1199⟩,⟨(R u109 Z2110 109),(R (R Z5619 u38 38) u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2886,(R (R Z6823 u24 24) u68 68),Z2886,Z2886⟩⟩,⟨⟨Z314,Z4205,Z314,Z314⟩,⟨(R u92 Z1391 92),Z5207,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z5756 u38 38) u102 102),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u60 Z3054 60),Z7150,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u80 Z758 80),Z4416,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1567 29),Z5309,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2557 113),Z6068,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3325,(R Z7576 u24 24),Z3325,Z3325⟩⟩,⟨⟨Z1019,(R (R Z4556 u38 38) u102 102),Z1019,Z1019⟩,⟨Z1818,Z5471,Z1818,Z1818⟩,⟨Z2764,(R Z6566 u64 64),Z2764,Z2764⟩,⟨Z3566,(R Z7814 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3863,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1243,Z4827,Z1243,Z1243⟩,⟨(R (R Z2186 u74 74) u108 108),Z5662,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u113 Z2939 113),(R (R (R (R Z6868 u44 44) u64 64) u68 68) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z354,Z4248,Z354,Z354⟩,⟨(R (R u92 Z1461 92) u124 124),Z5233,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u109 Z2424 109),(R (R Z5801 u38 38) u102 102),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3181 u64 64),(R (R (R Z7265 u44 44) u74 74) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4462,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5363,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2612 113),Z6350,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3375,(R (R Z7659 u24 24) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4607 u38 38) u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1865 u108 108),Z5522,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2794,Z6612,Z2794,Z2794⟩,⟨Z3620,(R Z7845 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3885,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1281 93),(R (R Z4850 u38 38) u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2241 u75 75),Z5703,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2989,(R Z6976 u24 24),Z2989,Z2989⟩⟩,⟨⟨(R Z402 u68 68),Z4322,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u93 Z1492 93),Z5258,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),Z5856,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3237,(R (R (R Z7381 u44 44) u75 75) u108 108),Z3237,Z3237⟩⟩,⟨⟨Z930,Z4506,Z930,Z930⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5401,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2660,(R (R Z6422 u44 44) u108 108),Z2660,Z2660⟩,⟨Z3454,(R (R Z7677 u24 24) u64 64),Z3454,Z3454⟩⟩,⟨⟨Z1131,Z4679,Z1131,Z1131⟩,⟨(R u103 Z2016 103),Z5550,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2828,(R (R (R Z6650 u44 44) u64 64) u108 108),Z2828,Z2828⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1172 u24 24),Z4777,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2062 103),(R (R Z5599 u38 38) u102 102),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2873,(R (R (R Z6799 u44 44) u68 68) u108 108),Z2873,Z2873⟩⟩,⟨⟨Z285,Z4034,Z285,Z285⟩,⟨Z1360,Z4899,Z1360,Z1360⟩,⟨(R u109 Z2326 109),Z5738,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3037,(R (R (R Z7061 u44 44) u75 75) u108 108),Z3037,Z3037⟩⟩,⟨⟨(R Z536 u12 12),Z4381,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1531 93),Z5293,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2529 49),(R Z6006 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3311 u124 124),(R (R Z7549 u44 44) u108 108),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z984,Z4535,Z984,Z984⟩,⟨(R Z1787 u39 39),(R (R Z5445 u38 38) u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2731,(R (R Z6492 u24 24) u64 64),Z2731,Z2731⟩,⟨Z3517,(R (R Z7777 u44 44) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1230,(R (R Z4804 u38 38) u102 102),Z1230,Z1230⟩,⟨(R u109 Z2122 109),Z5633,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2890,(R Z6843 u68 68),Z2890,Z2890⟩⟩,⟨⟨(R u103 Z330 103),Z4216,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1404,(R (R Z5213 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u45 Z2386 45),Z5769,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R (R (R Z7157 u44 44) u64 64) u108 108),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4425,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1581 93),(R (R Z5318 u38 38) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2576 49),Z6080,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3333,Z7606,Z3333,Z3333⟩⟩,⟨⟨(R u92 Z1030 92),Z4588,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1824,(R (R Z5476 u38 38) u102 102),Z1824,Z1824⟩,⟨Z2775,(R (R Z6574 u44 44) u108 108),Z2775,Z2775⟩,⟨Z3577,(R (R Z7823 u44 44) u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3873,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1248,Z4833,Z1248,Z1248⟩,⟨Z2205,(R (R Z5673 u38 38) u102 102),Z2205,Z2205⟩,⟨(R u60 Z2949 60),(R (R Z6877 u64 64) u68 68),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4258,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1474 29),(R (R Z5238 u38 38) u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5806 u38 38) u102 102),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3198,(R Z7278 u74 74),Z3198,Z3198⟩⟩,⟨⟨Z894,Z4469,Z894,Z894⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5368,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2616 113),(R (R Z6374 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3388,(R Z7663 u24 24),Z3388,Z3388⟩⟩,⟨⟨Z1095,(R (R Z4616 u38 38) u102 102),Z1095,Z1095⟩,⟨(R (R Z1870 u68 68) u108 108),Z5530,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R Z2808 u39 39),(R (R Z6630 u44 44) u108 108),(R Z2808 u39 39),(R Z2808 u39 39)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3986,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1293 93),Z4858,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2302 45),Z5711,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2993 u124 124),(R Z7000 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R Z4333 u38 38) u102 102),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1497 93),Z5263,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),(R Z5956 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3246,Z7496,Z3246,Z3246⟩⟩,⟨⟨Z934,Z4512,Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5411,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2673,Z6432,Z2673,Z2673⟩,⟨Z3460,(R (R Z7684 u24 24) u64 64),Z3460,Z3460⟩⟩,⟨⟨Z1139,Z4691,Z1139,Z1139⟩,⟨(R u103 Z2023 103),(R (R Z5555 u38 38) u102 102),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2832 103),Z6656,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3767,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1184,Z4783,Z1184,Z1184⟩,⟨(R u103 Z2066 103),Z5604,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2877,(R (R Z6806 u24 24) u68 68),Z2877,Z2877⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4046,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1380,Z5196,Z1380,Z1380⟩,⟨(R u45 Z2332 45),Z5743,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3043,(R Z7110 u24 24),Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4397,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,Z5298,Z1553,Z1553⟩,⟨(R u113 Z2549 113),(R Z6016 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3315 u124 124),(R Z7556 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z989,Z4539,Z989,Z989⟩,⟨(R u103 Z1796 103),(R (R Z5455 u38 38) u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2743,(R (R Z6542 u44 44) u108 108),Z2743,Z2743⟩,⟨Z3531,(R (R Z7798 u44 44) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1235,Z4812,Z1235,Z1235⟩,⟨Z2156,Z5646,Z2156,Z2156⟩,⟨(R u49 Z2908 49),(R (R (R Z6856 u44 44) u68 68) u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4220 u38 38) u102 102),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u92 (R u76 Z1442 76) 92),Z5221,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u109 Z2409 109),Z5781,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7171 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4435 u38 38) u102 102),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1591 93),Z5330,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2587 49),(R (R Z6142 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3341,Z7618,Z3341,Z3341⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4597 u38 38) u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z5493,Z1831,Z1831⟩,⟨(R Z2783 u102 102),Z6588,(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3596,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3877,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1252,Z4838,Z1252,Z1252⟩,⟨(R Z2212 u44 44),(R (R Z5679 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z2959 60),(R Z6900 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 Z381 80),Z4271,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1484 93),Z5246,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2471 80),(R (R Z5812 u38 38) u102 102),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3207,(R (R Z7334 u24 24) u75 75),Z3207,Z3207⟩⟩,⟨⟨Z908,(R (R Z4478 u38 38) u102 102),Z908,Z908⟩,⟨Z1641,(R (R Z5373 u38 38) u102 102),Z1641,Z1641⟩,⟨(R u60 Z2633 60),Z6388,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3399,(R (R (R Z7668 u24 24) u44 44) u108 108),Z3399,Z3399⟩⟩,⟨⟨(R Z1116 u24 24),Z4650,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5535,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2817,(R (R Z6635 u44 44) u108 108),Z2817,Z2817⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4009,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1315,(R (R Z4869 u38 38) u102 102),Z1315,Z1315⟩,⟨(R u109 Z2314 109),Z5716,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2997,(R Z7015 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u14 Z477 14),Z4345,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1502 29),(R (R Z5268 u38 38) u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),(R (R Z5968 u68 68) u75 75),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3260,(R Z7506 u24 24),Z3260,Z3260⟩⟩,⟨⟨Z943,(R (R Z4517 u38 38) u102 102),Z943,Z943⟩,⟨(R Z1735 u38 38),Z5426,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2678 u124 124),(R Z6446 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3465,(R Z7740 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z1144,Z4714,Z1144,Z1144⟩,⟨(R u103 Z2027 103),Z5570,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2841,Z6704,Z2841,Z2841⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31516 ok31516)
