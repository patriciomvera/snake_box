import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s34021 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 1044936275599589432) (lf 57349)) (node (lf 90673421238059478307651596) (lf 95669054717996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 1117024657037197390) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 8781289765007005958152) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13490004101) (lf 3441021) (lf 13490004101) (lf 13490004101)) (node (lf 12282388627) (lf 116561923440716) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158341) (lf 792718756098211854) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107185) (lf 8707529812508821061644) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 30238650327059) (lf 878297596391964716) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524816023605) (lf 8265042151815214858270) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321741) (lf 792723704772952100) (lf 6510321741) (lf 6510321741)) (node (lf 135805189939383) (lf 7674584203072756809742) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15369412773) (lf 954873085252239432) (lf 15369412773) (lf 15369412773)) (node (lf 1581121) (lf 9298276001523035996206) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1130537659237564472) (lf 6778560549) (lf 6778560549)) (node (lf 8121098337) (lf 9076689879462610255894) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 1335435) (lf 3293511) (lf 1108013059601662020) (lf 1335435)) (node (lf 26941189316623) (lf 109962840309806) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 738675560167014408) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057627309) (lf 7674584199774221926408) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 94567463469188) (lf 13087653934) (lf 94567463469188) (lf 94567463469188)) (node (lf 99517816152213) (lf 138552693194836) (lf 99517816152213) (lf 99517816152213)) (node (lf 7986667543) (lf 1107970730014720014) (lf 7986667543) (lf 7986667543)) (node (lf 16577896691) (lf 8707601870102859120652) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825393673) (lf 819750800632234030) (lf 3825393673) (lf 3825393673)) (node (lf 11584834534455200006170) (lf 7822230229749414133804) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510338127) (lf 828753601303609382) (lf 6510338127) (lf 6510338127)) (node (lf 66528440295481) (lf 8559964871516177481748) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 15503646887) (lf 1008922875703066708) (lf 15503646887) (lf 15503646887)) (node (lf 97926090784102505085681668) (lf 9150449851752004452406) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798631) (lf 1044943975603830854) (lf 7986798631) (lf 7986798631)) (node (lf 3293449) (lf 792723698934480932) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 9463472261) (lf 9463472261)) (node (lf 7010555477762724118670) (lf 123157382692916) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929465414) (lf 1071941932593037320) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449731119) (lf 8560181037701221892104) (lf 7449731119) (lf 7449731119))) (node (node (lf 783713206178758790) (lf 15033983072) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 34638441930791) (lf 864790088797028380) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120885333) (lf 1044920335634071572) (lf 8120885333) (lf 8120885333)) (node (lf 136905641320629) (lf 7305739392490930634764) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10478164980977407000588) (lf 918833290969448500) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150015983770) (lf 9298113870836938735660) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 1107976778201088038) (lf 843877) (lf 843877)) (node (lf 1121531563521933496) (lf 9002839851673342902292) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15637815461) (lf 1135039058432458864) (lf 15637815461) (lf 15637815461)) (node (lf 1035945575395639430) (lf 7822320312737077985344) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960349040712) (lf 1130534363923857512) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408159) (lf 7674737337554715590692) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764917767) (lf 3244399) (lf 4764917767) (lf 4764917767)) (node (lf 11879702701) (lf 12885540928) (lf 11879702701) (lf 11879702701)) (node (lf 123159329734856) (lf 891797947766325260) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856913457) (lf 6493893502061884063756) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3557007381) (lf 136352529055772) (lf 3557007381) (lf 3557007381)) (node (lf 135801968418967) (lf 1117009263874179100) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810643) (lf 891797948437413910) (lf 1810643) (lf 1810643)) (node (lf 9150688575524852891828) (lf 9076861010750892507148) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1835200) (lf 1116999922186387510) (lf 1835200) (lf 1835200)) (node (lf 1564735) (lf 7822320302841473335342) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 1098975076504469552) (lf 1892515) (lf 1892515)) (node (lf 974959) (lf 6789140491931134230550) (lf 974959) (lf 974959))) (node (node (lf 11745468587) (lf 16107044892) (lf 11745468587) (lf 11745468587)) (node (lf 4899512329) (lf 8265105225299742343240) (lf 4899512329) (lf 4899512329)) (node (lf 136905372803273) (lf 5239505895649074839560) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457325) (lf 9076861025044543668262) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548871) (lf 3408193) (lf 9076689898154307928120) (lf 548871)) (node (lf 130304007577765) (lf 109962706092076) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772246155) (lf 9150593984532266614870) (lf 15772246155) (lf 15772246155)) (node (lf 110016382146554406048989228) (lf 666607516205088776) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 136353133035596) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 85221681168398) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856721) (lf 6124994649384040972300) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118208171532435) (lf 918828892922937388) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639157) (lf 8855355976573503766558) (lf 12416639157) (lf 12416639157)) (node (lf 8389369941) (lf 891802896575283236) (lf 8389369941) (lf 8389369941)) (node (lf 9150697582724241866934) (lf 9076536752677232869390) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8412526040113556504708) (lf 1117002671837872200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575601) (lf 7822284277342989189172) (lf 12953575601) (lf 12953575601)) (node (lf 16443613413) (lf 114359611818052) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 9076861016248450646038) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 9076843028238220197958) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 117659421818926) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062963875027697804) (lf 1130500272620437512) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104127393965) (lf 7305703361494888349704) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891447050372) (lf 13087801408) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025301) (lf 138552827412566) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164759) (lf 738675560972320788) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880243) (lf 7305658327697637818380) (lf 16577880243) (lf 16577880243))) (node (node (lf 172041) (lf 900815587818102830) (lf 172041) (lf 172041)) (node (lf 1548443) (lf 7379562415175108132908) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 891803996086911014) (lf 6376054815) (lf 6376054815)) (node (lf 8121131065) (lf 738671707312914452) (lf 8121131065) (lf 8121131065))) (node (node (lf 11879637157) (lf 1117009268907638868) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 8855337975369133785142) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 1071965573368102982) (lf 15638257863) (lf 15638257863)) (node (lf 3162383) (lf 9002803831672416895012) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959783715618958) (lf 105565330604086) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412365) (lf 1107970729612066824) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957436268774) (lf 9076689871766028861448) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 95668115988614) (lf 16644595832) (lf 95668115988614) (lf 95668115988614)) (node (lf 65424633258023) (lf 900825483422728220) (lf 65424633258023) (lf 65424633258023)) (node (lf 991319) (lf 1098963531162615828) (lf 991319) (lf 991319)) (node (lf 139104933028069) (lf 9002839847275296391180) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1302559) (lf 1080962877555081268) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 9297969756748374245422) (lf 4094074925) (lf 4094074925)) (node (lf 827427) (lf 96767425675312) (lf 827427) (lf 827427)) (node (lf 2072827) (lf 1107966880113000468) (lf 2072827) (lf 2072827))) (node (node (lf 12416589961) (lf 10603446300) (lf 12416589961) (lf 12416589961)) (node (lf 57729259987013) (lf 9150485886046581620800) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803303) (lf 1130538761970434152) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178789) (lf 8707800041680603316260) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3424627) (lf 11208302727) (lf 11208302727)) (node (lf 16174686383) (lf 131954281152576) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 1130531059214909452) (lf 1728595) (lf 1728595)) (node (lf 7584194665) (lf 8559928838321111941132) (lf 7584194665) (lf 7584194665))) (node (node (lf 117110136283269) (lf 878296495940796446) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 7527046288075924013086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 1044920335768289302) (lf 1827027) (lf 1827027)) (node (lf 8121147479) (lf 7674512145478718750734) (lf 8121147479) (lf 8121147479))) (node (node (lf 1368227) (lf 900827140743299136) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 9298059828740921819182) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 101165472186424) (lf 1990851) (lf 1990851)) (node (lf 1024097) (lf 8560027923010472411158) (lf 1024097) (lf 1024097))) (node (node (lf 15772016811) (lf 95668115193886) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 9298276015816687157320) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052579048063176) (lf 6493884492663606050824) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178801) (lf 891809487940780080) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 936857579513495620) (lf 1204357)) (node (lf 130303739076749) (lf 117659287601196) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 698134917183275016) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 9076464691784659927048) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624500363) (lf 3473791) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864357) (lf 15033172046) (lf 64325255864357) (lf 64325255864357)) (node (lf 120960574963860) (lf 936833944174329870) (lf 120960574963860) (lf 120960574963860)) (node (lf 1085498367919587536) (lf 8707538819708075819020) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 819742003734659206) (lf 1008900885470511148) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711622839) (lf 9298239963929923944478) (lf 16711622839) (lf 16711622839)) (node (lf 8389369885) (lf 1044925283906158628) (lf 8389369885) (lf 8389369885)) (node (lf 8121147509) (lf 1044913185855406094) (lf 8121147509) (lf 8121147509))) (node (node (lf 10847144912193109418018) (lf 1008918479804039244) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 869299194305118384) (lf 7896107282434980642868) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 130852286480452) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 6789149506826970382372) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 9076861048134287851600) (lf 2483101701)) (node (lf 91277957943850287122169894) (lf 138550143057966) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028331806791) (lf 137997836648456) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298240007368015970476) (lf 891787497708224520) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 43432789794827) (lf 13690830883) (lf 43432789794827) (lf 43432789794827)) (node (lf 6936804533563976614036) (lf 136355548954736) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 792718756500865044) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727597867093) (lf 792710504794947596) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269787) (lf 107214061289518) (lf 1269787) (lf 1269787)) (node (lf 1564827) (lf 7822320301741961707564) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 1044926383417786406) (lf 15101321431) (lf 15101321431)) (node (lf 8121032761) (lf 8707601874500905631764) (lf 8121032761) (lf 8121032761))) (node (node (lf 12416589991) (lf 1080987066810892384) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768159698950) (lf 1135007169977630774) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 1107994370387132486) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 7674674287159932289060) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 62125695688749) (lf 116560447045686) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192781) (lf 698140415009931276) (lf 62128917192781) (lf 62128917192781)) (node (lf 131957436235950) (lf 8781695088973470040072) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10134659219) (lf 94568939094044) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 1008916274136809500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 991317) (lf 747682760361295894) (lf 991317) (lf 991317)) (node (lf 136905641205941) (lf 1062926485121695756) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10671546511) (lf 900827140072210486) (lf 10671546511) (lf 10671546511)) (node (lf 8389107757) (lf 7896026214343152943150) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 936845489918836784) (lf 1892581) (lf 1892581)) (node (lf 8389566573) (lf 8781695095570539806740) (lf 8389566573) (lf 8389566573))) (node (node (lf 828759099600830600) (lf 12214255644) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453641) (lf 9298167925027583557696) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712016103) (lf 1130537662727225452) (lf 16712016103) (lf 16712016103)) (node (lf 3326245) (lf 8781695104366632828964) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 132504104607917) (lf 13422411848) (lf 132504104607917) (lf 132504104607917)) (node (lf 16309199059) (lf 1098963530625744908) (lf 16309199059) (lf 16309199059)) (node (lf 62129722499121) (lf 6051198665889813790732) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 954862087049461892) (lf 918823944785068062) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515577) (lf 7379481342685233922078) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 1071941933532561430) (lf 1728715) (lf 1728715)) (node (lf 7986667575) (lf 6789077437138304417806) (lf 7986667575) (lf 7986667575))) (node (node (lf 10773348927599370608674) (lf 1080971125838446656) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 516143) (lf 954858784151945262) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 936849887965347896) (lf 7315726437) (lf 7315726437)) (node (lf 991297) (lf 6789194535126662774806) (lf 991297) (lf 991297))) (node (node (lf 26941055131685) (lf 112160789856286) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 1135019264605536332) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 8559919828922833928200) (lf 15906726091) (lf 15906726091)) (node (lf 3424565) (lf 8560226095687728234544) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1107994367903711300) (lf 1204359)) (node (lf 8707709976289488486540) (lf 138550008840236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344237589254090412032012) (lf 698139315229851656) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823949) (lf 7305586267904576503816) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 42334217805837) (lf 10940039198) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593337380) (lf 117661971955796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134155184283796) (lf 1071941932995690510) (lf 134155184283796) (lf 134155184283796)) (node (lf 1085497268139327664) (lf 738667309266403340) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 963870386419851398) (lf 1116999921515298860) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16711688377) (lf 9150368781461153497132) (lf 16711688377) (lf 16711688377)) (node (lf 14832804045) (lf 1130537657895387172) (lf 14832804045) (lf 14832804045)) (node (lf 8121147497) (lf 9076861011850404134926) (lf 8121147497) (lf 8121147497))) (node (node (lf 12282355879) (lf 1135019269370642508) (lf 12282355879) (lf 12282355879)) (node (lf 1663171) (lf 9150539922645040398388) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 135250333057092) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 8560036937906308562980) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 9076870070726705397868) (lf 4630618117)) (node (lf 131403519221927) (lf 112162266251316) (lf 131403519221927) (lf 131403519221927)) (node (lf 43435743043599) (lf 1044920334828765192) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 1071931485487398920) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593105863866925062) (lf 1597518) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9002857884217955877012) (lf 900814488306286620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 85222083821588) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 112434676557187077582389332) (lf 8707655913298387664908) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1302683) (lf 1116988376039227438) (lf 1302683) (lf 1302683)) (node (lf 2056371) (lf 963864884029276204) (lf 2056371) (lf 2056371)) (node (lf 794705) (lf 1071947981182058534) (lf 794705) (lf 794705)) (node (lf 136905775554745) (lf 7674638249566820237332) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15637880999) (lf 1135030262339436640) (lf 15637880999) (lf 15637880999)) (node (lf 1035945575462789314) (lf 9150548930943806783542) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9076870068535266164902) (lf 1071971070926241872) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473693) (lf 891802890871013412) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543626759) (lf 3342697) (lf 1543626759) (lf 1543626759)) (node (lf 11216124835161333678124) (lf 136351656640566) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 123709085556937) (lf 792718755963994124) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211053) (lf 9076861008551869251592) (lf 7584211053) (lf 7584211053))) (node (node (lf 7748434236364146507923) (lf 100066497314844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 1117004865827602460) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449786155080) (lf 828747553654112278) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 139104664330421) (lf 8707800028486463782924) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1573022) (lf 1008906383028650038) (lf 1573022) (lf 1573022)) (node (lf 16980123837) (lf 7379562416274619760686) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 1062946279485440048) (lf 1876131) (lf 1876131)) (node (lf 1139548161054703804) (lf 9076861015148939018260) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1044936280432230536) (lf 639004) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5436416069) (lf 1135017065582280776) (lf 5436416069) (lf 5436416069)) (node (lf 16175145189) (lf 1130537662861443182) (lf 16175145189) (lf 16175145189)) (node (lf 3260711) (lf 6789194543922755797030) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3691421747) (lf 131954818023496) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 1130485979371716622) (lf 16309182611) (lf 16309182611)) (node (lf 7583965233) (lf 666609715228344332) (lf 7583965233) (lf 7583965233))) (node (node (lf 2080563219) (lf 1116982328389730334) (lf 2080563219) (lf 2080563219)) (node (lf 4362543159) (lf 9150404802561591132190) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 1107970730551590934) (lf 1663131) (lf 1663131)) (node (lf 136905775440087) (lf 6493992582353198022670) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12148121765) (lf 1135014321366990912) (lf 12148121765) (lf 12148121765)) (node (lf 12953575583) (lf 9150539919346505515054) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 1062950677531951160) (lf 7852630117) (lf 7852630117)) (node (lf 8389599345) (lf 9076626829067826954262) (lf 8389599345) (lf 8389599345))) (node (node (lf 59927477755949) (lf 123155906297886) (lf 59927477755949) (lf 59927477755949)) (node (lf 1044949476249747592) (lf 9298239989218691383372) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1941613) (lf 6493893499862860808200) (lf 1941613) (lf 1941613)) (node (lf 3506487) (lf 8781713125362212110384) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 1062950674377506872) (lf 90117)) (node (lf 97318390292621) (lf 98967589650476) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302231115) (lf 9150666041026793046100) (lf 5302231115) (lf 5302231115)) (node (lf 59930162339885) (lf 5534689829625983565832) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 109960357789828) (lf 3473789) (lf 109960357789828) (lf 109960357789828)) (node (lf 16308953267) (lf 117661435084876) (lf 16308953267) (lf 16308953267)) (node (lf 6241820741) (lf 1130500273023090702) (lf 6241820741) (lf 6241820741)) (node (lf 132507192074449) (lf 8781316788803793485836) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 47832446984211) (lf 810742501865848876) (lf 47832446984211) (lf 47832446984211)) (node (lf 8120639541) (lf 8855337962174994251806) (lf 8120639541) (lf 8120639541)) (node (lf 8389402717) (lf 828752501791981604) (lf 8389402717) (lf 8389402717)) (node (lf 1117028513516142806) (lf 8560027918612425900046) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 15369281669) (lf 963880284506996808) (lf 15369281669) (lf 15369281669)) (node (lf 4362543153) (lf 7084369478396991160372) (lf 4362543153) (lf 4362543153)) (node (lf 15906709733) (lf 1130538758749208632) (lf 15906709733) (lf 15906709733)) (node (lf 8121098305) (lf 9076734915458884042774) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 1597579) (lf 3342663) (lf 1108015258624950340) (lf 1597579)) (node (lf 61026184060967) (lf 112161863598126) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629901) (lf 747682759421771784) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590605) (lf 7305658325498614562824) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112159649513604) (lf 12080930868) (lf 112159649513604) (lf 112159649513604)) (node (lf 103916265447573) (lf 123159664394326) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 1130538755930636302) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 9002749775282748817420) (lf 16443662547) (lf 16443662547))) (node (node (lf 188425) (lf 878307492130979886) (lf 188425) (lf 188425)) (node (lf 1564861) (lf 8855247897879028072492) (lf 1564861) (lf 1564861)) (node (lf 794719) (lf 1130504672680280102) (lf 794719) (lf 794719)) (node (lf 8121147449) (lf 6125057704176870785044) (lf 8121147449) (lf 8121147449))) (node (node (lf 15503515783) (lf 1008922877850550356) (lf 15503515783) (lf 15503515783)) (node (lf 97926681079912863791333380) (lf 7822320307239519846454) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 1130531063107223622) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 7305703376888051138596) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959783715651750) (lf 131953475846196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465358) (lf 1130534357481406472) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110620845065368920025317422) (lf 8707754990291166740488) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86871016292486) (lf 16107462768) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339772698647) (lf 900818886352863260) (lf 31339772698647) (lf 31339772698647)) (node (lf 712789) (lf 1130531059751780372) (lf 712789) (lf 712789)) (node (lf 139104664576213) (lf 7674674273965792755724) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164998020038606868) (lf 918841538447507508) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575925) (lf 9150666019036560490540) (lf 4362575925) (lf 4362575925)) (node (lf 876645) (lf 1130538757541249062) (lf 876645) (lf 876645)) (node (lf 136905708437688) (lf 891794094777991188) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12416491657) (lf 1135039060579942512) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 7896107289032050409536) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 1099005862830047336) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440927) (lf 8560181053094384680996) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (node (lf 106114751783085) (lf 116561118134336) (lf 106114751783085) (lf 106114751783085)) (node (lf 131955422757064) (lf 1130512367516958732) (lf 131955422757064) (lf 131955422757064)) (node (lf 7584211025) (lf 6789041407241773760524) (lf 7584211025) (lf 7584211025))) (node (node (lf 5704491029) (lf 138549404860444) (lf 5704491029) (lf 5704491029)) (node (lf 135801968320663) (lf 1135023662652096540) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 1130512368188047382) (lf 1810635) (lf 1810635)) (node (lf 9298262528114529304756) (lf 5534689832924518449166) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 303139) (lf 1135007172595253302) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 7896107279136445759534) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 1130537658700693552) (lf 1990891) (lf 1990891)) (node (lf 1720439936224313406) (lf 738672806824542230) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 11611234443) (lf 16643981340) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 9298122893429356281928) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712081641) (lf 5460866824533992112136) (lf 16712081641) (lf 16712081641)) (node (lf 3359023) (lf 828759093023277104) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 8707800052675719594040) (lf 77978150488493595035746308)) (node (lf 103915728511117) (lf 112161729380396) (lf 103915728511117) (lf 103915728511117)) (node (lf 1053954476615417994) (lf 9298240000213807661152) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104396091627) (lf 7674512142180183867400) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579237) (lf 138552156323916) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470319253) (lf 137998239301646) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507057856689) (lf 6493929530858903093260) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 100615985488007) (lf 918841537910636588) (lf 100615985488007) (lf 100615985488007)) (node (lf 136901614297269) (lf 9298077834343338311710) (lf 136901614297269) (lf 136901614297269)) (node (lf 6241820701) (lf 1130512369127571492) (lf 6241820701) (lf 6241820701)) (node (lf 1117028512710705334) (lf 8707691943194918322190) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1368103) (lf 1135017070347386952) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 9150449850652492824628) (lf 12953559225) (lf 12953559225)) (node (lf 15906676901) (lf 127553751547972) (lf 15906676901) (lf 15906676901)) (node (lf 3195139) (lf 9076870023447705403414) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3408207) (lf 9076861042636729712710) (lf 1089541)) (node (lf 34637770711055) (lf 123156980039726) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 828747552714588168) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368016167116) (lf 8560081958509419560968) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112161729912964) (lf 13422362659) (lf 112161729912964) (lf 112161729912964)) (node (lf 103915996881045) (lf 131956428636256) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068487) (lf 1130493676355878932) (lf 135804653068487) (lf 135804653068487)) (node (lf 16309182643) (lf 8560036924712169029644) (lf 16309182643) (lf 16309182643))) (node (node (lf 466965) (lf 900827139535339566) (lf 466965) (lf 466965)) (node (lf 2056381) (lf 8855301941074556616748) (lf 2056381) (lf 2056381)) (node (lf 778319) (lf 1130512369261789222) (lf 778319) (lf 778319)) (node (lf 8121131113) (lf 7305649324896429572116) (lf 8121131113) (lf 8121131113))) (node (node (lf 12416508069) (lf 1135023665269669972) (lf 12416508069) (lf 12416508069)) (node (lf 47834058006599) (lf 9150485880549023481910) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257831) (lf 1130534361642156102) (lf 15638257831) (lf 15638257831)) (node (lf 3211535) (lf 9076590807967389319204) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074183301) (lf 3195235) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959233624260750) (lf 109963377180726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 1130538755527983112) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080995317913796782) (lf 8560226073697495678984) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 783713206178758790) (lf 16912769148) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424633159703) (lf 954868679756480540) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510256201) (lf 1130537656821645332) (lf 6510256201) (lf 6510256201)) (node (lf 139104933028053) (lf 9076626823570268815372) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10551816850382935736334) (lf 1116991674574110772) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074909) (lf 7084369475098456277038) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 138000521003056) (lf 942183) (lf 942183)) (node (lf 2056435) (lf 8560181044298291658772) (lf 2056435) (lf 2056435))) (node (node (lf 15637881009) (lf 11543085084) (lf 15637881009) (lf 15637881009)) (node (lf 40136939708425) (lf 9298059838636526469184) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 1071986464089030764) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195173) (lf 8781587017975575740452) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3195253) (lf 13355786375) (lf 13355786375)) (node (lf 132504104607919) (lf 136352327729216) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167571) (lf 1062926485121359884) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695729) (lf 8707502790911056789516) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 98966046916740) (lf 783715955963707422) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076626847213796245654) (lf 7895981169550786134046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 1130531059885998102) (lf 1827019) (lf 1827019)) (node (lf 8121147447) (lf 8707529813608332689422) (lf 8121147447) (lf 8121147447))) (node (node (lf 1400995) (lf 954870336271843392) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 8855355985369596788782) (lf 4228309023) (lf 4228309023)) (node (lf 1990819) (lf 138001057873976) (lf 1990819) (lf 1990819)) (node (lf 1024065) (lf 9076536757075279380502) (lf 1024065) (lf 1024065))) (node (node (lf 15771984011) (lf 98966650126366) (lf 15771984011) (lf 15771984011)) (node (lf 7047028745) (lf 954875276826361932) (lf 7047028745) (lf 7047028745)) (node (lf 1925227) (lf 630578719186059272) (lf 1925227) (lf 1925227)) (node (lf 3244337) (lf 936845484885573680) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1044943972181000260) (lf 1335429)) (node (lf 6936768500368374268044) (lf 123156845821996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 1130480481410842632) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 6124994647185017716744) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 16107044942) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 1044920335231418382) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1085498367919587504) (lf 9076473701182937939980) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 963857191810515078) (lf 1080958479508570156) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953526453) (lf 6715398563727063498796) (lf 12953526453) (lf 12953526453)) (node (lf 15101305045) (lf 1062939682415673380) (lf 15101305045) (lf 15101305045)) (node (lf 66528440393833) (lf 1071934784022282254) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10847144907794593103878) (lf 1080976073842098252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 565315) (lf 8855337974269622157364) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 138004682096708) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 747687702660694052) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 8781713156148537688168) (lf 4630585349)) (node (lf 91277957943850287122169870) (lf 100067638165556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523106831) (lf 891797947497889800) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298226494919463764140) (lf 936823494653018120) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 43433863667727) (lf 13691543628) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424759972) (lf 138554572243056) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 1130500273425743892) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727597867061) (lf 7305703363693911605260) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 237595) (lf 954858789453594670) (lf 237595) (lf 237595)) (node (lf 2056383) (lf 7822338316140471222316) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 1130531060959739942) (lf 15101321375) (lf 15101321375)) (node (lf 991289) (lf 9076536755975767752724) (lf 991289) (lf 991289))) (node (node (lf 11879637129) (lf 1080987068958376032) (lf 11879637129) (lf 11879637129)) (node (lf 127008023060679) (lf 9150539923744552026166) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 1044949473161969744) (lf 16577781959) (lf 16577781959)) (node (lf 3375389) (lf 8560118002699601379364) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3228009) (lf 1543577607) (lf 1543577607)) (node (lf 62126769446959) (lf 117659958689846) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716465226540220488) (lf 738675560435449868) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 131407344877742) (lf 9076842994153359736840) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013707411) (lf 95668450738204) (lf 12013707411) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 1080973869248479260) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 794697) (lf 1130494776001740822) (lf 794697) (lf 794697)) (node (lf 136905641074869) (lf 1107962482066489356) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12819095703) (lf 918834390481076278) (lf 12819095703) (lf 12819095703)) (node (lf 8389107741) (lf 8855256906177794457646) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 1130517867491098672) (lf 1925349) (lf 1925349)) (node (lf 14020088509751603462204) (lf 9003056024455457079316) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1044936280432230564) (lf 12885426204) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7047028807) (lf 7822338331533634011208) (lf 7047028807) (lf 7047028807)) (node (lf 15638257865) (lf 1108015258624950299) (lf 15638257865) (lf 15638257865)) (node (lf 3162407) (lf 9003056033251550101540) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3277175) (lf 11208417415) (lf 11208417415)) (node (lf 16174817457) (lf 116561655005256) (lf 16174817457) (lf 16174817457)) (node (lf 14295916691) (lf 1107970729880502284) (lf 14295916691) (lf 14295916691)) (node (lf 7584161873) (lf 6124985642184786214924) (lf 7584161873) (lf 7584161873))) (node (node (lf 954862087049461892) (lf 954852741804097566) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558581) (lf 783713201815928862) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 1130534358420930582) (lf 2056403) (lf 2056403)) (node (lf 113038991888536552793096246) (lf 8707538820807587446798) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10773348923200854310916) (lf 1116998271643877440) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 516127) (lf 963865983540903982) (lf 516127) (lf 516127)) (node (lf 7852597349) (lf 1130517868027969592) (lf 7852597349) (lf 7852597349)) (node (lf 925793) (lf 8560081966206000955414) (lf 925793) (lf 925793))) (node (node (lf 24741897609229) (lf 10603839518) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035209) (lf 8855392030659290234956) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 8707493781512778776584) (lf 15906726059) (lf 15906726059)) (node (lf 3359031) (lf 8707800048277673082928) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1044949469739221060) (lf 1335431)) (node (lf 8707709974640019669132) (lf 98967723868206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 1130484879457419272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823917) (lf 7674521149379438624776) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887797112474035109892) (lf 11544059948) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93091568025198314593337364) (lf 123159530176596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 1130534357884059662) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 7305649320498383061004) (lf 1990771) (lf 1990771))) (node (node (lf 7896026205551422750854) (lf 1135001675037114412) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1116998273120780468) (lf 9297942734051098345516) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16980353237) (lf 1107975678689460260) (lf 16980353237) (lf 16980353237)) (node (lf 991351) (lf 6493929535256949604372) (lf 991351) (lf 991351))) (node (node (lf 11745419399) (lf 136352529055822) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 9298113875234985246772) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 138005219033156) (lf 7449927751) (lf 7449927751)) (node (lf 3178761) (lf 8781397866791225835556) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 9076897092324469669996) (lf 2483200005)) (node (lf 131403519221903) (lf 12080234548) (lf 131403519221903) (lf 131403519221903)) (node (lf 61029271330887) (lf 1130531058946473992) (lf 61029271330887) (lf 61029271330887)) (node (lf 7584210991) (lf 1098953083654275080) (lf 7584210991) (lf 7584210991))) (node (node (lf 9961593105864873598982) (lf 14228414548) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9002857885867424645268) (lf 918828887084204060) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553853078) (lf 891797948303196180) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 112434528969722038816768052) (lf 9002803818478277361676) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1269907) (lf 1135002774548742190) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 1135001672419491884) (lf 1400987) (lf 1400987)) (node (lf 15101321425) (lf 1130534359494672422) (lf 15101321425) (lf 15101321425)) (node (lf 136905775456441) (lf 8560081965106489327636) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15637733513) (lf 1135030264486920288) (lf 15637733513) (lf 15637733513)) (node (lf 963880284776317062) (lf 9298239977124063477814) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908841) (lf 1062977065811017832) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 936838887815807012) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3244397) (lf 2617368583) (lf 2617368583)) (node (lf 1369155862660497452) (lf 138550679928886) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 132505178579145) (lf 828747552983023628) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946225) (lf 5460875833932270125068) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1220629) (lf 116559171977244) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 1135019264605519900) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 1130504671606538262) (lf 778333) (lf 778333)) (node (lf 9298276040563618513108) (lf 8781587004781436207116) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1835166) (lf 1080963977066709046) (lf 1835166) (lf 1835166)) (node (lf 12685058221) (lf 8855301942174068244526) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 1130533260654116912) (lf 1925351) (lf 1925351)) (node (lf 1139548161054572732) (lf 9076897043945958047764) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1044936280432214152) (lf 14227767324) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729796874309) (lf 8855392028460266979400) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899593) (lf 1108016360619688046) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309863) (lf 891803990382641190) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 7717953587) (lf 136352864600136) (lf 7717953587) (lf 7717953587)) (node (lf 8929188018558074372242) (lf 738675560569667598) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225344864161882050265136) (lf 7305577262904345001996) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3691241495) (lf 1134996726899245086) (lf 3691241495) (lf 3691241495)) (node (lf 66524816023607) (lf 7379562407478526738462) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956932425629850) (lf 1130538756467507222) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775440055) (lf 6789140487533087719438) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11611185285) (lf 918844280247222307) (lf 11611185285) (lf 11611185285)) (node (lf 12819292335) (lf 8855401021365870575662) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 1130533261190987832) (lf 7315693637) (lf 7315693637)) (node (lf 8389599329) (lf 1062931982679834646) (lf 8389599329) (lf 8389599329))) (node (node (lf 59926672416781) (lf 131951999451166) (lf 59926672416781) (lf 59926672416781)) (node (lf 127556839325832) (lf 9298276018015710412876) (lf 127556839325832) (lf 127556839325832)) (node (lf 59930564993069) (lf 639585918440816648) (lf 59930564993069) (lf 59930564993069)) (node (lf 3359035) (lf 9076861030542101807152) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 1107986671322300472) (lf 286725)) (node (lf 130303739125925) (lf 100067101294636) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 9298239993616737894484) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 6493920521460625080328) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1138699) (lf 3506557) (lf 1138699) (lf 1138699)) (node (lf 16308920467) (lf 123158993305676) (lf 16308920467) (lf 16308920467)) (node (lf 7852433477) (lf 828747553117241358) (lf 7852433477) (lf 7852433477)) (node (lf 132507192074417) (lf 9076464693983683182604) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 47832447049751) (lf 819749701120606252) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120705081) (lf 9298059819944828796958) (lf 8120705081) (lf 8120705081)) (node (lf 6510321693) (lf 1130504672546062372) (lf 6510321693) (lf 6510321693)) (node (lf 1117028513516142774) (lf 8781388847497343172622) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 99517413499013) (lf 1080973872671359048) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238779568176) (lf 9150404814656219037748) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 108862053597252) (lf 16443580645) (lf 16443580645)) (node (lf 8120967233) (lf 8781695096670051434518) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 1335443) (lf 3457357) (lf 8560226107782356140102) (lf 1335443)) (node (lf 61026184060943) (lf 11677581358) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472298815690) (lf 1130494775062216712) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104127590573) (lf 6789194527430081380360) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891447050372) (lf 12215148598) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973625493) (lf 131955757547606) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164807) (lf 698140415546802196) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662515) (lf 9076536751577721241612) (lf 16443662515) (lf 16443662515))) (node (node (lf 466967) (lf 900815587817930787) (lf 466967) (lf 466967)) (node (lf 1548467) (lf 9297969755648862617644) (lf 1548467) (lf 1548467)) (node (lf 6376054863) (lf 91269867536422) (lf 6376054863) (lf 6376054863)) (node (lf 8121131113) (lf 6493992585651732906004) (lf 8121131113) (lf 8121131113))) (node (node (lf 127005875364007) (lf 1080980471888609364) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 7896107283534492270646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 1062958374113345606) (lf 16040927463) (lf 16040927463)) (node (lf 3195149) (lf 7674638258362913259556) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3539291) (lf 11074084997) (lf 11074084997)) (node (lf 8781442908838841073806) (lf 136351522422836) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 1098963530357309448) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 8781541966586139164680) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95667109314694) (lf 16107724912) (lf 95667109314694) (lf 95667109314694)) (node (lf 65424767508519) (lf 1135006070465789980) (lf 65424767508519) (lf 65424767508519)) (node (lf 794711) (lf 1062934734143586324) (lf 794711) (lf 794711)) (node (lf 139104664576181) (lf 8560117989505461846028) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164998020038606860) (lf 954862087988478004) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575917) (lf 9298239971626505338924) (lf 4362575917) (lf 4362575917)) (node (lf 942181) (lf 828759098861748272) (lf 942181) (lf 942181)) (node (lf 136905708339384) (lf 1044916484390289428) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 15637880997) (lf 1135043456478969976) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453701) (lf 8265042170506912530496) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196226605860044872) (lf 1130537662458789992) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3473695) (lf 8781541981979301953572) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 132503030849709) (lf 117660629778496) (lf 132503030849709) (lf 132503030849709)) (node (lf 131956429430988) (lf 936833944040112140) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584210993) (lf 7305550241306580729868) (lf 7584210993) (lf 7584210993))) (node (node (lf 5704687637) (lf 138551552344092) (lf 5704687637) (lf 5704687637)) (node (lf 7010591510958326464662) (lf 1117024657037197340) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 936833944711200790) (lf 2056413) (lf 2056413)) (node (lf 9298276040562678857908) (lf 6051198666989325418510) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 319523) (lf 1135014320695902262) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 8855337970971087274030) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 1107982275759226928) (lf 1925315) (lf 1925315)) (node (lf 1024121) (lf 7305649325995941199894) (lf 1024121) (lf 1024121))) (node (node (lf 15772000427) (lf 16912449564) (lf 15772000427) (lf 15772000427)) (node (lf 7047094345) (lf 9150593976835685220424) (lf 7047094345) (lf 7047094345)) (node (lf 16175145161) (lf 5534653800828964536328) (lf 16175145161) (lf 16175145161)) (node (lf 3457327) (lf 7305739412282139934768) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 9076843020541638803512) (lf 1106053)) (node (lf 130304007577741) (lf 11543363628) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 9298276037806919712880) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 8559955857719852957704) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624254603) (lf 3408255) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412517) (lf 14227767374) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206549) (lf 891797947900542990) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507057660081) (lf 6789077436038792790028) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118208171532423) (lf 94568939372588) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526455) (lf 9150548917749667250206) (lf 12953526455) (lf 12953526455)) (node (lf 8389369933) (lf 936838892849070116) (lf 8389369933) (lf 8389369933)) (node (lf 1112522164304265398) (lf 8781478919489890746382) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 30239724199943) (lf 954875282128011340) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953559217) (lf 7527172400960118521908) (lf 12953559217) (lf 12953559217)) (node (lf 16443547813) (lf 138004279394372) (lf 16443547813) (lf 16443547813)) (node (lf 3219847) (lf 9076897045045469675542) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3457359) (lf 8707908152260916215888) (lf 872488965)) (node (lf 61027123585063) (lf 131953073193006) (lf 61027123585063) (lf 61027123585063)) (node (lf 1062970472097464460) (lf 1130504670667014152) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368016167084) (lf 7305739390291907379208) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1171471) (lf 13423108168) (lf 1171471) (lf 1171471)) (node (lf 134702859460757) (lf 136354475212896) (lf 134702859460757) (lf 134702859460757)) (node (lf 122609976533143) (lf 747682760227078164) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056519836713138) (lf 8707610877302113878028) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 466953) (lf 918829992434565166) (lf 466953) (lf 466953)) (node (lf 1564851) (lf 7527172396562072010796) (lf 1564851) (lf 1564851)) (node (lf 6375989279) (lf 936839992360697894) (lf 6375989279) (lf 6375989279)) (node (lf 66528306077753) (lf 7674584206371291693076) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11208532105) (lf 1117010366271782998) (lf 11208532105) (lf 11208532105)) (node (lf 98531217785703672605851654) (lf 9298059833138968330294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 1098987171132375110) (lf 16577847527) (lf 16577847527)) (node (lf 3244303) (lf 828752495953510436) (lf 3244303) (lf 3244303)))) (node (node (node (lf 738671712145571973) (lf 3342691) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1450033) (lf 112162400469046) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 698136016963354636) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913796782) (lf 8707800026287440527368) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1204243) (lf 16913031292) (lf 1204243) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 918844280247222300) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794709) (lf 1107970730417373204) (lf 794709) (lf 794709)) (node (lf 139104933028021) (lf 891789696731480076) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10551960982613777399830) (lf 1135006073083625524) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107765) (lf 7379517380278345973806) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 891809493645049904) (lf 843843) (lf 843843)) (node (lf 2056427) (lf 9076689878363098628116) (lf 2056427) (lf 2056427))) (node (node (lf 15637815433) (lf 11677319196) (lf 15637815433) (lf 15637815433)) (node (lf 5436416071) (lf 9150539929242110165056) (lf 5436416071) (lf 5436416071)) (node (lf 16175145191) (lf 1130534364192292972) (lf 16175145191) (lf 16175145191)) (node (lf 3227941) (lf 9002947946860493013028) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3277173) (lf 10134610055) (lf 10134610055)) (node (lf 12953460909) (lf 138551351017536) (lf 12953460909) (lf 12953460909)) (node (lf 7718232147) (lf 1062934733606715404) (lf 7718232147) (lf 7718232147)) (node (lf 7584194641) (lf 8781289767206029213708) (lf 7584194641) (lf 7584194641))) (node (node (lf 116558232961156) (lf 810737553727979550) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651826838) (lf 8855211861385427648542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 1062934734277804054) (lf 2056415) (lf 2056415)) (node (lf 66528440148023) (lf 8781316789903305113614) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1466531) (lf 1008911880586788928) (lf 1466531) (lf 1466531)) (node (lf 516151) (lf 9150503890549486485550) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 891813891691561016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 991345) (lf 7305658333195195957270) (lf 991345) (lf 991345))) (node (node (lf 8633859947400709554314) (lf 100066161770526) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 963882476215320652) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 7305541231908302716936) (lf 7449976939) (lf 7449976939)) (node (lf 3326257) (lf 1044931877553078320) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1062958370958917700) (lf 1597573)) (node (lf 8707709976289488486564) (lf 131952938975276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162573) (lf 698136016694919176) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 6493929528659879837704) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 16643981390) (lf 64324987297813) (lf 64324987297813)) (node (lf 134154714497172) (lf 1130531059349127182) (lf 134154714497172) (lf 134154714497172)) (node (lf 1085498367919390896) (lf 6125057699778824273932) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 963870386419851410) (lf 1080971124496269356) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 136902151184565) (lf 7527055302971760164908) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305037) (lf 1071946881670430756) (lf 15101305037) (lf 15101305037)) (node (lf 8121147509) (lf 8560181040999756775438) (lf 8121147509) (lf 8121147509))) (node (node (lf 10847144912192639614982) (lf 1117004868713644108) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 581699) (lf 9298059832039456702516) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 134150821412932) (lf 7986815079) (lf 7986815079)) (node (lf 3482023) (lf 7305658340891777351716) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3293521) (lf 9076861061328427384936) (lf 1409392645)) (node (lf 91277957943849737030778894) (lf 105565196386356) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028331806735) (lf 1130512367248523272) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007367613317292) (lf 1044909887320522760) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9961448981879698046982) (lf 13691805772) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002857885867424759956) (lf 138555109113976) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917328870719638) (lf 828747553519894548) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528305913909) (lf 7674638245168773726220) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 253979) (lf 1008901984982138926) (lf 253979) (lf 253979)) (node (lf 1466539) (lf 9150503889449974857772) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 1062940781927301158) (lf 14967038111) (lf 14967038111)) (node (lf 8121032761) (lf 6789194534027151147028) (lf 8121032761) (lf 8121032761))) (node (node (lf 15637815463) (lf 1117015863829921888) (lf 15637815463) (lf 15637815463)) (node (lf 118210990497927) (lf 9298113876334496874550) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 1130531063778312272) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 9002839860469435924516) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3260777) (lf 2617319431) (lf 2617319431)) (node (lf 62126769446957) (lf 123157516910646) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716473473078771784) (lf 747682759690207244) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1974385) (lf 8781713103371979554824) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 107214061027356) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 1135017065582231580) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 991329) (lf 792718756635082774) (lf 991329) (lf 991329)) (node (lf 139104664461525) (lf 8560181039900245147660) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8191210140077751713934) (lf 954863187500105782) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559221) (lf 9150404811357684154414) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 1044931880975925296) (lf 1990885) (lf 1990885)) (node (lf 139104664527037) (lf 9076843000750429503508) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1044931881714614408) (lf 13422362652) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 4899528713) (lf 954873077803106376) (lf 4899528713) (lf 4899528713)) (node (lf 136905372803301) (lf 1108015261108060268) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211559) (lf 9076843009546522525732) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3342711) (lf 13355901063) (lf 13355901063)) (node (lf 1080969475564880044) (lf 117661166649416) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16309215443) (lf 698139315632504846) (lf 16309215443) (lf 16309215443)) (node (lf 7584161841) (lf 6493920523659648335884) (lf 7584161841) (lf 7584161841))) (node (node (lf 116560313360516) (lf 963859941058854942) (lf 116560313360516) (lf 116560313360516)) (node (lf 3825655861) (lf 7379508364282998194206) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 1098963531296833558) (lf 1728667) (lf 1728667)) (node (lf 136905775538391) (lf 9076473702282449567758) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10773348927598900822020) (lf 1116999922857476160) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575607) (lf 1116988373153202222) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 1044936279022436408) (lf 7047258181) (lf 7047258181)) (node (lf 925761) (lf 8781442895090918227990) (lf 925761) (lf 925761))) (node (node (lf 26941055082509) (lf 116558836432926) (lf 26941055082509) (lf 26941055082509)) (node (lf 127557309112518) (lf 9150539935839179931724) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040943819) (lf 8781280757807751200776) (lf 16040943819) (lf 16040943819)) (node (lf 3408183) (lf 8707908134668730171440) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1062963868517138500) (lf 1597575)) (node (lf 8707709976289488437388) (lf 100067235512366) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939107644646129676) (lf 698140414741495816) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091597) (lf 8781325793804024987656) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9887797121270128132100) (lf 13087637548) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101716973740181) (lf 131955623329876) (lf 101716973740181) (lf 101716973740181)) (node (lf 7986667591) (lf 1098963530759962638) (lf 7986667591) (lf 7986667591)) (node (lf 7986913395) (lf 7674584201973245181964) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675913) (lf 1135014320024813612) (lf 1543675913) (lf 1543675913)) (node (lf 516147) (lf 7379508371979579588652) (lf 516147) (lf 516147)) (node (lf 16980353229) (lf 792724804284579878) (lf 16980353229) (lf 16980353229)) (node (lf 8121147449) (lf 6789077440436839301140) (lf 8121147449) (lf 8121147449))) (node (node (lf 15503581351) (lf 138549404860494) (lf 15503581351) (lf 15503581351)) (node (lf 46734412161093) (lf 9298239976024551850036) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 936857584546742342) (lf 7449927719) (lf 7449927719)) (node (lf 3211529) (lf 9002758795676143108132) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 96218744414351) (lf 116560312827956) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232104501263) (lf 1062934733338279944) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129856700463) (lf 1107960283043233800) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96217938911371) (lf 14362632278) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 1116988373152940060) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1130512368053829652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028083) (lf 9076590794773249785868) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269899) (lf 1135014320159031342) (lf 1269899) (lf 1269899)) (node (lf 2056363) (lf 8855392013067104190508) (lf 2056363) (lf 2056363)) (node (lf 15101305041) (lf 1098969578946330662) (lf 15101305041) (lf 15101305041)) (node (lf 136905641238713) (lf 8707691946493453205524) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416589989) (lf 1117024659922944112) (lf 12416589989) (lf 12416589989)) (node (lf 1035937878814244998) (lf 7527172407557188288576) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108807751488355205487820872) (lf 1130533264412213352) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522845) (lf 1044925280483311652) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764852231) (lf 3309933) (lf 4764852231) (lf 4764852231)) (node (lf 1369155863667154990) (lf 109964048269376) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 132506252353741) (lf 85221546950668) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211049) (lf 5534662810227242549260) (lf 7584211049) (lf 7584211049))) (node (node (lf 29139004465171) (lf 123156241842204) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669463) (lf 138546787237916) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287955020955674) (lf 85222218039318) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9298276040563618513076) (lf 8707908114877520871436) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15033958558) (lf 1080971125167358006) (lf 15033958558) (lf 15033958558)) (node (lf 16980091061) (lf 7527172397661583638574) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 1071953478740197424) (lf 1990887) (lf 1990887)) (node (lf 1139548160517701820) (lf 6125057705276382412822) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1400875) (lf 14362001436) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 9150539933640156676168) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016101) (lf 1130538762373087342) (lf 16712016101) (lf 16712016101)) (node (lf 3326247) (lf 8560181054193896308774) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188989884648439812) (lf 3391869) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12282405043) (lf 138551887888456) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 747682759824424974) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 7674512144379207122956) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838725143) (lf 1135014319085289502) (lf 5838725143) (lf 5838725143)) (node (lf 8120639543) (lf 7822320294045380313118) (lf 8120639543) (lf 8120639543)) (node (lf 1810525) (lf 747687708499165220) (lf 1810525) (lf 1810525)) (node (lf 136905775308983) (lf 738668408778031118) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15369347237) (lf 918844288233209928) (lf 15369347237) (lf 15369347237)) (node (lf 12819292319) (lf 9150666020136072118318) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 1071957876786708536) (lf 7315693605) (lf 7315693605)) (node (lf 8389533793) (lf 1071939182068793366) (lf 8389533793) (lf 8389533793))) (node (node (lf 33538124849165) (lf 136350046027806) (lf 33538124849165) (lf 33538124849165)) (node (lf 1044949476249747592) (lf 1117009263874179150) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68727060930637) (lf 7305550239107557474312) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391803) (lf 891813885987291192) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 8560181064089500958776) (lf 548869)) (node (lf 97318390243469) (lf 105564659515436) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 9298276022413756923988) (lf 13758980235) (lf 13758980235)) (node (lf 110016824881924623630630956) (lf 6789068426640514777096) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1006739467) (lf 3539325) (lf 1006739467) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 131955086458956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5704818709) (lf 1130504671069667342) (lf 5704818709) (lf 5704818709)) (node (lf 132507191877809) (lf 6051207673089068548108) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615985488019) (lf 900827139401121836) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 918821190637289502) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820749) (lf 90170355908644) (lf 6241820749) (lf 6241820749)) (node (lf 1117028513516011702) (lf 9002749776382260445198) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 125906229502117) (lf 1080973874818842696) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575609) (lf 7379562419573154644020) (lf 12953575609) (lf 12953575609)) (node (lf 15638241445) (lf 138001997414468) (lf 15638241445) (lf 15638241445)) (node (lf 7584096321) (lf 9076843001849941131286) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1597587) (lf 3539277) (lf 8707800060372300988486) (lf 1597587)) (node (lf 25841409253391) (lf 116559910174766) (lf 25841409253391) (lf 25841409253391)) (node (lf 990906280989769868) (lf 792718755695558664) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 130307497500845) (lf 792708305771692040) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112161729912970) (lf 12886237248) (lf 112161729912970) (lf 112161729912970)) (node (lf 134702591025317) (lf 136353804124246) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 1130485979774369812) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880275) (lf 6494001588452941152268) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825377289) (lf 900815593925050414) (lf 3825377289) (lf 3825377289)) (node (lf 1548459) (lf 7527091331768779194412) (lf 1548459) (lf 1548459)) (node (lf 778327) (lf 137999849914406) (lf 778327) (lf 778327)) (node (lf 991349) (lf 6789140490831622602772) (lf 991349) (lf 991349))) (node (node (lf 8486322024707295297670) (lf 1117009266760155220) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943859833552900) (lf 8265042165009354391606) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 1130533262130511942) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 8560081973902582349860) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959783715651726) (lf 138550545711156) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523156041) (lf 1130537656016338952) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192058031) (lf 9002902895471056437256) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95668115988618) (lf 16644333688) (lf 95668115988618) (lf 95668115988618)) (node (lf 65424767508503) (lf 900819985864507420) (lf 65424767508503) (lf 65424767508503)) (node (lf 712777) (lf 1071941933398343700) (lf 712777) (lf 712777)) (node (lf 134706483601589) (lf 8707691942095406694412) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 85837127663780156267462668) (lf 1008905283517022260) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 9150395804158429397038) (lf 4362575901) (lf 4362575901)) (node (lf 827459) (lf 1130504673351368752) (lf 827459) (lf 827459)) (node (lf 136905574121656) (lf 1071938082557165588) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 15637717129) (lf 1135043458626453624) (lf 15637717129) (lf 15637717129)) (node (lf 4899528773) (lf 8855337980866691924032) (lf 4899528773) (lf 4899528773)) (node (lf 13282196226605860028488) (lf 1108013062084804712) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3490079) (lf 8560226089090658467876) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 12953460911) (lf 123158187999296) (lf 12953460911) (lf 12953460911)) (node (lf 131956429430984) (lf 1044920335097200652) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856716849) (lf 7674485122781442850828) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801187861) (lf 774708756708950046) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 1135039055815114780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 1130517865746268182) (lf 1810587) (lf 1810587)) (node (lf 2023543) (lf 6789068429939049660430) (lf 2023543) (lf 2023543))) (node (node (lf 1351843) (lf 900825489529700416) (lf 1351843) (lf 1351843)) (node (lf 532543) (lf 9150485876150976970798) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 1130538758212337712) (lf 1925283) (lf 1925283)) (node (lf 1024113) (lf 7674584207470803320854) (lf 1024113) (lf 1024113))) (node (node (lf 11745452171) (lf 94568603549726) (lf 11745452171) (lf 11745452171)) (node (lf 5436416009) (lf 9298239987019668127816) (lf 5436416009) (lf 5436416009)) (node (lf 16712016073) (lf 6124949611188743929864) (lf 16712016073) (lf 16712016073)) (node (lf 3506479) (lf 8707691961886615994416) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 9076861034940148318264) (lf 1138821)) (node (lf 130304812884133) (lf 116559775957036) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 137997836312584) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873069) (lf 8781316786604770230280) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624270987) (lf 3441023) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 14362001486) (lf 31339638464533) (lf 31339638464533)) (node (lf 134155184283858) (lf 1130512367651176462) (lf 134155184283858) (lf 134155184283858)) (node (lf 132506789224625) (lf 8559964867118130970636) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118209782210711) (lf 107213927071788) (lf 118209782210711) (lf 118209782210711)) (node (lf 136902151184567) (lf 9150666011339979096094) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241755165) (lf 1130517866685792292) (lf 6241755165) (lf 6241755165)) (node (lf 2039929) (lf 891790796243107854) (lf 2039929) (lf 2039929))) (node (node (lf 10846928735012479320070) (lf 1008918477656555596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953526449) (lf 7822320306140008218676) (lf 12953526449) (lf 12953526449)) (node (lf 1099008067021611172) (lf 129752774836292) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3293443) (lf 6494001601647080685604) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 8781713142954398154832) (lf 1409359877)) (node (lf 61026049777679) (lf 136351119769646) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472298815628) (lf 85221278515208) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 8855504637150434525356) (lf 8781478916191355863048) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 25840603750411) (lf 13423370312) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702322458773) (lf 138553498501216) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068439) (lf 1130494775867523092) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007157) (lf 6789194529629104635916) (lf 2007157) (lf 2007157))) (node (node (lf 1261038683465875464) (lf 918841538044854318) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1564843) (lf 900814488709169196) (lf 1564843) (lf 1564843)) (node (lf 778271) (lf 1130517866820010022) (lf 778271) (lf 778271)) (node (lf 991337) (lf 8560027921910960783380) (lf 991337) (lf 991337))) (node (node (lf 15637733541) (lf 1135024764781297750) (lf 15637733541) (lf 15637733541)) (node (lf 98531217821732469624815622) (lf 1080963973643878454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 1130537660177088582) (lf 16040911047) (lf 16040911047)) (node (lf 3522835) (lf 7305739405685070168100) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1105927) (lf 3178857) (lf 1105927) (lf 1105927)) (node (lf 35737416622125) (lf 12214452278) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395977) (lf 698139315498287116) (lf 53331750395977) (lf 53331750395977)) (node (lf 131957436268718) (lf 8707908112678497615880) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 82814444134824463330082835) (lf 89620801110044) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855654) (lf 954873077803057180) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 696393) (lf 738675561106538518) (lf 696393) (lf 696393)) (node (lf 136905641205973) (lf 1044912086343778316) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10551960982613777399822) (lf 1135014320561684532) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094009373) (lf 819750794927980590) (lf 4094009373) (lf 4094009373)) (node (lf 106994141370981130044981282) (lf 1130512369932877872) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2072701) (lf 8781587009179482718228) (lf 2072701) (lf 2072701))) (node (node (lf 15637880969) (lf 12080021532) (lf 15637880969) (lf 15637880969)) (node (lf 57729796874311) (lf 8855446067257749012544) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915977) (lf 1099008061853302892) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309861) (lf 9076734923155465437220) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3162487) (lf 11208351879) (lf 11208351879)) (node (lf 16174686381) (lf 112163608428616) (lf 16174686381) (lf 16174686381)) (node (lf 14430150867) (lf 1071941932861472780) (lf 14430150867) (lf 14430150867)) (node (lf 7584194609) (lf 5534689831825006821388) (lf 7584194609) (lf 7584194609))) (node (node (lf 116560313360530) (lf 819744752982736926) (lf 116560313360530) (lf 116560313360530)) (node (lf 9076653868811560468630) (lf 9297933719155262193694) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 1130533258909286422) (lf 1826971) (lf 1826971)) (node (lf 65428660084791) (lf 6051207674188580175886) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1351717) (lf 1080969474624847936) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 9298077843139431333934) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 1130512370469748792) (lf 1876069) (lf 1876069)) (node (lf 991329) (lf 9076545764274534137878) (lf 991329) (lf 991329))) (node (node (lf 1417261) (lf 109961766567966) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 1117004865827618892) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 7674476113383164837896) (lf 16040960235) (lf 16040960235)) (node (lf 3391797) (lf 8560181059691454447664) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1071965570347876420) (lf 1138823)) (node (lf 8707655931444491223180) (lf 136350985551916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 1130481580922486792) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 6789077433839769534472) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 24740957888523) (lf 1335324) (lf 24740957888523) (lf 24740957888523)) (node (lf 93089501971846011145191444) (lf 16912449614) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653364884) (lf 1062934733740933134) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1085498367650955440) (lf 6789140486433576091660) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 963870385950048390) (lf 1116987276527599660) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711622837) (lf 8855220876281263800364) (lf 16711622837) (lf 16711622837)) (node (lf 16980386013) (lf 1098968479434702884) (lf 16980386013) (lf 16980386013)) (node (lf 66528440393785) (lf 8707800029585975410702) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88859811120685952352403462) (lf 1117004870861127756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 1135006070466002996) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 138005084799044) (lf 7047274567) (lf 7047274567)) (node (lf 3514795) (lf 7674593222366639472676) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 9076897090125446414440) (lf 2483134469)) (node (lf 97318524477583) (lf 109963242962996) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197556295) (lf 936833943771676680) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 1062924286098440200) (lf 1957999) (lf 1957999))) (node (node (lf 9961593097067773902854) (lf 1335374) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 9002839869819446395028) (lf 900806791724777500) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 1130504671472320532) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329169461) (lf 8560081960708442816524) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 221203) (lf 1080971124630487086) (lf 221203) (lf 221203)) (node (lf 1466523) (lf 9298077842039919706156) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 1130533259983028262) (lf 1843297) (lf 1843297)) (node (lf 136905775554793) (lf 792714902841458708) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416508041) (lf 1117015865977405536) (lf 12416508041) (lf 12416508041)) (node (lf 127008023044231) (lf 8855401025763917086774) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 1062963871671484496) (lf 15503777959) (lf 15503777959)) (node (lf 3440925) (lf 9076626836764408348708) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 1369129474381430828) (lf 131953610063926) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12396716473473078755400) (lf 1130494775330652172) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946281) (lf 9003074032256896827400) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161207443) (lf 98966985670684) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 954875276826345500) (lf 101717107957927) (lf 101717107957927)) (node (lf 991305) (lf 1130500273559961622) (lf 991305) (lf 991305)) (node (lf 139104664461493) (lf 8707754992490189996044) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15101075615) (lf 963877534855512118) (lf 15101075615) (lf 15101075615)) (node (lf 12953559213) (lf 9297978763947629002798) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 1130531061630828592) (lf 1876163) (lf 1876163)) (node (lf 1139548161054703836) (lf 9003074038853966594068) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1044936279761125512) (lf 13690830876) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729259986953) (lf 963880277192065096) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 1130538762238869612) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227943) (lf 9076861023945032040484) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 123158724870216) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 698140415144149006) (lf 14430134419) (lf 14430134419)) (node (lf 62129454063665) (lf 6789068428839538032652) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 1008895937332641822) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 7379517371482252951582) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056395) (lf 1130537656955863062) (lf 2056395) (lf 2056395)) (node (lf 136905775538359) (lf 6125057700878335901710) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 88255274414894044026257412) (lf 1135012670153392192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 8855392014166615818286) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 1130531062167699512) (lf 7047258149) (lf 7047258149)) (node (lf 794689) (lf 9076590800270807924758) (lf 794689) (lf 794689))) (node (node (lf 59926672416805) (lf 117658348077086) (lf 59926672416805) (lf 59926672416805)) (node (lf 114362699792520) (lf 9150666036628746534988) (lf 114362699792520) (lf 114362699792520)) (node (lf 9224444023324234301610) (lf 9076428662987640897544) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424567) (lf 8781695110963702595632) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 1062977062656868420) (lf 1204363)) (node (lf 1433647) (lf 105564793733166) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 1130485978969063432) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091565) (lf 9076473698983914684424) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552835717) (lf 11678277678) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025331) (lf 136353669906516) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839052823) (lf 1130537656418992142) (lf 5839052823) (lf 5839052823)) (node (lf 13651122103080490516530) (lf 8560027917512914272268) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 188437) (lf 810743601377476654) (lf 188437) (lf 188437)) (node (lf 417835) (lf 7527082324569524437036) (lf 417835) (lf 417835)) (node (lf 1826911) (lf 1130500274633703462) (lf 1826911) (lf 1826911)) (node (lf 8121147497) (lf 7674521155976508391444) (lf 8121147497) (lf 8121147497))) (node (node (lf 12282290311) (lf 138551552344142) (lf 12282290311) (lf 12282290311)) (node (lf 97926681115943860034904130) (lf 7379562420672666271798) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798663) (lf 1130517868967493702) (lf 7986798663) (lf 7986798663)) (node (lf 3227913) (lf 6789194542823244169252) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 4630814725) (lf 4630814725)) (node (lf 131403384938639) (lf 117659824472116) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 1130533257969762312) (lf 61028197523471) (lf 61028197523471)) (node (lf 61030076637231) (lf 7674737322161552801800) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 96217938911367) (lf 15033720928) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772796967) (lf 1135002771930857500) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510272597) (lf 936833944576983060) (lf 6510272597) (lf 6510272597)) (node (lf 136905641320661) (lf 828739301813977100) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10478020865789331144716) (lf 819754099167117364) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056347) (lf 9150539918246993887276) (lf 2056347) (lf 2056347)) (node (lf 123709958095056) (lf 1130537658029604902) (lf 123709958095056) (lf 123709958095056)) (node (lf 136905708437736) (lf 8781478922788425629716) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 11879620745) (lf 1117024662070427760) (lf 11879620745) (lf 11879620745)) (node (lf 8486466154191170060422) (lf 900825483825446976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860044900) (lf 1071984265065775208) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 1071946878650187812) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617434119) (lf 3162479) (lf 2617434119) (lf 2617434119)) (node (lf 1369155863667154988) (lf 112163071557696) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 132506252353737) (lf 137998105083916) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 6051171644292049518604) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46731190509587) (lf 131952334995484) (lf 46731190509587) (lf 46731190509587)) (node (lf 100617327796375) (lf 1080980466318344220) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 137998776172566) (lf 1827037) (lf 1827037)) (node (lf 9298276040563618382004) (lf 9076842996352382992396) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15033958558) (lf 1116992774085738550) (lf 15033958558) (lf 15033958558)) (node (lf 16980091053) (lf 900815588220796974) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 1130534360165761072) (lf 1892547) (lf 1892547)) (node (lf 9335178535360133824700) (lf 6493992586751244533782) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3154485291) (lf 15033171996) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 9298113886230101524552) (lf 7047028805) (lf 7047028805)) (node (lf 15638241481) (lf 1130538762775740532) (lf 15638241481) (lf 15638241481)) (node (lf 3375405) (lf 8707800042780114944038) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13490004103) (lf 3416479) (lf 13490004103) (lf 13490004103)) (node (lf 16308936883) (lf 13690847308) (lf 16308936883) (lf 16308936883)) (node (lf 5704933445) (lf 1130494775464869902) (lf 5704933445) (lf 5704933445)) (node (lf 132507192107217) (lf 8559955859918876213260) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5838921751) (lf 783720904101576748) (lf 5838921751) (lf 5838921751)) (node (lf 4362543157) (lf 7896107270340352737310) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 1130494776941264932) (lf 6510321749) (lf 6510321749)) (node (lf 135805995245751) (lf 7305649321597894688782) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12148056197) (lf 109962102161480) (lf 12148056197) (lf 12148056197)) (node (lf 12819226783) (lf 9298239972726016966702) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 1130534360702631992) (lf 7852564549) (lf 7852564549)) (node (lf 8389533761) (lf 1107967979624628246) (lf 8389533761) (lf 8389533761))) (node (node (lf 59926403915789) (lf 138549069316126) (lf 59926403915789) (lf 59926403915789)) (node (lf 127557309112456) (lf 1080981565829988430) (lf 127557309112456) (lf 127557309112456)) (node (lf 68727060930605) (lf 8707502788712033533960) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473723) (lf 936849882932084792) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p34021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44f47b351b184463e928d3c393234d46be02a81650f3a1e8443d884710221f6c0ca854d0b423f3c7dd91a780660e948b68487234e3f341548f2ca35b1ed43e051ab8b521c243508fbb23523f32889d113102146a6019916ca34f00cc1d2916d08fa3f342c2870aa34b05942d18194a347072c7d251a18442064a8cfc39502ca168c0ca83af057a126c384519d843e032a8cdcfc100ae3f3c8c5881b10f21e6c8ccc07d232f00cc7dd5195904245ec0c951938372463a8c8c1231ecd463e0968fb0a31b011c055518b872a167c24e83aea3131cbc2e151879042211c42b872f0b7946160948f2c8417082c1018340a30703fc1d75181a10e20728bfc1211ecd45f615480f0a2f7211c3ed5173904245cc2de51798ae2170a8bbc5ad0e1a45d62b18652a2e7211c42b5171a1ee213a003c0731f2e01d47e085a300da3c040018001000a001c1109155032605243ee880510460ebc24d849d022a0b747e7516f8446064a8b6c3930afe12141d2516b9e02054408a44bb952a18e455844b9897213a425d516980ee427a8b3c46f096d459624383a4a2c70b2c3725161871e05628afc031005a3a728aec59f09460eba14ec047003e022c14e834085db211c3d042eb85d60cb4176515b808244e28acc059010e002a875c16321d51b960b286e4a2af05941628195220617128aac1650442064c05a91538fae1eb643887aca2a300440068110a29f003408946e58b32017c0ca43b98d421ce438442bb872e0ee215bc071077903a60bf80e902330aec19282b6822b046400c81148dbf034407546358dca155436f46318c6a154c318514d88b2145421747e190ce1f828a5c5970b8545262f7864aa28f022405051458d421b720d3c37d06fe069a8a1c37b05c945060688112a27f201442c417382c600dc0ff8172a27b0344078513b8112030289cc089014944de068808900511c2e35086e08e0f1c1c2ae870aa26b05a4899c5b5034d2f461bb8bd0a2632254401c321101a200a447c2d1111e1fde43b87f6a25f085410e81e3014544b6382870305c612d2895c089014544a609e80a2a24f11c435651258112030a14ec29d01d5441e02b9106a2470b140ca51218b460eb61ca83aca23f0e5403183ae90db218c436511d86520cec109511b82d216c42b64fdd80aa015c7ee51198c9e1e6a87dc3d121f5445e88b8a470d6228f288bc6b30d6a2a8288ac07d0f971f2c889c87b0f394446429910f90e21faa886c5c12217064c881c64f109d20d642388348fd321e43f450fba1f6440c03e5109a1ee20ba883c395075a441603e881b220721e43cd50b1803242c2880c1e10481332e6c0828f199543fe2b6874b21fb1a9c27d50fb872a05943e9881b032a1bb41d750f987260e8a87bc879103543d627384f9084d43ce0b18172a1e3019c04150ef84821932351c74b0d4543b61c9857507b60e8a351c6a309f543ae1478577007605d2874c57507be170a873c6d90eb502ae06880ec814f029c00780aaa1cb146421350e3826a0dac07d814ca1c304d41b780b3029d302e2f0845b0d311b5636a86c30ad92f460f08263048d2f3e6058bcf0ece2f42605c7750ed6302a3aec51d0eb903d63a4875b0eba1a842c4856c81df03bc00880f48f1b002c3c6878aa1bf17d420550dd80ea43723d8c8770f6143761cb84b10b660f0286dc6610b26171286cc57702e5435e2da8744a1ab164c32e85c4a1a71bcc2a285c2a1a30544867c1132163007c06140098012000485850cd872e0fb42d483bea19709f417350c982a2030400f8112a18f21e442750c581a2045a42fc87910bd430e64d8c9909f5205e4238816a1830544088801f018142fe43d87caa17b054406350bb85120c6a85cc3ed216f16a485750b581a2224602582af01e11f460a888908f271e4c3e850b3827a024a858c5750b8641e41d2483990c620e21ddc397077542be1cb83bca15b16bc855c5b70485427e1cb909ea15305ec01450a7803e046a852c3770721428e3ca87c49123030c00f8110905b224441650a18bde192284fc5b7077942760b481a6a137034408850998a32124284bc5b3212b0e5c1e05093872e16dc1e0509182d216dc0d3508f8a2a1164213508d90261e9e43887a69053222c414485b90e2216a845c51706ba42263a4875ca10f21ec40847958f2a20b2842c2670721420e40b88470f9d42061ab9060a0ff1fc443b87b6a0fb0c642f38744a0f7170c83cc81110f6214283bc139027a030a83ac5ef0c5922063f88877110141ce0f08242a0e3169c2f4506f83c2189c0be8214a0db13445ed506b8aba158c32450698aa2154c32448858f2e2212833c5ad0e0921963ca8864a0cb0bbc19a824aa0c705ac0b68340a0c3078410c505f8fa621e4407505d864e090a82dc3631015416640487b590fe1ed282bc17906b6084a3f7c87f0fdd41561cc839b09f5414e45788ad0051414603a83bca09f07841ad8340a09b04cc2888142a09729c405989ee901709e416846518f92193e43c87d28193193c2ad8650818f031c00b80c88f331e64405489190ce2242824c23311221f9643387e48fc7222c3f1504781a200a2822c46f092521f643f887ca087019406147bf91161efa3e3c8490f8d22264458888a0830c941734edb86b608523cbc7970f753ad676c8eb50cb63b6a81fca1701322a2281ec4050849) (ReplayFast.packedGroup 6 0x1c32901c03d21d241e48b252018e423f248ffd1030b85434603390d0a3bb1cc48a550d387fe42ba710ce21000e0fac14e47a180ee42ba14ece21053a3e5c02a8007053a3e5c2cc8e2123f2480479691ff1ece3eec00383930aea00cc874885110ae21ec42388110f420e9423e90d2853b0a748ee5165872615d48b251fba3f61f72900c1291c41416682c8384a3ff048c7104547872a151a8fec6a309f6035c23d42a38b2a0a8a8e2c3930749469e32e85c0a32b05940ca518582ca16648e2429d853a06c47d250bb870242ea8afc16523b208bc8ca51338b5a4522869d18d22be01f243ac07302d20b8c89942a390b221d4869429da3ba38848c2849b234e3f041cb800707d609342dd8d0f1a1a07540b4807702463d9c25882d91f9e165438f81291e5a034484d815302a23c0402891fd00fa00ac8af8029053a0a8c36f51fd800e1e8c8fdc80510b247da8fcc72f000d469e00383eb072a165c02b83af1042206c423887910ae1e6c8ef91a71f9947de8748fbaa30b001c710824d0b7647740ea918502463d9c03982d9218945be0b2916ea3eb16648d051f38aea164c33085c0a3db19d42e251df8ae61c948a5518f8cea001a89fc077212541463d1913f0b813f1e89f87a2909b15c433585c0800f3f1c8ef85a9072e001c1e1905123da3882255c4ab231d153e3ee854f100a21328f8c5a923d70e5c8f550519f8e477c2d48397000e0f0c09190511ecd47be1cb807509620efa8f6c06b077947ae1e183bca3d30e040ac47a990f21ea2430c87110c118260fd857b082e18228f3c7e904b5477e8ef8fc0a3cb0f0c04151df800e0f1c7dd51cf82ca473a8c8c1e704811fee0a881128117222c3fd8320800f022c003806b1c4201d48c8400781163f1c8ef81cf000d478620680a2a3471d4459b40079f8e022c7e091e11f2e168c71091df23ca468c0368f01009e46843e988790f36001c03e51a182ca46828f2d1911c41478e3508702a3c306e48efd1dd1f62019c0928f66a3bb3ec40968e20a3b7160c2f7867d0c5d47662cd843f0759474e1ae82b0a3a30b0c8d24547893e0eba045c5471c423f1c0459159872e16a41f883bc89331bf4175408b8a8e38847e3808b039e179c8ac4495892a138424c51599f62448e0958f2d219f010c041479180c6448a3c5c35704251bbe37e84b88117151c7108fc7039e022a0cbc5a300c605941ca8087044245643c8878f0f162014423887b10461f6c3d583af032e041405a408b9f823ec40dd81cd1f2e3e9403185a323a20204092812b1ece3cb406891d9118e2324014808b1d3a474c7808151219e426c3778820811702147d28f970112022c780822122aa28bc0a4824106ee05628ecc5a300c60e5417e84c9234a45ec1d751d19f6229ec04182fd060a0c0c02191d11495475e05c87ad103d475627884eb0965474e2d1806302ca0e541108087032645543ea87dd029221ec402878b10460ebc24d914102263cb406680350015474651b8a5d04fa0d5415851cf832609743f4c7e90fa547361938240a397010404150a7a14e03022a4c5490a8247161618194a3630c4c0ac5123a31645ec7e4c16522450e8e1d184171f9118262f68608a35f0aa4077519b82a2030a8ccc55f0ac200a2867c395075e126c8675197872a0b2c8ae91a522f745ec410519382a244928c7c4a509f544ee0a8913a8ddf211c15e86ee8bd7087c06245479f8e17ac2a48541231e3f242a38fcf23263e5c02a91972335151e8d88546a31f151c2bc8fcd0e7a463a8bfc0572315151e2a48541238a151c8bf8fcf23263e5c02a9197a3321e8442387db032a064c16291971f6146ae3528340a2ff15048e285470a92464c7cb805523321e743d0887b108e20443ed819503260af48cb91ab1f6212c48bf4547a35e151c8cd51c982a245022a3cfc10a8e3eea8e3c67d2291151e02b80330afe01f42a38fcca38b3f242bd8fbaa35f169c8cd45478d42151a8d3c07d025a048c094802b1f623d9c79682a90dbd151e2a385410f461e84402884710461f6c1d7919f0936127c8d78f96909721ec425854e8d7321e4437468b81120312101c0470116080c05045eb9f8e1ae42f585a9234e04b47d8873b1f9e06e47cb816500aa16848cc87a1108e1f6c0ca8193024604a415e821f1ece3cb484d81511e0208841178fa51f961a2c8a451a7a34e3f3c0968fb103723e5c0b280550b4246643d088470fb6064c8cbd197043e16a40e58fa5044645247e551c382ca0154891c5a1224546ee2f7862ea34f464c7cb805523321e7443d8811025a3ec48d38fbaa36b0e4c01983a48bd71ae47e391bb1f2e17ac8cd91b18e76463a8cbc67d0d1646c47e546ef8fb646922f5cfc1232e168c0b28057072a01f4883879d0f461e8443d8805108e212c41187db075e46940c9821f236a3f3c377854f0bd618fc7e5867d0b4a19328dac5a302ca064c10f83952369470624d91bf857a045a8dec67d214146ee8c98fc6a3730e0c12b51b78d421c128dac5a7233e158c34d854f0c7e3f2c8d9c67d0c9946be38482e31ecd1ae67e38fc923263e5c02a812d1f6246643ce887b10d646cc8d7873b0e7a3f3c7e6869d0ea21ae42428fbaa35f1e7443d8811235d46ce3ce887b10221c3c8d7d1af1f760e4c01983a5074645b424391a708fa105c7e68f2d1f9e3a7415482cb008e)) (q (ReplayFast.packedGroup 6 0x16c110819322a602ea3f5c7eb22f621aa893c383239d448e12e87e9031d448605a9153031d00d677f8e9b010e3e547d1822100b600d405c80d10f5a045c3eb82bd031d443620990eca2171d1c3508744a1f704ac795506fa0de1faa873c5730e5a171a870c7230e6a3f5201acfa31dfe3e547958e9b02ca088402d8035010e02e43d587ad0fae063c0c982bd0a9a045c066878ca1bf08747928ee51e46436668785a32193088483750c18b4a4282848c0b922a6064a837c8232436064a82dc3d9079a3ee27e7cfa30cee3f0a7e6c2bd02293f2e1f283cd1f850efe2db83be9f8316a41df4fbb80c6467a7d8c5a121f53e9682a91fc9f2f16d48964f6780b64552796c59922ad3c06023921c9d3b16648864e218b32442a445c59923d921fe2cc920090f7166c8af487980da430243bc06d21911f4603687d090e701cc909487187a6477a434c05123e9182632d860890cf01548d0454980be1522431c063232d211e1ca915c908b018c8e8416382c64362420c74921cd050e0998142829704d40a5414f826a053a0b8c16302e105de0b1817682eb058c0ba4145826605120a3c133028d04fe099813e828304cc0a0439f87260e7a1d0c39307410e9e1c983a6907f0bcc82d414d826a05320c7c165031d0ebe1ca83ae832705940c9419182ca0642406c26120dd0ec61ca83b0900b0f7c91140cf901a033a3dec80d0f791fb640287ec8f4720143d1478f908e1e3a410c8471041209643388248d3f21dc34f47f190ee1fc23fec87f0ff91e2643f87888fff222c3ff47f391161fca41ec86310e520ce43888328f4b21ec3d2400b90f2002a34fc8690d3d137642284dc907720fc26e4801908213723ffc83b09b91ff641e84dc8643200419047af8ffe0c823c4c7fd0641033e3d780ce80171e24005478f8f1e002a687c5a300c610cc1d64d0d8b5e0aea437c05d23b121ae03191a490930f548bf42b7872e0ada0d3c169034d20463a5912682e715f40b947eb80c644823afc39921bd1d763a4875c8eb714b487040d982760362356c74b0d5907b60b581ec88170e64205418982ce06222fbc74d0bed1d663a4875a8eaf1d243ac44ad8e921d5a1dfc397077d0a1e0b6828688f70e6c23d4155827205521e0c7490ebd0ef62d991ee874701dc848421d80ba018c77b4007800e3f048b580631f2e01747808e21043a019c1d187d1074b043c0cc80c6874738840038fc122d6017478090d10439024e23784b2800f3d9c710821d00ce0e940db8fb1244e04ac79680430366001c86e8fcf0b2a16dc1cb83c1095a129c24d80d102d200a47dd85750786170c428884f10a621ec43c8871102221ac43787eb07461bcc15e82f505f2424484d837f077a1f440f3821f1f4a343412380930812097434dc6550c910ef610e8d0d1a1e4634046847d09f61aec2468fcc874708741d285b7072e388403383c1095a129c86e8fcf036e3ec4913812b1e5a03440b480430052001c7dd857507260f0c6868d0f0d361a747e683bd09f61024046856d1d3a162401c83a28fa70ab436f43bd891a02aa1d2c0071c420ef47dd83c31f2e16640b2821d00ce480c8748f2d10a2213c43d887910221f4c4248fb1074a00040c9821f03923e94110922d1e0121260038fbb0aea0f0c2cc8165043a43747e782c52402064402d821f217a3c021decf97072e388410e8067077a15842d78fcb22463ec40038599072e388410e806723ee3c047dd83df21d2480c4288f2d10f6010c0688811109200a2891ce21043a019c89151f7800e16640b2805b045e47ec0c9518f87be480a8bec5430c853d9e10e80070e6a1c7c3958fb11f9e3f3425885b310b30b741dc43a5843a03447108043000e15d41c983a4832b16640b291ff03291f76068917c843b1f749144217842e0c9c10e47dd9c4206dc7b38f972452047c79680071c42017c0e48fa50b3205948c78f010442064c3ee880510b2001c8fc91f6a31f45ac710804300d6001c2cc816503923e9404183c31f7615d48c785c110a2213c43d887910221f4c0c9821f245b0314424ce210086001c2ba8393003e022474e8039074b0e948b6847d22fa3f32421c4dd06422124421516587be4592915c5b3215d48a67b381251f61489e2db8e21244b01ac8575223807a459290ec0eb2433007c050521780d648562d790aea41f16548ff9162a2d747e48b55183a3020eb28b5ce2122d6460c796812b03923ec28c1c007230648547b380d11c42019c0038fc107a6483c863c5972432431c8a5516b800e3f041e985971f4a485c90780071f4a48547b38fc107a605942cb839522d5485e43c884f23d948560038fc107a6483c40d91838aea3eea40dc1650b2e0e548a5884f10f21f4c40d91830329483e0038fc1241e0f247dd47bb8f760c84424c8491001483e7cb921d241e06dc710520f9c423cb47e08fb1024a3d9c06892151042211c42b920f242e001a910c5ef0ca5484e0689212a43f0a24078521d9c423e5c0db812b1f61486e40287dca43305941ca87d3103606548e083aea42f165c8f652159c4201a400383d30b2e0e541d7918b09363f3c909c2e3022d484602190f0a41f06cc7d2510b82ca436c111910aa41b0194041520b801e0312886c165044619848865209a2061702903c6750b8145ae3e9881b032a064c1d782bd0442126c8b552058d42) (ReplayFast.packedGroup 6 0x463c77280d1218a0af4184819501e211f400440e981d23d747c787ad1f2619dc2e3885110a6421c419880508aa3c8c29b90c5061a0582074c2ad01d23e82156d1570cee193c8d240e98b32016c2ba90e9231e065442782bd0c9e455c7af90c51e4902de05b80e90559152e21991e2855b07240928fb281d302dc0e48035078603a477b8efb00be0b0c7e0820b8aea3bf2074c0b7006a001c07481c9024a3e42074c1c9078616641058fad055a152c7d780e91a1d152e03f909721c10ab60e48fad0aea166403f83c30b86483c4278fb721ee343c84b8fae841701641e191850c9e213c15640b7806a001c05b8eef1dee3c0c0e4820b1df50b860958ee48417166403f83c31dfa1cd48c790e91dca21440689087022e443415e8e5f2246002423e918c816f072401a83c3000e02dc7b48f5d1ec2082c7b28d0f21ee213c1e182ad8e6a480a105c1c900fe0f0c84b8f62816f00d405b83f481d343dc427867322a5033668790f7019902de05b81c9006a01fc04083c301d23e447d98d031a0a3eb402d8575041603448a08117057a0df40ca90e10e560b847da87d304060d02105cfb30b323eb479391df100a463c2d9880f0e1e1cac3278fb5232a1a8415e870881d3001c074812b1e5e03448a080eb022e054c13e90dd05cd03a60748cfd19fe3e4c39a812b0aea3c8c0689141231a03ac101811702a611f4144827d0682082c15680a71f3a10341cf8815210e21b442886bb0a9643a2074c05b0e6a04ac07485750f56448a074c0e91e520af486247ad886a42542d78f9a8f5721fc15e811701a2437479940e98b32465432780cd909e480a05bc1c9006a01fc1e1800701d21eac3d6881f016e3e5482d8f92816f059405b80cd07263ee240fce9b1d2a3a64687857521ee213c8ee40cd810e016c8fd80b71f7200e406647ad9f5e3e4405b8e968f573f0c7cc8e9f016f016c04384331a1e1fac40f82bd0f5a04540a480b681d3072401a807f0786001c7958fbf01a2450408b8149057a03a47c88fb31d2e016c2cc910d20be4652074c0e922be3e6474f805b010e00e43d580b71fa310d484a85af1fa11eae3d587ad210e1f5c87c85412329457e39a91ef22be3a528f7c575221a421c42885c320f7164484a4fbf9f7e04ac7918e711e5e166488685750e6a41ea795cfad02563ca40689141022e052415e8f2aa2bf016c89140e981d2104c02d8e9f224715d47e0c73503293cae7de8f931d32016c2cc9195010e1f5c3d68f2b016d3efe7c88fb30b3243748ef40cda21a203c327800b232a03348df4f2b886a42542d78fbe906b19cc29c8455106a171a01ac007006a3f048918f2b1dde01a41df8eff00c206ec0db81b31e063bec77c85970cee47d442790f70a8d3cae89181bb000e00d47e0912322be01a41df81b71e5647ba909c5730e5a170a8f7c1251f5d443601c910ca2bf01a41df8f6500ba10cc0db81b323dd448e7e0803522be448c8908eff1dee168c777805f039e3bec9098844a247457c7e08035000e489c89152298afe4712891cf2b039e44847b28f951f5e01648915227839a457a5d2d22715fe03ec5d2522781fe03f457b515fa2be00d47e0919f244e3bfa8bdd19522f60eba913ceef2447127c53a521d81fe0eba909c7db1042151a8afd19f1f82001c9098a710866457c7e15213a33e3f0401a80070392484c02c921d08663f147e18f951f5e4614161864f109e29d452580fd05d627bc2d6837d05ca055414185330e0629dc387844d0b8d48767e08a70a42707240038f651ed23d747b084331a1e1fac87b884f05fa480e33985c6a40315d474e51ff94ea03fc52551fd86460bba891c2c31f46088433c8383224547ee2cc85a31f8547e607e8a52a12308848484fc19f82001a8fbc82101fa0ec28fac7350b8d47be7b08f691ebe165c39a867723db0eb48b885c6a3c70b0c3f551df9f5a3c9c7d990e1231d45ae243916a969f2dcc0828b4ea3b313a429f51d18b4e1cdc8f151838a8243e28c0d181075d45fe2438a72a0b7165c219805d0072460c8864bd7893e2f5a7b1cf691ec23d8c7b58f5d0aea016c43f4fc1a0b601ac7e0917ea34b213c2e3c5c70a8217127e2c43508663f128cfc06b077543868708fb70e3e3eca796c7211e5944860358fc09a17342468584faa0cb0dec832409b882643e201ac06721e2004408b82bd0226052401a809b1f82010c0208007039a06ec0e7919f224210cc86f812b1df544868908efea33f29c401ac06701363f0487880410022001c089811702920af48cf8067039a06ec01a843322433a6c7ca8fa3010e016c1109120a33f3bfc1e28efc806b00d41e28fa11f26168c8964fcb8016203a04dd0f1008200ac0088067000e045c15e8fcb233e026c7818eff1cbe3bf42cb910d101e421c327885110d6454c77b867703663be204dd19f000e019c87880410022045c7e5804301363cae2198a7081d33a542098f92813700ac7e18e9b1f723cac0438413221a204c3d3809b01c2038c51b8a73061209f415880e91f5e0d543698a5d060a29ea8cfc0670775465e83c9152a207440c8a94fcb87763f2a8bfc3e507b23ef28b5d1530aea00f442890872389457e7ca8fa31f9e16648ab864f109e454c7dc515d8b2e0eb28abc05b23e945562cc8192906b20d442b51538aea1702884c5970cee0eb48848454a25b))) (q (q (ReplayFast.packedGroup 6 0x3e478c83c300ca3e240d98ffb1e5e3f84092900f0386073c7eb9035006e07d42bb859902c61f2485f810310a240ac2e083ef0cee40c207ccf89010e3c9c07c8149032e3f84797c1b71df9065e0d98ffb1ece168c2cc902b07e240d207ccf27078606cc7fd80871f120164797902b0972127c09289f7201e03e47998197036e3f82799c03703863f5a797c09507e20fbc8119035206210a41c980390826443445889f1101e03e40054a7594ea03f44f74f279f123c9c7978a75099204948ff8a7b0622403a797cf89233e40ac1e98125206a3ca60e7900e9e4f3e2425c806b1e13020c021811f1eb106ce0d98f289e0f01ac8ac4efb87de3bea1edc1751fad06ce0e4900f07b606cc7ac81cd037e40d47eb859921d615dc79743db87860f6c78c805b03663d640e6903507a61664815806b039206fc8078fd721d61f243278193045e485481c41b380860f6c78c8f071f12019c0688f092056017404183c3039a06cc0e481bf206a3f848078fd70e6a15dc8634f0980ce0f6c0d980831fc207341e183ef1df640d2783c1c91dfb049480743db839a40d481183df1e66408c0df8fd7039a40d41ed8ee1006e15dc79381c9201e06cc7838efd1e12010c81886551eb243ac3e7881721f210342314f33a0460f0c0408f069e4f16647944f0780ca020c0e681b3206a3f841ed8f270b323b8400f8f0710a2213c8438ee5221a40ac1f790309e4f0f6c77081b31fc216647939031221a421c4288f069e4f0f6c77081b3039206fc7eb80370aee3f842cc900f00ca020c1f7902b00c63c9c0818735218e3e22797d0bf10a21cc42e14f09806e15dc7f08599201e21b48a9903110a2213c84390bf238a43ac0ba847d1eb20a240218f09003e03c2784c04300ca3b948158f0587de020a1edcf0920623c140d981bf1fc23f5c2cc902307b63caa784c06500823c240414f2b807e15dc2e08851210e42fc87c90f3081a07bc8ad4f098112019478490390b260f0c1f7902b1e4e3b94794c1b31fc13c9e4278f069e4b197481c4f23a31e3d62784c23b01893c1e0e481bf201e3f5c39a85770b853c0e03283ef1e0640c2782c0651e07197c33b90391ff63bfe11d868a9dfb0104770867310d93bee040903120463c6410e8ffb00b615d42cc81c9201e1cd4891918f0b860b0c7ac88511f12421c85f80d1037e3be67eb842f807e47140ba847d243d08762cc821c885310a4271842e9def193c772886b003e46fa081c5a300c605941ca864f21ee3b9443583af010a040c0054eef8b46018c111843120dd136601e84d89dcb168c031864f0bd717ac0c944bf954e2ab425f8a9e99ff08fc2d8909c90db465c886483580520304140837d05d1207e23e8547851203ba170c0610a8d00d635e856c800700d400182e11dde06dc0928efa85c300d440f8003037606dc77d8f031dfe1cd41708f09093a1d1455342e19df621cc1704035800606ec00181b700691eae1ba8390855b0174437822523ad00d601a8fb3055a001c2198003024a3da4547849d02563f544398f2e806b001c1568433006a0f0c397883488ab09f415842ad800606dc0018069006a001c1568cff0b6242541fa42ad90da00d41e18007103e3f0c7e787ab0b8e214c41982ad08a907a60f4856c9c4341e42e34cffa1263f12464c4a10de521b60d980028d7743dc35d4855844a289241cc55b0c55207e00180692125206e1aa86de902b41e42de47eb88662a3a3e9c57b010e00e40fd809d211a43e23d6c48f01e11eae7e187351f5d152e20890ec89b3121c1d043098a6e056a177c51709590ab62628a8e81a716bc84a40cd80be461205dc2a9091d02de2ba920e800700d41e1808100fe000c2f383f1039a17940e780b701761ccc7c840bb81761ccc77d40bb800e02ec10587331f5d02ee3998f9e816f001c05b8ef71f2a10cc54a40b7800e02dc77c80070cf22ac205bc0b70442082c46488c7145e3ebc87d81251eca03448a0811700520df48c840b79f463e7c219854b0fd63d7c15e811701a204ac86f4003806a01fc04083c3000e02dc0e980cd1e063e647d3820b1f863f447de80bb055a41ec7cc820b1f863f441cb822100b6468489690910faa05240428003210e45b47e980d31faa16cc1dc830d02b1034e7b48f990dce0b2c25091f9117a28a408f802906f63cbc06982ee855b0ab42c885a11faa0b741dc87271fa50ab689681490226450406b84d109aa132454c8aa301d3144c24840bb87863c0c7cc8fa704163f0c03f8fd10442016c0748f690cf214e422a882f0f52193c05d80fb031d082e02d90d881d301fc83d8f031fa23e647d381d3225a052408a8311152903360038035016e074c074872f07860ab40668ef71dfe017c105881a819b01640668f8f1f2a19dc2198308855b01fc1e182ad1dee3be477e805f0b3238842ba90e91e0a483c0ca88550b5e3c2415e88390772136478342ad855a1eb441a42ad80b216641568fa10aea43a4907819510aa3eac15e88390b660ee47d484d9890a14e407f84d881d3001c01a80b70e5e03a235dc84f22a508768ab8677220503a60e983c301d21aec77b8ef91dfe166433b821d0b8e3884427864f21ee21ac0c9821f057a3c148c591771e111aee0668f8f1f2a19dc219805d0613165c8f640cd855a03347d140e980fe02041e180e91dde3bdc77e85990aea) (ReplayFast.packedGroup 6 0x40d402c8e5907d6080a7d0c40d21f1080e0d3903504063f5c2bb90390b2643647d082ed10ae469a86cc0591cb2013c02980511f12464c78c4fa1a0be3d8e02c807d1cb13c960918f8881f3011c8c686df08fa0a2407c91c48407417c02c8e5904063c64028807d04063c6481c81a7206a164c17690d910ae3fec33082a08407080c7ac8f25205601c48928dd780b2396408e8fa08407016472c80491e4a40ac1cb816704063c640388089005203447c4805320be01f43cd864f034e40d4062821f22aa04847f082ab8356403a101d05f0556080c7fd42ab80b239640289039034e40d42c9866100fa0bb442b82a1a2a6408a101cdd71baa081c1018f0105560a847b183411f120e240a98158a1b3016472c8051034e40d481c879b0c9e06a47f090c9845e4552849c0d1211b3e2483dc05902463962823c2a501d53c9681c81a7206a164c823804720463d648b581a71e4a40d2823c0591cb240e40d390350b26411c78c843f220e417e02c8fd31cb1411e02c8e591fa6411c8114f238b26197c2188f22a08f40e40d390350b2615d4823905ba10e21448d350478112069c81a857523c243e2818c06d233510ee0948f58834f016472c81a720560f5421d90229ecb01f40168ee0887740e40d3902b0b36016472c80571eca3fec6e98033220e01f421b843b08621e743cd9087217e193c87b8fd1075e3f840d78fd70b023c247ead1c521f22006283846b0836209440041a780b239640d38fc380aa3ed67b38fe0834f3e647da8f8f2062016472c8fc3034e3f4e01990229f8701641f38e58834f3d947fd90391f6a3e3c8188071072e016472c807d0f3a1e6c3cf90870c9e443c7e88fe102d23f0c7708089008e069c01480d11f113f0e8118fad035e3f5a0d3c0f720723d947fd8fd11fc205a47da80710b520e5c04480471f864274014828103720ba40d380ca9fa316748b74fc3808e3d947fd90391f6a3e3c8188667043e096c0f791469f6b3d947fd903900b2396478c8fb5201e3f0c3278fc103723f827e7c49b21293f0e7da900f1f86016472c80510f3601f47e2c0591cb20f848114fc380b2396401881c51fad3f062ce88669f7f01d485b4fb7a01e3ed602c812d1cb13ece2068faf8b0243e27c7c5a91f1d3e4e2ce802d1f253eb62c0809a9f57166c0168431220d3e9e13e82e89f47121c7934f6580b239640e58f649f4305447c44f9d82a201b48924f9b843e41ba7cccf691eb13e562ce80551f2708bc03e8f91a232064a7c7c3ed056d3da602c81291cb13d9e02c8e5903723d96096900e9ec7016472c8121023a403c1528f589ec314dc0b04f5f81f6293a797d20b01053cae33b83cf0b813ca61e2820a9e47461c1d64f09806e07d48794f03807a0a3c0ba4efb80be0b0c8ca4ef984b644442e3486d89be12da40ed0bf10a217020d9c4332211065e01f8581106a0a3c07cc8190f2605d202cc1b31ff603e4815886d1fae016401580430082408c7ac8ee1078e121c0fa8f2680b3016403391e500b203e4815886d1fae065c3eec5812045065e3ee90351fae065c40e902301a200fc7ac883510321e4c0ba828f1e51065e3ee90351fae0a240cb4835890e47120cbc06703663fec04181bb07e63f84818902300c6168c105803f1e3205d40cb87c8903b019c41a87d5103a06ec7f080630b4621ac8e083ae906b421c811803f238a11f424380f11eb11f767eb859707a615dc41a87dd201e1cd42e18851210e42fc8758f5901a210bc811483583663fec01580430082408c7ac8ee1090e07d441a47dd8aee0f4c2cb81b31ff606dc7f080631df21cac81d90231df611f424387dd1eb13bee01f8577106a471440790870c9e21440c982510b813be603183d30b2e019c863902301a23c8a436c0f9205601640e3903510da070c807486d90da06b47f0486d8e6a0f4c033806310da3d6406890c70aea408a436c5970e6a463c8114197a1ee3bdc24d83ae81f3016403381b31ff603e40158045008601048118fd71eb23b8424381f5032e07d441a90b7206920d61ef8f26832f0f0c79340f980b203e478c839700ce06cc7fd81971fc243c41e183f107de408c81a90310aea166433b85c110da2144770908701123cac4028fd71eb2059c823419780ce020c0db900f02d20e5c03381b31ff60f0c1f883ef204640d481887350cee171c4289087100a44347ac91371dc103e602c81b31ff602b487883c307e20fbc8119035206215d477d86771fc206dc80787350b8e214484390bf100a3d6406881ad1df1016607c8ee100820164815806b032e40d41f88082832f0164815806b032e03e47708041106a3f840418efb87863bea41acf2f1f1101667c481971e32016424f88351fc206ec81a81b7035a165c1e9900f1fae0ebc39a85771e0520d602c81b31ff6168c864849f075e0f1c81145eb8e6a403a0cbc0f91dc23e240cb8fd71e120f0c2f58fe1036e06ec80790350e6a15dc41a902b00c2127c2cb83af1e0745c48a5483582d20f0c044806500820e5c78190231e56164c81c8cff047e20d22f5c3c3032e3f5c2f5902b07e2408c81a8f030b323caa2f5c05f0112019424f85a3075e208c90d85ea9e1303e4770806523953bf624f83cd075d065e0e18efc81f33e2407c8f19032e3c227aec04501053c260328f089e67011410b4f278b0243cc84191c4832f)) (q (ReplayFast.packedGroup 6 0x1642d18fb480b3016472c8f250fba171482f81a704060e942a3902b054207f405686371ba601b47b1879d0f3642fc32790f302ea3d641a48ffb036a072c77f8fe1201e3b844358193051607cc16087ae9eb33d8c3ce90bf210e3da47ac80d10fba3f142e2905f0542016472c85eb1dc2011c89147dd8fba17127b1cfc520be0a847b145c59fae17140fe4dd78b46064a2f5d1151e110e961d290228bbf126c85343a580b2396401981fd07860a847b1879d210e42fc1d28fd70b8b07147db43a580b2396401983c322da40ec0fe85e50bce177c0d3858102ea4714144847d20d61b82150c1fd00b23f0c72c41fd8406069c02c8e5903fa013c029805500ae3e247f0902b0b6208fc1d183a5212907f67cc8dd72056069c2d7820300e247ac02c8e5903fa3b8401682a105da3d8a150d035204615d46eb902b0542069c2d7820300e247ac42b85c483fb07f47eb804b02ce0e5c10180710112424c01442a1a06a17ac6eb902b034e16bc101807123d6016472c82a110ae0bb4811803300f90a8681a81fd1fae06ac7f08599037a3fec6eb902b034e16bc101807123d619d415045c58b86171c2cc86551fc208fc2e24dd780b239647e980591cb240d41eb85971ec61e6c32790f71bae0eba67fc06f19fd429e0a8806d214d375e24d81fd1fae080c02c8e5922b245bc7c48dd70356403c09391c91eb1375e1018fe110d60af408a90c51bad45be02c8e59024203fc807886b03563f828acc20300de01b47f08f89228f03fc4354ef781aa03aa0fecef703f942362bb80310f3a1e6c85f864f02c605d48aa834903be3c6277bc20300da42326ebcdd71eb107f602c8e59206a451c81583d70b2e015c10191591dc2457c8b78fe103fa1f2432790f710d60ebc24d80ff1dee3e228b7c0591cb2015c1eb915f1ff6080c0d38cff047e06c480781211f120e9443b515f8062445483d515980b205bc1019159034d451e0b78203034e016403891471dc245660448eff03aa08fc0625147a06a069c2d7820300e247ac02c8e59006205bc8a3824d20f6076c0ea87cf19fe0bb416c807d00a63e228a3c1a70406016472c8ffb0476031c0a88f2483fb40d402c8e590062058c0f981fd03de15dc0ba81a704063fec11d816f015a18dc6e9818b0b32075c78c864f109e170432a838f04e93c662cc805522aa465413c83690f5f08cc3f287ae908716642bb86770b81120e2d1803100aa441c03e879d0f36421c85f864f21ee43e48e290f302ea21ac0c983af080611ac241834904f20da40ef85251085151e0389214885f122491443db89360af48bd4203885e3f1402c8e591e320144811803300fa0bb442b879b0c9e080c7f08547234246547fd82bd228e40d42ba85c30e1e0f6c1c7831a87b710bc7e280591cb23c640289023006601f43ce90bf1f320a2415283daa28f080c7f080591cb23c640288fc5204600cc03e879b0c9e151c8d08ffb039610ba2a3c42f1f8a016472c8f1900a2408c019807d0f3a42fc8438f9904063f842a08599238a40d423e81c51fae151c0ba481f8b321cd487445498ac61b82217d00f1f8a016472c8f1900a2408c019807d0f3a42fc8438f99085e012c7eb8581238a207c0ba442f9f8a016472c8f1900a2408c019807d0f3a42fc8438f990a9204847c480d1015610bc23e8fd7238a0abc2bf903a8a933f1402c8e591e320144811803300fa1e6c327879d210e3e641018fe101de1b7c23e8f890a9247123efc087031e02d4115c1010f19089e2bb80310b3201443ce879b217e193c0b1817510d245548ca82790692089c115808b0fbe080289bc6870c993d9e01783e11069115e29c84568407080c7b39034a247408c217c581085d1a961a082ab8d4a0a1a101c0591cb2080c7fd8f19034e16c402882ab205601dc8f59023006615d403e879d05da421c42b91c50cea444626885c6a20701f41768857087719d48a942ab80b239641eb85971e320144155879b21ee0b847c48073075e126c881900f05b2431421d510380b239641018ffb1e3201441eb82ab05da215c39a90d98cea171a155c0591cb201f4018812d05563f5a83dc5771e111e862cb83d7006208e62bb90de8407080c0da90348407069c2d88f1900b23964101823907860f5c3d0902a8473016472c805103523f5c018807c8407080c0d48fd68407069c2d885770362403c101902b00ee47ac0d8900f05da215c11c90398caa47d211cc1a70472171606481a684070bb442b80591cb20f5c8ee41a7a24641ec7c490d904063b8402c8e5910ae0bb47b28f1900da069c02a91111fc1069e02c8e5904063b8486c885705da3d9478c884f2072069c81a85c51fae44b48818ffaa25b15dc2c98661103a3c22891d03921b2069c81a85c51fae15dc2c991a69ecb00b4028807c8b8b41ec7c480591cb240e42e28fe100aa43641018ee11f263c647b2879b0c9e069c81a9155043e42f22e2c1a7206a40e42e2866103523fea2e2cf6505da215c86c9039034e40d42c985c50e6a0aaa7b2d07b1f12016472c8f65009e01540288fe11e3244460a880591cb204a40968f59201e0b6484d4f65a1b2016472c82031ec94426016807ca20741ec7c49039034e40d42c9864f0fa242f415e8237232a3f8287dc85705da01f2870c02d0b26197c86fd05100f943660d3903500b20fac72c4203834e) (q (ReplayFast.packedGroup 6 0xac09c90f30f9a443c4868c4d044a47a412c490189ce13e4207842d06520cec10c87e9015e196c918813d027224040b987cd10b6443c304892f01823222497c22504b5240609e81391a0e105c58a8225018231ea057d2311a2a15f463781730f9a1f3c3d38817015d23a606590c2815f31bc01584f909ce04e42168d91082e2c5455d8ae921f20e9c0578c410086038c66340af89f213bc27384f507960f741f1809d1b5236e46df80af1f1e430a3f4c3290676086427c84e7085a1fa46c88c6f11ab105c415c1fb14151fa627384f9085a103c194833b0432196c0258045005605fc41581fb11aa30bc65c88e91a4a088c2ce805504b61fa40c948e98356049c6b448d583f6105c2bd8609162a2aec58f885d0446205c87c83a701ce32b460c81af07c63302415c04b008a31746088c4f0af620ac9198c549057088c2ce805503261f548438f66881f0ca419d821902760cc409e840f11d2059c0b7882b00520e5c48088d503f648ec6378c5d18c2315491c82430cb6088c6338937038e179460883cb125523561cb84e709f210b419d833118da372c6c78da51f8e090c69a8223125e026446a4fc78b3600e40d681af187a36ec1e5805700fa19847e3915292030ca419d821911d204f409d8167113a00a2474c40f06520cec10c813b066204f4480923d11d2090c0b4802924622272474d231027a04e491b88e91b9608940608c9691d348dc09e8139019604ec09e910302d223a40145231a46248d4636523d89f2139c216523183ea07ec6895103a20608941108d38a20713e427784e709ea31f411190c2921b04f409c80ca92030ca419d821909f2139c6ac890118b1103e194833b043213e4273840f1ab231644158901885a34040ff8901082e3522415cc591ab213e409d84e7027a059c014842d1a92105c45a440f881e0ca419d8219220604ec09e882b03ee07ec6298167121a00a2487c433246124360fd84e709f210b462a833b066241dc1208c4d121a0884302892e921b315419d83290662139c1208c4d0442422449e4909a23201f2415c32906760864881840f09ce13e421690771055240609d813d1212242c01448e791ce10542088c5c91cf319420b8d8890570cec09d8331027a04e4120923711d200a448688e710562422474c139121e242c474882b8166322420b8c4c8ffb1934235d0770481103e09d813d18da103c01481671a2607d4194833b0432226a207c329067608648818d3518da18dc09e8139072e363c6d280390b46018c2078d1303ea1604879846b0f91103e69a83971b4a018c2d18d8f007204f409c840f1b76071c61e83cb00fa1e6c235c64f234248f2207cd35072e369403185a31b1e00e419d813106620f242ba923f102e20848e290f9221a0eb41d78507081e11ac29287fd1056110c05682210482235404c8900a47f018c2d1813d02721f6c8ab923d8326467464b5103827604f40b48029072e48f46368d8f1b4a00e491f8d13035a06bc61e8dbb07c6015c2cb9102a47f07d444e523da47607dc44e523b872e48ec0fd889ca47704ec62e8c6118a615ec0d581ad035e316c6088c6700660f8c33585970b82214484391c508fa049c0768c4ea47331bc636857106520cec10c8c5902760cc409e8c550486088c91b81f718a6059c0148c5d072e318403183c91d3948de09d813d120223fc014523583ee314a919c0450096304462781270356316a918d0771899210628d835d1081186604c81448c1b183430c856ca45f0e6c1cb84b4a3eb11242808099028a374c8fa522d8b12123a914c5350dfa043c25b52278bc21be41d98647033a16e290fc74d0bea13ea907c16b02d20902905c109021a00a2901c46f092147ee15791c0a3f30e6421251f58a02403a8f7c6170c1615b236bc6c50dae15b28f6c55d0aa21b828f1c61d085947862e583b307e9477e27884eb096d477680d8e4b079640928ddc67f2375475e2f8840aa06b094431d8ff88f5f14343d79034a393158c37151c18b1a0622124c5e30e890916124832f048946fe2fc9088a34f187421251a583320baa8cbc5172111412632090490ec5464e35b829aa3230d64844518589c212da8bdc3bd077e0b9a8b7c34f1c321adc3de8887206945663ac90890a9316242a4862ea2631a9c23d512383e20a5a890c2d900e6426a3f3c6cd056508ce11987c70fcd424e81a8885028d417e0cc8242a077077c1288200a06b18142868752a0570c7c0f88298a047178c0ed500f8806106a7fdc6cd0eb13f860b781d49faf186c307856c9ec70d7c7b14fd3875212ca7e2c6fd096d3f0e275842a9f6f0d7c28b87589f6b1fdc3e14f638a2e3d8a7ccc17905653e3623784b497c71d945d68b9517c62f7c37581050d6a3e327c4c32d05693db620184429ed3036c15a4f638c3e42227acd0a30885396637882791cb13c962d687029dff16cc15d482d905a110277bc0e102852206440829a9dc30cbc10a482d905a1d8a72cd1310ec5388e1bb8246851b0a340454e198692141c04c80e7028d384e0a38dd3904a1ee2441c5b324491f7620584fa8f5f220c412841a8b8b084c0f2862a874b012c77b42c183320902150c07507750a2e14582a100c6018470942a18516388c02f8e188517014c02a80571ed9080e2c08f0883fb0fc489041a7808e03ca02cc1a7040607f41d285472056) (ReplayFast.packedGroup 6 0x4ec19884e7066e2374344862d0bd21d6439e87370d961b346a282e71aca03cc1628cb1051e24fa46ec16706520cec10985670b06316446e90f50c5d263e365875891bb354427784e70bc614fc29c88dd122226d404c8765131e18744dc4d0382d2347403185a3027604e432790f705c20ebc66a849b02360af44354b37827604f48cc4b2787c21e743cd908721ee46a44248d610e6e359255dc55b0c6524be6a4802b015e160c19d8329125e19f42f78abb184e011402182131a0232c43178581090e10341d388190f26073c7818d44957724bc2d280af0b06004c00a85ef0ada19f46a48c5907c22aec85c8d4d163e04a45938cb0963f015c1f0879d0f36421c87b91a9231635843508d64957701ec6a48c591aa243d459b8aba925f352462c8b1f184e24bc6a88489166f0f840158139009634047d688190f4601f4096812300aa351466a91211a3924be6a48b1f184e0f846ae802b015e160c62c833b06521a24497804b042634042c08b270f3a421c85f91a921f247140ba8d61081a11f4144862f0ac61b8439b87611ac92c9e09d84ef09ea04e47b28c81025a048c7c78d4519aa1fec84d82dd096524be4978b1f9a92139c27a80431962124424381bb1aba0cec1988d1d04862434640822f144d2aee026817b0c5d103e3ac863082ef04e408940af815e35240578c591ab2103c0bb81ff1a020114025892f984e12260948cb082ef139c27c842d015e31646ac8417081e0ca419d821902ee01140258c271962122446ac1271a8912262448cb1054e2c9c58f44899962139c27a8d61092e12220bbc4e709f210b40578c591ab2105c2bd840f00560ca419d82191a0205dc026892f11aa0aa41e091a31ac124be6138d01082e15ec0b987cf03b6205c87c83c3079642dc6a648d5882e15ec077847d074e20643c9817282ef340455d802b008632c407081770f9e205c92183a6815f103c01583290676086427c84e7015e31b42168d8f11aa30f402280432462344c662892f166e3e8c6db83f31a0636ea7d1c41314152cde6d283c7141124be0578329067608642078d8f11aa30f4022923109ce13e42168c6d125e48541f78a0b082636da497c0af081e235461e80451a2648c46c78c6d1b96080c3e6910f166e36ec330892f20ee325a59bc0af081e235461e80451a26363c0159231008633148f88fa291ab02bc2078d8f005631b446a8d130cb7012c32d48d584061f3c1768b371b7623546d28057079601f259bc2030f9e0bb41f18f6500fa44b464b80551b96243411f8d3491ab080c3e7881705da47c47b28fad192e3e3c6db482b987a196e0948cc4815f103c194833b043213e427380af0cb641440fd882b085a48ec46a8fc7166e0fcc1f78d8b2472361291dc4f509ce010c24884f9085a41440fd9241082e2ccc921923b242a32ea921c0e3157549060fd8fc7166e48546c292391b1648fe3418462a47315f4335859707a648e204ec087013948ee27c84e7078e10b4596482b881e02bc32d83290676086482884f909ce30bc20b842d105548e640e81729057103c057865b06520cec10c882b20a300ac27c84e718220114021842d18ba48c46298c4f1a06319c82888e7189e317427384f50922121c5995051989e317427384f507e61a0c85c8c61092219bc1e3848717b5340e0b187cf102e459232dc0af081e00ac32d905118c216bc91c8c670cd615c491d923118a6340c85f90af10a20f0c2e38c5d09a23c9a91dc04b0252313a91cc65b20a23184207802b217231943388c5d11ce15ec1ee90f9102620cc22b50518cb6103c83b8c4d07aa00ac9198c6700ae01f43ce879b217e193c82881af18aa168c8d0505198a615f4681d23121e6314a32dc0af081e00ac194833b0432196c6819051246648d683b8c92a467015c335857107ae165c86f5051a0a2362c1e587d2a0a319ac2b883d70b2e41447b24d03805648cc0fd84f909ce10b46818d84a46713e427385af215e0f0c216923320ee07ec6818c88a46701443e98d8b246608848aa91191ec948ce0288d8b1a4a19ac2b88f650bd60bb468388570356171c39a8d688cb7196c27c84e7085607ec194833b04322cde4738a0a8cb7196c2be8f090f9e0bb4057840f005604f409c90b9165617ac7b2805700aa2cd664692351a512cae1ea83e11b092c961ea83e71b392c8e1c18b2a8cb702bc0fd840f06520cec10c84f909ce196c919804b0b0e05fc0e2842d16462c9420b8d69024e32e2592c32909ce42245924b2781c22aea592cabb163e038458f8331066e32e465a8b25166a1b7417b86a105ce2c9a592c5e707c22cb2591c4e709f210b419484f50782125c5918b1f15762cdc59986b701ce3322591c41711ce35a46ca8cb90d060a4c59185fd164948ce0fd807b00560ca419d821909ce33f40e8805524660f0468b923909f2139c21691a2a46707ec2c2873d247248cc2d286830bd2341c1e1857b21f2444e889807ca473105c683448989122cca32dc1af0cb548de09e8139246b08fc06547d3882e1f4a919c3290676086427c84e70856001c20a8a0a90bb217440b90f89f8f30bc0228d069a07105c50540af86760cc40578b15a0ee091a480c2d922a11fa609d8139024e04746818ccf05b2044232dc1b9025a340a12cc12d18b502be194833b0432103c3f480af24622404629857d0cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x34428ccc397027604f40b485b70052012c6c58d1104061f3c176923521b347ac7b24b5b91221ff461c812919812c5644887fd006e0cec1988da1162a2d6a7eec13b0096411a7cbc90119d12d6e44887fd187200dc6df82a318ce04f409c83d5055a032c6494b2398aa34e469482ad18f91ff601b907705460cec1988247027a04ec19487fd0426059c0bd81af0052440c4504b178486243246ec02d006631723fec03706760cc458a80370ffa237458b82a3121a2c8c5ad9103144242dc5954b5b86520cc45ad4c5386520cc41c84b23815e1a2412982a2962f02bc34482a309f20cec198908f20ee091c5918253962e094c503825114d1094e127825314292c5e5008b1714592c8e151833b0662091c057868906522c8c8818b5b83720e42591ca2b145a179c3c08a2e91bb02bc344832909ce18c446e8758962f095450f48dd827a04e40618b1707da13bc0578689027a04ec2c1862f0aca159c014855b0ac6139c27a85e711ba1c148e88f97096a0b740e8804b02fe480c37048dd962e0fb427a84ef0966179c01b82a306760cc412388dd0372440c5148a2f1402273451186e9013231ca58bc0af0d1218c409e813b0b0618bc2b28567005200ac2ad85e90e6e1b34365873d162e06bc077804c962f02bc3fe8689006e0a8c19d8331027a04e412180c122062c8c6ed8d391932168458b4b239646167458b8055190a19948934b239a4a0f843328b64962f014443387db05da42e4595807c8ffb0a8c01b80af1822310419d83310ffa06bc12181c50d1206bc6118223120f30ac1948331072219941c18b5a8ffb310434487fd0d1230840fa81b918560ca419883910cca2c8a3fecc2103ea310419d83311846090c1118665162d1e9e3288192897f1cf43ac4037854602bc2f7867f23363f742c191bb081a468c0d784bf1822308461781f5040600dc3e687a7013a48dc60a44bf815e17bc33f91a3035e42e42608b2b097d1306018802d18a512fe09e8139015e160c8dd85ef0cfe468c06181af081a0a8c3fe8057097e341c62e81f500fa32243ce87a5013912fe3fe8057015e17bc33f85832376468c20684f90372241c84785e700fa1e743cd908721ee43e41d0854108fa33d424d84c1097d241e05785ef0cfe160c31691a302d21694151832909ce17a43ac862d06520cc435e83910ada241c4b48255130d1ff60578583237610342f7867f217216946c28c6121b2206487c85811a1206bc3fe50d98f4643647b2890d19193f7605788910546319c61c802d1872466492085910b5e16c47ee8d3100fa1e6c83b91aea48317bc33f8648a477012c8fd51af8c9e219c64946d78dae1d628cdc0af1122466c8d78c670bde19fc8cc802d247616b4324523b8cfe17bc6e3884920a23682424c057220a212291cc67f229146be05783290676084c0d7867f0bde468e2d287fd86760cc43fe519b85462244194833b0426466409e813b02ce30e48cd90a906520cc40e285e718560e448cec733070625d28cdc167067604ec198813d035e05ec6119077005230541208221125546661e19215165630cc1e38c2ea25b0f0c90a83eb07a630ca448c89107d60f7c61750ab86760cc409e8139019642ac15b51218c9e21a286cc02d1eca01f46468055047e34a2828c5af0c913f1e10f890c9f4736143d08d069df310cc83b8c889a07158c31947a180ae1e82156c087087e0ab2448c891185e0a8c3978c5d21b200b44288857217e0bb483d807d1a0e04b402a8d6903563492448c2a30e5e224267ac057075d224644882ed10ae4362448cef9112233d48438fa299eb00cc2ba813d100a47148b6847d19ea316c7b28123190a466c66c4cf580fa33d402a8d3d235e32b267ac07d00ae048c09d813d02d206ac67a8cbb009a340a67ac139224203bc1548cf49e0704ec02580ec9df322446088c2b1e0616442ca85991892308c16d909d0356087c61081f50cea3be2781c0390aea04ec2e1918f10a2306484390bf238a45b4101847d188a3084154804b01e522462ba813b1e06170c8c78851210e42fc0968c11183200e410191c522da308423e889118893c0e7818fa390a24362781c5990b2e04ec09e9087217e20140968c111866308c60c820302d230840258d03872e00a24c8c5ef22350a8e15188dd86520cc409c839102b10a8e46e8d55027604e4681811302220af416c82dd1a3a35941518fa3125e1c7c0ca8d6100aa2144613908713210a8e27a84ef09660e5c6b2871f0b32126c09d813d02723e8c01481671a0215dc0ca82a300b6486c640919d0321340e66a8d031e0602ee09d84e709ea03b405d80ea9f470f7c6a44d0399aa340c0218f03823e32c2681cd0319a935862ca871f0b85340e0918c269323010c6a48805196124be2ba8d4891bb316427c813b09ce04f449788dd005235246818d51084e104c6a884ef09ce14fc29c89909a07316409e813b125e23740148d4900720e5c6a685650ad22cdc057858306760ca434483c71a06084c680862f0b02103487c880f0c9e43dc6b08c27109204b46b28d450e7606e47dd8d1c9ac304ec09e83f320a5340e0e281c71a8a04b461348dd98b2059c680803706520cec1098567125e2cdc057858311ba1794317840d21ea0f0c0b38d0107da35246a685811a06203c87c48dd82d234740b38d0106520cec10985670b06) (ReplayFast.packedGroup 6 0x226c4e5889d0052010c84c8cb901c6283a1d3c40f00720a8c01b8257057220c44868581081a080c3e78817099e0e9a486c4f909de139c27a83df078e344485c8d0a906304ec27a813d20a62824021809703ea42648bf8ca8881f00dc12b8c5d057204ec27a813d1062103c82989d50086313c84c80e314e520c609c890d189a20c48258a2090630f7c1e38c6721723182207c03706760cc44188247048642ac2074831806e0cec1989077242a0904207c1bb12850ae612b80af06520cec01b8831008a084c15c91bb054604ec198813902b20e440e781b7061a090c088890d2206103c5104497a2b218c2207c037126213bc27a897d0b6612dc8cf42b9815e00dc12b883100860114009801505460cec09d83290662139c19b84f5027215542a885890572125c207867f23de2b348578159072206dc186831920ee090c88181110e0a2d9c57884b917c52b3605785830aa225f685789309287317463383c918c1103e057858906520cec01b8831008a084c273840e9263250c1ef8930928736141e98d8a92630f1c6d0490f870625a2448c43f126120c60418036905f36142188d90812f025c62e47a589f213bc27384f518c207d468544d99926088469844bf99fa088463d425789de139c09c853f02b505be2198c7a819729bc4ea80991411027619d8331162d025e0fa8d06806f0a8c19d8331027a04e401b84d9013a36740b78db9012e090c69680cb0446324421f8a24812f00dc04e8c3709b2367402b88dd0546319404b800704ae0f2c6c442578bd616046c44097854600dc44884d9035e025a0b7c0af0bde0a8c448803709b2025c33e85a50c9a0cec198846b015e0a8c448803709b2025c19d8329248606bc109409d82de237404e84d904ae0f14209890f18c10f1677c8d8484af05bc26c825718c20f441518037013a10340578891012e160c19484e7220e16442cd85a30b3e31bc62a8c730bde19f40b4862b117203d212bc2a3112200dc26c8097013a104c1e2816f1b0a0f440578a930cfa095a1e2c679054505be04e8c11082630ba04ec0af0546224401b84d9012e13e4273809d182205bc6108427185e0f148ed867d02ce04ec09e8679132642a21e2cc33078a00e409e81391882199c218859b055a466460a8831105e032c843885f043e45f487c416f813a0ca419d816f0426304415181f509b230cc25f8c410862283225fc329067605bc10982a3015e224401b84d92486025a180c32909ce17a425f81d0813b00dc26c8b2509b20274630805711ba317403e879d210e43e42a0890f220d02761518891006e136404b80af09f20cec19484e7005a02740b78b5b0426109c6c291db04af3eac6c8409d854600dc44884d9012e02bc27c833b065213bc27384f5013a084c6858fab24890276566802d054600dc057889109b2025c27c84e7084e0c040d781c51a5235b402a807d0f3a1e6c3cf87a50c9e443c04e8fd104ad0c060168057220a015c27c803709ce109c566802d0546224426c8097015e348403e8fab0f3a1e7c3d2910f013a095e0d78167027604f447485ef0cfa16948ed864d02f605e410f80291286095c4be83010bce265a474c4f9067613bc19884e709ea04f409c824311d14666333843108a534860d781c51a42343c83b8c84959b46643cd864f0f3a0a8c0fa8037015e224426c8097159a49048f852459a2a490e87a91daa4833eac84381ef005a13e427784e709ea109c8ed8d9121f215048838433246b41dc86151f183ea07bc27c84e71a12109c8ed8da91fa247ae0d78d28959b0a8c01b889109b22b3404b5199854607d401b889109b2025c8848acd80ae015469481af1a1125ee6b6812719751e3668a81c51af9025e27c813b09ce04f46338c391b66368401683d1072a015c8cc91eb03ea34440b3842707f2362c566897b12fa025c014804b1982037c1d0c79d00f9037e843878d01be0e828f5cc67187236cc6d0919900ae0f44016807d0f3a1e9404e9234a333104c6c544d98546224401b9199187213646c5813d02760e5c0b480290056319c6d98b5b1a22012c66081ab024e35d25adc3dd16b5466626c81b92331468e1f083e71b11466601b815d86520cc41c884e709de14fc09c815ca1b304b46b447fd825a32d226cc7fd23e200dc3fe839709f2139c26c842721b1136626c8c23006e30dc3fe82a306760cc41218c410446199c5aecc37182213e42738427185e104c5ae85e516d5136615180370ffa0e5c27c84e709b2315402a9199084e237403e879b0c9e3f4486c8c6ea33701f488c8fd0a333136401b83e718c913663fe91f109b143660578583067604ec194813d21b1136615180370ffa02bc2c1839709f20cec09d832909ce04f421384d921b317bc33e862f0426059c85450838d7a1d6226cc02d072e04ec09e8b1502ce00a4025908300aa01f43ce879b210e193c7e88db91b22331c20984d8a1072c5409e813b072e059c014804b1f8f04a46564b15805a2c546968d2519fa2d6e10190831f592c56016805500fa1e743cd90bf0c9e3f4468a82031b211ff601b88910546319c61c8db31a62362c02a802d08260f7403e879d0f36421c32790f90a82219c0c98fc7192500de44882a3006e1ff46338dbf187200b458a8b5b233234c402a8fd10faa1f6c85f82ed00fa0f0c8558c9321b22cdc0258d8b0406)) (q (ReplayFast.packedGroup 6 0x1034455807d20a627544f7879d008e02c406f8cc4816b026c6db823b187a42e46d28057027231b405781b51a6a168c83b8c97113a412c05a4b179b1e160409e80a1008e3d9c662489d87aa08ec61e47a7813636dc11d8c3d217236946c783cb14e108ee19d8329027a071c0e68037042a01040504237827604f40b480770051040602080a28137111427384f9084a363c11d8c970202344c04d8c6d046e44a40f78041187a0f7402886e58b0200fc88a90f28477227411d43d18f4e43ca11dd07700de34d43728d5902720f4411d80c687a336942d1806320ee019461e83d10272372c2188f9b018d227604d8c6d088a1b946ac8237027a04e4038826101811b96080809b18da111419d8329049a085411bc4f909ce10940534101813631b4024844509ce13e421291288137025404d8c97113a040411b8d3482031b940808c3d0136325c04a8b171b762d6c0e080ae96b701b4207c1c5081d2c5e0808c3d005a015403e879d210e44346c746e5820230f4016809b0262344c3728dbb07d215dc58b8d3500aa438403e915f21192c5e04d8c97012a08de09e813900de02bc11b80c08dcb344c3728d8e913b04041f38c3c8dcb040461e802d07ba2d6c7d68d59103206d43d18d350857015403e410181362c5c64b409b888a13e42738095085604ec09e809b187a040421a84331b9636941cb85af00d642bc6c78413010222cc0144101888a13e427380950856363c2098a7e8137111427c84e7012a10ac19d83290136040401b821900ee22746d2454d824633b2080c09b005a0f9c0d48f651a261e74843854c81370f9c7b29119010e014469a809b19da00b47b2879d0f36421c00582211ab204043728dbb0a9a0704689454d9f5a363a080c02d058635e40e58dbb037a344c3398238813734d4016805107ce3d943ce879b210e026c3279195057a040204dc5410136363a080c79b21ee04ec09c8d0f1b4a01d408840b59f223d92005c1650f52193c0c9818f016a1534080800a84730fa42cc823896bb0884511489d886622720a7c52f029d2ce62b885c0962f019483b4b139aa236e47e88d2c95e3048c6784aeb9aa210c46a64acd9aaa0f5c6a6497d879e250e21a84331b51243621a8c6e913b2764506809914fd1fae81f89e2879f13e427784e709ea32448618431191906ce1e781b28daf04e40ac440f99da0a8e0908d7882e700dc2078c1500de308c0368c1d0fd605cc0e28c2b0586304461386d7187a07ec194833b04320cdc19882e5140905ce01b840f182a01bc36b804f187a30440388c331846168c61081730f92193c15146d7984e227436b866518811b5e2f787eb0b4a227432a8583006e103c60a806d183a01bc61180711866006c00e833b0652139c36b81c5042618b418083c310c603d462446d78bde16942c1806f184e46cc0e886d703de01b460e8071186601bc6118c2b108a1f5c887821f23711b5e00e801b0bde003419484e70c5a1b5c0c4489d8fd600dc2078c1500e230cc0378c230b4601b460e8c11184e013c2778331066e13d444e81f51842071461582e50586243433e84b5093e2eda486cc23184e31041119126913b1fac01b840f182a01b460e806f184601c46198c27009e13bc27a8831188219f425a849f154920c611191e71fa11fae01b840f182a30443f5821f102d1fae60a806f184e30e40ec8c1500de308c02780711866168c0c987d7221e1fac61e87d5217e41ec610858b001a04e4418885983de46c40c44831982a01bc611804f00e230cc2d181930fae443c33a825a902f04e4063440f984e00dc2078c3300ee308c1108331015a0cec1208c110652205c10c8c3d03f6280240bc817184e00dc2078c3300ee308c1108331015a0cec12088310cfa1a246208c37086a2892418c40f1866205c2d48c27006e01dc6118221066202b419d824110620f0c1f69149186e2d743338c40906320c440b8583081e30cc2d48c27006e01dc611822100ea307419880ad0676090402783290bd2216461581c50e760c441098c4905962c4a42cc221183a0b0c0c787d7221e46e2418c817081e30cc613803700ee308c1108075183a0cc4056833b0482304419b81f51842071461582e50586287240bc037081e30cc61380771846088419880ad06760904608804f027230e42cc91570fae443c3f58c3d102e47a48e748178caa198462085af22911fae0fd866b04b5125e0dc8c2a881f0ea401b84ef09ea103c6118073183a12d424f84970fd630da24bc037081e308c0398c1d093e13bc27a83a9096a3044613833b065204e424b821f044a31043e98219187a07ec57580b316711f4e2d89238892f103c6118497033600da3e7c43f16e5125e01b8073183a127c27784f5075212d4514440f875202b401b818b00f20cc419d8241184e168c6088087009e468484887db0c9e10cc21f8821109e30dc6208497075e462c24d8c490b5a103c61c8871188a216461587311115103e2d6840e892f0f4c61c86830191103e3418c2f22921f4c61e43a78246314215cc13b005e13048238c4e854704e40c98257843e031a04bc12319a900de12b8037012e02bc04084f906760ca419884e709ea04e40ac815b08be423c1c881c301760c6418982130922125a04bc03706520cec04b821302f6020a04bc0371eba0ae401b82a3027613d409e83a7012e) (ReplayFast.packedGroup 6 0x4e403e879b0c9e43dc1d7849b10ce250c63e486787ae165c01b804f00fa1e6c87b83af0936193c198833b048201ec03c813910ce34744a1cfcd10d5219e2cb83d7220e10cc0259157164634b433f80c8855b15d487c40b9806e013c6aa8c67192600b41ea807d0f36193c05c8ce900e634c42d188668173012c6aa8c9318ce00dc1ea82ad1b7e17bc058807b01ee01e42d880b91157087c32940b980960f541568dbf0b6217bc027802d00fa1e6c3d48087017210cc6d988598cfe20ae0cd864c82df02c401b804f06760cc426087cf00fa1e7485f882b02de066c120482b9b4235343d281631a1105be01b807b03aa068c02784c101621f3c03e879b21ee20ac2cb910702de1e9c3d0865b22be1984637416f80f6012c2f7864d0caa19fc3d0816f053920ae01b804f098202c43e7807d0f3a42fc6aa8d1118ce080c6c547cf87aa0fac6d047a798f621bc68a465b959a35346408d551aba164c2cec43f220d02c601b807b00ee02c40ea415f8b3a3f440c9822f190102c6198803700e20cec03b824100ea013c006807b00960764058825f02be35746a48d1d1902355462c83e31f25057e0af865b1932324c63e92011911196e15c879b05da193c42b84d910d23f046df44d99a6234e48f98d2484bf17bc2d7867f0c9902c603d803700ee076419880710676090403a865b0162057e1f58ce91fba047466040b180e201d403b804f02be319c6748c931a621364058415f801a013c03b807500e2002c09c815f220627a45108a25076a28a412f80fd18ed097e15c84350f36448469c400b992233946328d2d057200b404382210015057e00d804b0bde162c00e85af0ada01c403a8077009e19dc0af8c7d18ee31342cc802d00fa1e6c176864f10ae458c2e08ca10ae61a8464e415f8cee013c00682b90f3e443c025858b001a04e442c84ef09ce04e412f83810a7e057a15cc07d1eca0ae232dc03700e232046aa8c591aa20fa47b2879d210e44346a44651964634722a6c4212251120e5a78af2881f13bc19d8331049613d425a8c7719a233846788cf9093a08bc3e742dd8652139c318862f0b121d6206ec13b027a15942b38028815f13bc07b84f5097a0cc419d82411aa232046a68d1d1aba35944a1822f09462dca04dc5ad0c99012e025809b1b6e02bc61e83ef1b4a0fcc6dd85971b1e03746898581078604ec09c840f101e421c87b885105c235848a58ced1baa1cd40338d7905ba0442207c04b015e30f46c780dd1a26160401f83c30276471441a847d198a0f4602180ec815f1534025807b015e0fec6d280571b1e03746898581007e0f0c098848300fa1b9469a879d03de01cc84381b5162e00da057cd8f01ba344c2c0803f00960f0c09c8129198a048c0968ced1af2056403a80f9071e02ba0c2c3c300f9037606e80450cb630f206ec04b013636dc0c28dbb07e630f40e280dc830b139c27a83d1091e3c0c04d8db70096061461e83d11b9e1cac6c783ef1b4a165c8c78cc487a3061461e81c31af20f440958cc487a304ec15780ea830b059c09d813d030a36941cb802900ea15320c2c04b00f616ec1d483fa816b087c05a404b8096363a05ac64f032502c60168f65010e002e005879a8097012c0c28069187a00cc05a8d5900ee3694058804f001a0cec194813d00fa1e7484390bf07a215042cb90f91b7610340d78d13042a43cc054923087a3012c0c280771b4a02c40348c3d0066013c03e879b21ee01cc1708cec830b02d4058804b030a30f4019840f1ab234d461e83d11b49103e05a8d591a6a02c4025833b066201c464b8241044228821e8c04f0b46048c676806d192e0a8e4848866830b34d405a8d590162012c19d84ef066213d4032806b00ce325c1208da519da12d4110849f16c502d6058804b09de13d405a8c3d00d6019c6d28ced096a488a05ac0b501bb04b46bc40b582724582058c04b016230f41f183cb006636ec6d2807519da02d4689858101ba072c15140dd8096007400682371a6a344c03a8ced00e2325c027833b0652356410a822101ba31b40438f0900161f2206ec04b001a04f405040b5809601d420740b1809601ac1e38da4809702c46dd8d8f07be02d463680b11b76363c1e89077192e021c2ba80390726139c27c842d06760ca43288c3d01962754455821b009606146628a3701ce03748e280511f9519461e88d8f09ce13e405a842d18da0cec19484f5008601142488cc50436121c5678bd301322cc21e8d0771b1e02c46dd813b027a19441e48da5072e48541e880288ca304ec09e905287a3325c0b48d3506760cc46e5824b045e227a11dca03013228e205ac0b11b76363c05a8da5242a372c11d802b0082011c61e8cc507c645942c98d8f0aea416a11dc0b11b7602d46d292151b96164c1cb8d8f0aea04ec09e8b37014208dc01482b703de34d40b38c971a26016c117803f07a1081e32890f2816b02c46dd8d8f0aea04f405a823b105610343d380a103de081c6898b5b807e22767d788190f2643ca415c13d01461e9e0208047105508ee1e48d8e816b02c46dd8d8f0792037c6c7840d016236ec05a91cb187902d62ba8033016a43e206fc33b065204f405180a70092085205ac03300ae444a058c09b1b6e04ec09e81390f4e42e411d8da5187a0e5402b80b51b1e0f2c0199077192e10fc6e5868308c6))) (q (q (ReplayFast.packedGroup 6 0x341c65c85771b22164c2e08851217e43ac08e8d69120233721fcc6770092011c1cb804b0862341c65c8c890aee014403e879d05da42fc42b81750b820a542ca85931b2a36641fc8d90886319dc0248047086204e440c90870f46214403e915300a2014c2ca8c7719420b8c8a844318aea19dc8e2843110a24442218c575238a42fc218885705da01f40288c7b044e31d2218d0bf0aea471423e804b22a6171c2ca870f086232a4666817505121ad466485890e1510c68a9859523e642fc2ba91c5072e012c21782271a2a346c68b83f98bde1a842c4911a847301e412d83a1001a01240238d011a9224bc65881631902014403e879d210e42fc8e2822781ca05d20b1c139224904c603c83a1008e096c098807d00aa3f1a098c07907420124023801304b6026c04a82ed10ae0fe40b180550261058e17688570f3a421c1cb804b1a3a349426c8cad0cee17bc2d7842f22a634f42ca85891a821a842b641318aee1e7485f817502c60d2417688570f36193c09888430472455432f81df044e3c621fccd071a0233f42ba86770b3217021d0c25b01360e5c03c804b027604f411b83a1081a0fe432d807d0f3a1e6c843864f086243b46838d2502ce21a401480711911196e09d813d009e0154014816719f90fe604d8397046e01ec7f043a1a25201e212dc09b072e01e403d804b016300ac0198031005e08dc6838cb90b1608440c482a503b1026e03c804b027a026c2f7825b016200ac01983a10cee205a1d0c3f9009502c603d804b027a0e8432d80a30a9a02843cf81ef04222064058829c8f3f103415683a68cb70e8432d879d00fa013c3cf465b8cee025402584f909de139c27a813d210e42fc41790ed081a02a40f7821102c6196c685482f809604f440bcfa30f9f084405043a18096003402487cf014e10341d09087055a36141d38d070cee1e823e7c049001a025427c84ef09ce13d40f783a1210e42fc0b18d0b0cb6341a1d0c3a10f3f04f409c805700aa014459a465b8262015c2cb807d220e1e6c17690f710ae196c1d7425b8096353402b859704ae01f43ce82ed210e42fc42b825b086224bc2e0865505b910c620684211aa243b46a4425b809607bc10881631a0102c63c98162813701e409d8139013602c412d84311b5236148f9857510a2215c84382ed238a01f423e804f00a6338408882d91ada049c8c68cba8863025409880570b2e441c03e879d0f360bb484390f710ae0ebc2188d910cb714942cb85751e5643e42018fd48863012c330843123e60fe40248fa287f344a41d3c4211b11096e025813d000200ac019802f1b2219846c28fa3197208448fd80a91b2a10842b98f231b1102c604d80b104ae196a058c06f20ed026e19d83310486026c02a80b11a9a357443d88171901095e0198d488173084405440b5801a41da058c09b00aa0cec198824300f2025409880b1016a0034015804900fa345411388e8816b012c2a680b11b5213e427784e709ea04e46dc820b018e430a058c59900aa012c09e82230cc23f4474e88310fae1f6c2a1857503de2184176864300fa00ac0548421105e362204dc07900f6012c09e8d1d1a5234e402b86610f4233f42c58211009207640c480a9054e108469e8d2d0ae63c8a03cc037009e02c403c806f00da026c3e780b5017231546948cd1005a165c4a1807c817300dc03c806f013602c43e780b511ba00dc036804f00fa1e6c32791550172088c04b40b9806e01b457840b5806e013c6aa8c671a6236fc016919a813702c43e780790172012c2f7803700da01bc058804f016a095c6308d2919c200b403e879b0c9e45548b1821f013636c212bc037009e02c403c806f00da012c2f780b9016a0e9c09c802d00fa1e6c32790f7159a334412b9154816b36846338d3119d200b42d1886300fa371c3cd80b5013505be66a88471ac902e602585ef006e01e4036806f0162013c32a867f162e2c8c05c816f043e0f5401b804f016201e4037806d0caa02e412d8c6718aa21642cb91550d42193c638884f0ae6170212dc655006e01e403780b1009e01ec27c84e7005a01f43cd879f0c9e443c21383f914de275404c825b1aaa455468e4b4f8eca29ea591c03700f201bc00d801d00f6012c2b6858b03a92c5e025867f0caa16b458b8da118c234a46708d9d1b6200b41f4890922c52c5e42c802d162e0f546988ce910c6371a58bc3d700fa1e6c17690f710ae171c58b8cd119ca3ec467c4b178b220b8242ccc6718a2315463983d710c50ae632790f7243a21aa0b7c55d2442012a05ccda118c234a46708d9d005a0fa403e879b05da193c42b91630b8e36c439286a11b5901e6058816f00f236846468d4d18c2012c58b8f650f36193c8ab8d2905da215c01b804f057217bc2d888591a9a367433b80b8857331846468da9162e3e4c15c8b22962f0f8c6c242b98cc23d9417688570173171c0d587351ad901e60588037009e003405c83d70b2e01e403982b9005a01f4883879b21ee2c5c1708c76962f00dc039804b086610fc5668ce519e217bc2d88858959b165c17042b98b2e0f5c6268c510572250e3cd90f705c10ae662882b910cf048462d40798b2e0f5c01b804f00960cec198824100f200b462c8c4d18aa21a443d820b0fb631bc63288210bde19fc1d7809b093a31ca03cc07b006e01e42cb83d7009e) (ReplayFast.packedGroup 6 0x1f3a05cc031006604f446e8d07084202e204ec09b009602742a6819b013a015c1d480970136014c0ba81af04ae01f43cd90f70f4e0a741e7897d10de36e214ec05700fa1e74843813d220e0fe42cd81ef015210347d78d9084af04e4113c06f224905d619d83310272090c063809f0752441c1e7897d02ea34b20cdc09d0096014c2c185ef0cfa1694113862b0c5a103421081ef04220a7402584210b4a19f42f7864d043e0e9c0cd8256874f015c03e86e50f3634943278dd6853b015c03d829d1a0e01f43ce879b210e193c87c8541220e10cc3268c7b043e08fc6eb8cfc844f012c04e809b044d095e02b807d0f3a42fc1d490f30dca15046c483c5220d089e09e80a302df18a4050409d8096014c12d809c826316942f7867d06760cc487785a50cfa17bc4158036813b015c03e879b0c9e00dc04b805302620274039816f0a82166c6378cf10bd604843c6416f80ae01f43cd90f7220e0ebc0b7849f19e105be21f849f18ed04c602b807d0f3643dc327803700de01b404f83af02623f4424f8cd08263015c03e879b21ee00dc037809f075e01b43278d39228e33c204fc59b0b4634e204ec3a90ca2440c6eb409780a6012c04b8d4d013a027c6a8813104ae0e9c6ae846b006e089c0b7446b84ae026c04b8d4d013a3524218c04b027a028c050840d03de0844680858111390e9e12b809f012e353404e859b15d6441a113c5a7003600746a88583065213bc19884e70bde19f42f480f50a7e1cec29c8391179d05be6b2859f00ae01f4883879b086643dc640806d02dd04c604f809700f60fda04fc04b0136025c6a6809d00a635242a680331a9a015c27784f5006e01f4424879b164e2c7c6b2864f21ee169c7dd8d1d033e01cc25a8708813b0f2c6a44097813a01d404b409d872e026c09d813d0052095c6a483e1012e35240b38d010b0200dc04e8d45032e03e4658409d8176122204dc09b1a920f840068037008e026c6588053013a06e446a409d813602746a6800d006e00ac029804b1a3a027c6ae8f9502c6320204fc5a9237902760068037008e026c658804b00a6015c0938d450372096c68e8d5d013a21ec640409b801a00dc023802b00a6012c04d809f044e04c41d381b912f611ac093800d006e011c0158cc7086231d2235cd7d190a10c62cd859c87f31e743cd90bf21ee0eb42a0859b21e634521d3c00d02c600da113c053013e16ac8de804a813f027c04d804b00a6096c0068d251a520f2c0158d39013a166c2ce8c7c813f026c00680530096062c02a8b2b013e089c04e9103074e1e6c3278fd10326168c6d443a7805601f2113c6892181027e006803701362cac0c580490096014c2c1807b044e0fdc2f7867d0b4a0c0404f425b8cfa430211cc5a320dd089e0c5802b001a02740ba8c8d19223bbc64c417580aa062c03e879b0c9e43dc7e88b131a1e36a2098c00d006e0f0c59286890842118a04dc00d006e014c03d804b0136062c03c80550092011c015804b2346096c0948ca900fa1b943ce879b03de421c3278faf1fa210348ed8cc6813f18ac04f862c813704a404d411d81ca038c4e7409b80a6003401b809b008e04b40dc8cb48137003401b80471f8d01e62d4800d006e01242c1813b09de13d409c868907da43342f481d10e760c4408884b680a7014c1f5805307c2362a029c09b1aaa362c01980531a6204c46d080790b46015403e80b5235e1e6a03cc09b00a634c402a80791b1600cc03d804b023a01f4688879d0b1608440c4908703b20a941538cc1085e370a098c09b00a634c402a80791aaa362c019804b027a04c40068071023a324c03e8d110f3a1e6c10890870c9e02a48d0840d230504c61cb809b00f204ec09e81311a22059c0248028826301e4029809b1a6201546c5803300fa1e7485f90870b0204748e28175008e03946604053813601e409c8131072e08dc0238cc1024e089c6ba80531f2d089e04d80791b1604c41cb8237009234442c0803300fa1b943ce81ef210e43e420680a68263012c09e8da1026234441088049014104c602b8d8b023a011c660858100ae00cc03e879d210e20d208ecd8b01631604019813d00fa1b943ce81ef210e3e84054409b80f201ec025809b072e02c4098809b00f2012c1138239023a0fe41cb8237008e096e0948cb8823b01e404d8227072e096c11b8047009235246c886610239096e03c8131044e08e4692907700aa01f46a4910304b508e602583a7001a44a2113c131013601e402582270472003402780710a9a35442358d2c8473089c098809b009608e41fcc3a11a5a01541fc843120ee11ae648890910d110c602583a186760cc41d043f980960cec1988d51074311ac12f4239844e15d4098807900f608e46a882dd0092075216ec54d009508e683b91030472014403e825b8f360bb4327885722aa136211ccc7d0472015474e422780f2026c1cb82370092011c03b85750262012c1138129196232a465f91f30842331c2f792370cfe31d402886e503de0b7211cc4f909de139c27a92348263026c03c825b074200340238049026208e433b83f9246e04742ba822723e6454c2e38d15198e165438781271bb635f416d9135043e20144098819221e1e4c12e90bb02e9089e006813910a2215c84390bf05da471403e8053044e329448087fc844f089c3f4411d8272)) (q (ReplayFast.packedGroup 6 0x164c04b8c33072e08dc0238c2f18320f7c8b5409787520f4c21f83fb16bd021e03c87d3009501e6029800b0006010460a8c270096308c110805b00f230cc6eb87db1042021c61c83d310f6462c6208c490cfe44ca043c00b0006012c0298041182a308c02d807918661a2461783c710f631042d2914880f3308c0b98421184e0e846178c41010e30e41f68078810f15d41ef8e9c80f30e5c09d813d0b0616a4344807901ba00a431581670601014e001800b02e6012c006854c8083002c001817300960104006854d0016000c0208071186601b460e849f00de308c2d184ef09ea12d40278c2709ce30dc1e68eef1dfa218c62088231042312490d88570b5a21ac42282bd18560ee429f8c450a7221c43938be11872179c60440418016000c0b1817280070104025813b027a014c01b854d000605a40148397037602c2001c053006e04e48928053006e0104025817500060f0c0af813d067604ec1988241010e12fc44f88a10051021e00183c30096010402980370a9a05d4894840d027a02840f7815f010e04ec0cd8257072e0fc46c58d89005219dc461405380fe000e27784f5000600dc0358067096a014c04b8d4d19aa24c49114097800600dc198806906760194120809700a601ac27784f500ce12d409c893114ea33441108c76812f01ac27784f500ce12d451084c71451014e001803700d613bc27a8067096a012c12d8097038e014a04bc33100d20cec032824100d6353468e809f012d014e01b806b00ca0cc4034833b0482440c04e8a21145228941d587a48007010402584ef09ea15340ba815d166e01ac034806500ce12d4001819b126216942d38053015e103a0cdc13d014207bc894840d009605d40af825704550576020815d0336020a058d129009604f4050861503de10340ba80871262057c0588d111b16095e2c08b5a83370104894804b027a028430a8175010e1534035806900ca24c40cd805302bd057602580410a9a073c0ae42398b5a194a020c00d008200da115cd851b1234941058c88816304f4051840d014207bc09d8b37016200a411c857516b608ac00342399b1208ae33b88c4816341dc058420380c608e20afcd011a9200fc21840b182d2066c45b897d079e02c46ce8db90263018c43d40b9985e15d402584210a9a029c02481ef1842026c85f8851240d027619d83291402071c109405380a613e427784e709ea34e46c88db91b523ca48614053a2060cec198824300a5026e01f858121e5025e6a680631aba04e403280671902057c66a843f045e1f6c8fb8af2810f04f4050802d8c42028a005c00b005a2caa029c139018e28944be83cf087e3672016c00b0786025c04d805300960cec277833109ea0e5c2d48237005a00dc03a80710482021c881809d0576289405884b701720f9c6dc40b986620cec120833701720b9450e8131086a33941618d70826331dc1618c8481731cec26b8a2e816334b463e84351a710276029800b005a00dc03a804b0b0616a41e186890bd213bc27a809d0e7612dc15d409d87c24362016c00b2346012c04d854c8017025c04d804b00a60cec09d8331027a002c34480b9005a0e5c11b83ed1f1e090412f9103124e2d94014804f00ea1534198833b0482440c492892900fa1e743cd864f0f52199427c84ef09ce13d46378d3921861f7c678402d8096014c04d800b01721a2404e809705ba00dc027807d0f36193c016806f1a523f448608da8805b13bc04e84e709f213d402580530136002c6c282dd18c2025c05c8037009e01f43ce90bf0406342c3cd864f026236a40af91ea8017027404d80530272002c016822b035e34246c280b1009e01448928c8c8457025c04e802d1b3a002c04d804b00a6160c1948331027a34a402a822b02ce08446c281c5015200cc6b6840d00fa1e743cd90870c9e43e47e88fc90afe36a46d88dad0bde19f42d286a10cf20e0c2b6839112e108ae016809d1a520154005809b1a1202c46c2419b86760cc4877402d8016066c0b18397013608dc016805500a231f2016c331072e026c11b833b0482025c09e813b033600a40b380dd0016014c02585a9236600b20cdc00b00a6012c1cb809b046e025c19d8331027a013c03a80710482021c881802d04220714054840d033600cc03e879d0f36421c327885f21f22c4c2a0819318fa34e42a18679086a190a0cdccdd024235a2043c5a9238d00b6043802d1b122c4c0198908810f04f468a8d9100621b9403e81ef0f3a02a48438fb2805b04f4333802d03de02a420680871fa21f5c3ed883305da114c03e843500663222043ccfd1a4a00c48898fae805b20c467e86e51a49002e04e80970136012c029833b066200dc00e800b21ea00b411b8071010e090488e91db22062c54512890d189900b604d8097013a00dc005804f0096014c630802d00fa1e6c327819b00de34a47e8825b1b51066e19d8331191a04c46d4897d048e2152043c09b012e027401b800b21ea013c00e805306760cc411b807500e2090446e807d0f3a0714043886718a1021e19b833105ca04e40cd8d2519a231f41c98413010e22c44f8822b1499066e12b812119ba066c63b42579ad232140cdc41316b9002e027801d1b3a08dc03a807119ca002c0908d70813b014c04e802d033613040e282588337027401880331a0e012c04d8175827a) (q (ReplayFast.packedGroup 6 0x99c1bb8199061a2cdc3e3889307220c9419382e70c86090a59bc30d04ce0dcc297814f029a02b407b8b35966a058a0a5c36b0fe61efc166814b031602b41204b35866a082a593c7b30f6e022c3f8912283e307c40454b23874a123a58fc045238108c6173818b04610c868678e7a859f07c41904175859e1d8c0c5863702e92c5e357874085bf0b7c1204b1581ce464a589c5850dc52be628883a095e71b3c3a34af18696142c073814295d7010c075443386d610ca566c5510db929d63db87f1052d26ce082852905a23ed40a649b184d642924bed07f053525ee367856c8f4b14441a987a501f125c61f784b492db008400980a2928717bc498c5b10c9124be00680ec92530ddc84249278046005405049258a5e0dcc0a6414f86e6053a486c6d31ed124268a88082920f4544878490186c60e12474c243048a079c82148138b92204a46ec5d50e8d23563b5896c91633f9c7cf81ff1d5d089e1238227048522862c5862c913b0674122487b8de21d8a11ec23d228521c623788698a32123a433c55b0c59042e085810700511c4e3898ecb0e5a3b7a389c7170e263b12430c35d1ff5217e23b84fa85930b243c4485b8bce020a35dc37d0d7521662f187409047077c41148558a1a17f43a948498bc61d1a3d8c52b209104be3e187b1025d211e4498762908b074c0ed80692139210e2c59074906b0be41c2483380da0442418c53502a920be2f08746905714d40878154904718f411948198bc61a623d2c7bd0f49205e09987ba902b0ecc25c48138b6a1d023fdc50b0ff51ff628583470ff7038c0a147e986b609b43efc3130e151f5e77083908fa70ddc13183908f9f157c2b286488f9b005401380ec8f53187c34946c186a64132260c4750dea1b0426047a7879238fa3d2c8870ea500b601682128f47019c088479f801e03023c9c7f30f65045e03381168f1b09b4385c39106f2056a384c1db03a601a489a46e586fe413a0c3c61b030d1aee37e810f05d119e607d82d08cbf14bc871413f81b6025409f465ba0b204fa328c5ad0e19190e37386370ec5186682a80f48bd711bc90f45ab8c3a1d722cfc5e70e8d167627084f10859166e2f186928aff105c7ff454d865a0ac226cc0bf09b1150e3f087b8884b14642124541808e03b229cc335064e0cec0f444d9817a00a2260c27f0d590dbe4d889b30ad908ce3ad836f046507a683181e9068112fe7da809e892f179434c44898bc21a5a241c39707e911ae082814a88a7216c3e6443f803e045a21ac3ff07ea01ac84a4433820a14a40a644318ada10bc0d282e6885f1bdc37d856c881f17843a243f982f2076a0c3c35b04ca061c1e7c1e104290f1632286470ad905d61bb8174815f0f24057409787d6025a1dfc59916710ee61a791f4876b0f5442443ad869240aa029c57300a50e9e28e91e287430d2c77b433786b63e62180c06d0ff50b7602a90c885ab00fc793403d807a20d209bc05b2341033e09b80ce85a70d3c115415d86ba057207cc35301f10b0601f8fae853b018c6eb425f87c246a212cc03d085d018603088468163162c058425786b2465a11bc077077d08ae2878618843b143c82c86188423142407183530285082e0cc9142834f145422e853e8337066c2b6874b04fe413a0cdc19d0c8e41ca0cbc52901fa05320bac26b20ba0e420b1c37b0581057e201850709b90576366875681f314440a240bb8c521d7205cc6370d2902c60248211031102be2cb80330aea02bc8a584d1099246048e240af80662144427908721ee47142618cf4813f0b5418e82d2813b01548aa40978aea46a43958814810f019c862407981fa03fc57c40538b2a1c4c2e14041a412064a015c72b0b85002e16181948007012c19d83310016000c6138041182a00ac61b805300f230cc2d48c2f07b2021c61182410442027404b8b5e813b10d48e38c40812f002c0018c27008230540438c2304420cc419d824100f230cc1cb805302760cdc09e8139013a025c0b381c5005201d41da8c1d05ca120a04bc00b00060cc4020833b010e09046138c151846088404e80970176074204bcc2f09ce13d404b409d984e3054611822106620cec1208173185e139c27a8047012f3064248848716e1021e0058003005630dc029817300f230cc61783d9072e08dc0d78047184230640cb849680f3014c001800b005630dc0208c15184e05cc21983cd0416308c0d78c21185e30dc1e683a909de13d42c0803f07ee06e46158197183203e460e84b517ad014e001800b005630dc0208c15184e30e433b83e500a630cc219805d0b2e0eb435d8c2e80a7002c001802b186e30e41f28c27008230541cb8053046e308c10e8c2e80a730dc61c83e5184e003461783ff043a427c611402b8082002c001817300960cec198842100a601e41208247010e30e404b8c33072e08dc0158047009230bc8968c191842029c24381ef1e4d025e0058003010e30e4613817307a6165c05c40878096010419d833100f2091c33f85ef241e0904029800b000605cc2108c2702760ca409e8583035e42e48ed862b184230bc61981ef007e0f1c793847d090a121c6228c190372011c0d38c2b072200a4366919c80f301040058003009601e404386890b56471c0dc8c15184e31041128906810f01e400580030082305461381731872021c62082250cc2) (ReplayFast.packedGroup 6 0x126c75e81b705c63114383406980d208fc79741478b2e051a04bc097242e3acc2cc81f90e5e16f442790f705c23a2c87880111a5907e603381479d161cbc8b982e0812f485c1e98eb2805f117405386830cfe1a1c32a8097005e3adc7538eb907d601541df885705da01f40198eb0805f117433f845f088a0b6c1ea81f9014e28245388a6f13aa100c1a780af0a1e1064768882724661ef4017814683f3117c22e867f0d060b6c1ea80970d0e14f40538eab0b463b741ca807b141229bc4ea81f703f217ec302860305a6076453e87b30f6e0bc48448257095a1fcc3f88ecf06ba29743578033146e093c09183b5107e0a6413d854e85b71174053868305b60fac1f08ece85b7025c03d845d014e1a0c33f868708be111445688af141229c453789d508060b6c3028a7d0a2e422412b84ad06460c9c1ae8a5d146e093c51081d50c8a191c120923b0daa151c73d80e714e50b6e287841b104e1ef4169409788ba029c341867f0d0e117c8b48d85012e3acc76b83eb05b604b476042db941206ac0fb8e9a812f117c22e86870cfe1a0c05386551b0a165c1eb80971d7215c42e0884f21ee1e8467a849b00ae462c17081291d7a3a2c73a82db00e643123d0c12d1d5d025e22f845d0d0e19fc34180a71b0a11141eb86550f4228245388a6f0806025c0d58ea1246600cc74c409787ae29bc04b8a5d0f5e48cc01983831d7d1ebe1c18ec6812f0f5c2cb865504ae29f430287af012e3b426c2d1691dba3b541ea8d85035604b47624d859d6e3a7c6bcc1f7141110fe22e80a70d0619fc343845f0a6637cc29e843e964716642df884f0c9e04dc14e8de10a8e37b221fcdf10e5e10fc0ec8de703aa16646f5918f1bc60a94077923b164510fe3978c13027245a42d88ded0b2e0f4c8bc884f21ee0b846f281511bc201741d7918b093637dc43a82e30c8a1c3421f840b21f935d618a89b09ae335c45598605150d35c630085ff151535b62ba83c9229535a62cc85c29acb1cdc8a240418b3201026aec52f06e21d6c32087c7108d0b7e19a82de904702cc4114d5986ba145c7fd485d8b46447a304c417007221743044d559ffa0f84716423786460c941de823705c92cf659e860517e535462988f8c9a9b144c8ec848e8d8f0d543638390925f006449747d786ae1f5a6a4c32f072135161ac87569a83144c822414d8d8246b40a64d3d874246b40cb4d398c3a2d6a2d5c3590b5531860cc8c609a6b16a415d4ccd8696050a3d4c2710f5102be02b80ae836701740d9447986be3332235c36b08d50a1614284789a630cec00185f906520862696c063218d34a61b68e58843b0d3c10e4d2580ea45ea690c36d1695347600f80ec9a370d3c0a24d1780e6450268ac017001a0282689c5b70ad907ae0f585f68d8f0cb419182b281ab0354076460782ce344a13fc27f0d8d113e45a844f115d114e22986069a2705ac10a4ad78bf2000a27fc5050a0213fc56b4d119bde393420b8e329a0715546814d0b82ce342a56dc5590ace18ca55dc5511575140e28185050a022b6a363c6c71021343e91686328183003c00680c08aff15fc8054d0b82d20742473c8e7009534263df90e296d3134c5b44d079c4a04a479a443f802e10fa3d7c60506a21eba680caf1235a10ca4bdc6bf12f533e62b485570dc12d6e28d8b5a84570264300822a964f04cc0738b2715e129d60738a7515e119e633c827919021fd2678c6b512f90b5e1a082d7048132161b58c8499db163436e4ce9861a0c4c1434ce58ada00540c4479f80ca1e7c0414ce18b1a1b8a66ec58b031120ce66888329057003c4154cd5801e00340614cd1803e00640604ccd8c4a1b243ab4cc98d520a1a4d9c36b1365331e28d9088998b146c2474cc18b121b8a0a5c0fb029521ee1b6887a997f1abc4be4cbb8a6a459a097c36d0a5e03ec097814c99731bf40894cb186b2263e1ba898e995309e44be4ca186b20c7a63bc28118ed153e0b2854f032122064408c7c993b1b9c39f4c998dea11d42594c978dea1be47eb40d988ee036419c84fa992716cc87f4c918df61d12646c04521e1322632f86eb190b1f0c3fb86789903077c1a487888cf309e417a867898fb0d343a94c7ba476075a63bc311041531d617a829a911f0bd44474c738ba21d12638c6a30dc531be0d5821298db0d7c8414c6586be0d02630c31105cd31760be821692fb0d2c4be8af0818b007c00c80c498b746b41d042d185ea0b4262cc7b50741315683f83a08f7709e43dd4c518696038453a83a0962b0d2c578907f16291aae3558477050d313614182e688f311e4356488f86da21ec37880ff111d31263a28c45a40a1d1a42dc85b03a1310600f8011014530f600f80a2986f0d5c5f0487b8a4e21ea615c6af0ea502ee1af80ba984f059c0b481d298471bf43a248d591aa26e24c7c30f07210c7e28d898e84630c7c13b823092fb039c4be4c21891603ba60ec26d06ae2d9a60cc61d09590e9e1cc8927074d3056010801301412dc628e8b70963f074c58f81d8982317e48c84c098a361d625f1c35917c30ddc1338bd786320e425e7c3590eb12dc631186c9095900d628e875d0eb21844311803496cf0dd4186839096c71ad414d4b5f8b5215b25aec32505d12d6e36584ac90570034062454386fa20aa115d03b0a8608aa59cc2790f7608aa59bc3730a5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xce419982da831b0634190c339066606b40e182db85ce1f420c6c2db035a06fc0e181470406026c429910f0c9e011419e833304820634190915719460b1464343219a460c8469783ef21e10c8633b82f904b906360c6832085b70ce419981ad03860b9c00081bf028e080c327874d067a0b6c1208a1d0642455c11182e119350c863a68c7f044a0b8469d42db872e0ce419981ad03860b9c0df81470406026c42890870c9e1d3419e874b02ce0b6c0c88879048616bc2a3856d07de349c2c58d2f0a9634da170c5af0ca50b6e10f8339066606b40e182e710f1080e3278d1f1a8e16640668cd70406214484382db1ace3f246a38d670e42352c0008045231e00248b68cb308fa358c157913c85b7193c6a3820310a2421c0668cd721ee1d3427b833f09da13940b382db1a9e0e5c1de8c9307de162c2c68d4b1aa6356c0b88d6285b7351c0668cd7053a21ac42e821f057a126c8bb8d5f026243446414147838606fc0d681c7109e051c6ab8d1f1a8e080e40f8d4a828f213c40781c3035a071c04d8d771a66051c6d1879104050a663a6874b02ce15b46c6858d04b23712101c1c7035a06fc0e1884f013634cc40781471b46168c03181671b92080c0c987db1042217424d82e10b5a0a6416d42e19a66168c03181930fb6208442e833d0666090c6e08131192a031c0a8849f19d50b6e3a6874b06660ce4386856d05ca35dc19e832b06660e441c1892305ab43441204299838e06b40e1884f01363634699880f028e368c2d180630406064c3ed882110ba126c6e480450e960ccc272833909e615442c681810e1a37141728259198609ee06887ac8407071c6e481ad1a661d3410f8223047237020b8c579090a10441cf4147838e06b469981bf0e9a0cf427b833f09da0ccc27284f302ce0e5c6c681471b92324c2b7858b0b1a05f42478dbd1b8a12148b6839f007210342088c691b6a456c1f78241192a08845b04147838e06b40df81c31b1a0e4c1cb8d331aee1d343a583330672059c37385a1058a0b9c0a3856d0ade162c2c68dbd1b8a1c5c34e81711b8222ac69982c50b4201ac0c887d9107a3f3c3794171844617b42a741479a660b1419e83330b5e090c6e08223169a0ecc5a884a1025633ac0438cc28137026c3a681471a4635ac2cc91f322a635fc32a9050828f0e5c3a684f70e960cfc27684e502ce051c649856d0b2216bc0b88d931b361c8486d41718aea47cc2e187211bb9051e2c5858d028e166469b8d3f0cd6439a0a3c84d2426374204dc74d013608fc0b8821f040609ec693814722a616b434d427b84f610ec6c3427b8e96018c14e87db1042217424d843b0cea171c796870f1e4a366a101c23f087635aa0b8c23f040635ac0b89152847f165c2cc8d2a84071d3410185ad2072192a101c2030876366a101c7210b8e05c632a80c8828f34ac6938d430e4235b204dc09b1ade36ac39a90da8137026c6bf8d9302071cc46b6409ba1b647cc3988d6a812f088c1014069a1ee193c8ab8d3b10de34aa01ecda31b1a0f2c61d403b8aea15cc6cb402f88be1174343867f0d06029c017803d1dba3adc6f892171daa00ec0348e9f03ee282405383c71d9d01a675b845f1d9e0f1c0d68eab008a39a42d181370fb62084878885d093e3a3a01dc683007a1174053845f005e37c490b8ed50d0e3adc33f8edd088a01940348ecf0af600ec0fb8f5d1d3d00ee1e380a71d56019404b8e9f007e00ec16a87c908fa121c0818ee51cfe3a3c00780aa812f01947ae403d805e1174053867f08be195404b803d0136051c6f0854702e1051e6f98571028e05c61e98dec828f45a46f382210e5e2c8a04dc02f08ba029c33f803d1be615c404b845f0caa026c6f6854722d237840b88de6813700bc22e80a70cfe00f46f98571012e19542cb809b1bc205c402e8de7028e1cbc2de884f21ee0ebc170918b093637946fb82e30229051e01e802f087d026e017845d014e19fc01e8df30ae219540a381f91bce08fc04d41f980c601020a3c02f007a087c04dc43f018d00f622e80a7005e025c33f845f0caa485c04d827b028e00f476b8ead1da2165c2ba85c10532213a01ec571014e051c03281f90b321704428884f210e0a64766803d06410a660328ee5001e020a0fcc4451d520a642cb81f8858307dc879427b8136117c90b845d014e00bc04b867f028e1174053845f088a195413d8577053216640b885c11cd621440fb90bf00750a662bb8ead1d5207dc2cb881d007509ee32a827b1d5a39ac0b885751da109ee32a857104f63aa4732817180b605c213dc57108be19542cb827b1cbe01142e0884f21ee43c41708e5c84f7165c2b8845f0caa01740b881f99d2a01148c390f105c23a220b8c2210081026e22f921708ba029c01780970cfe195403481ad028e07e42cb809b1cbe3a8402e85710e5e16f474c8851109e421c87b83af09360b848c5803d1d0e3a944398e708137165c05384450aee1704428884f210e42fc87b803b03ee31ac735805d22ba0ebc21c843d1da200fc8e28801058100ee5968ab9165e05c4879809b0806143c1a5803b1c2610620fcc1ad1dae35e474d414787a60f7c76640978d0e117c6f492171d66025c1e48eb0812f1a1c22f92171d661954341867f1d7215c404b8ea700d2398402e81470b62165c32a872f0b7a213c87b83af2316) (ReplayFast.packedGroup 6 0x339a11fc061028e08fc2b8812119dd08fe39085950b7e213c327823f23860b1c69d423f831a015443f40618e42165432a814704c234dc6698d3b0ae20b1c2e1884f21ee018411f42c787ae08fe11f8d2a84c319540a387210b2a01547e4864f109e04846798cef22f20f5c11f8ce2828f1d343a48146847f1d3482840cd8382017461d8c25183e1c84066823f0412310c2d78c3507a6218a11fd1630c9e213c3ec883d058a1c842cc85bf0a8a2322104c74d0e92195432b8c3f028f082445040cda2c6193c427859900ba1d343a58167186215d46b685bf186a19541cb856d0b1630fc32b86491885002e03481c106720ccc172805d0e96051c0058c3b184a307c6258599019a16cc3278705109e30c40b8c70f21d1002e0c6800b0b6605c2005c055072e1d343a581670ada15bc2c6823f0516002c130870c801733ec6ef872d001509862cc80550e9613b427984b70e0a1c3c00585c319be33dc1308850851704846754261a10e097a11fc3eb045b0f846c6414780d2070419c833305ca01740a3809b05161d2c116823f187630946258c3105861c142ba870f032908fe090822d8e9633ac67d8ce319be08fc386870509361c3c1d791711ad9051e02e8147184a06360908cd2828f01740a385ad189605c60908cfa828f0174145806903820ce419982e50b72051c161812d183d051e27684f3096a16448ca864f109e15440e0805d0e9a1d24383870f031a05c40a3826104d218b40908c3b188630fc2b886570b7d063602e8ce3024230d20a3c7070e1e16448ca864f109e0704126805d02e2051c32a818d024208a61e98c3a831b01742e3818c82e31c3c60f8ceb19e60f5c86a4147828e05c40908c4282e308bc114822d02e106360908c3a82e318ec3d88bae828f1d245a9876716ad01a619c833305ca017419e84ed0e9213cc0b381d90b0e01a40a385d10b9a16942d48243097a05c46c18d431ace33ec6ee82c304462d543b28b5682e30ccc19c82e502e2063419e83330486353c6958dab058a088c13d418d867a0ccc121818d19a634ec16384a304f618ec5db418d858a0634679827b0446335a13dcb550dd22d420c6c2c509461c8c5dc4171867a0ccc121833905ca351c6918cdb1ade35fc16584a302e1051e0b3833906660b9402e81d90b0e01a43a6874b0ada0e5c19c833305ca026c0a385e7031a080e616812319b5063627684f3072e12f40c68cd31a56350c24e82c712ad06361cb809b09da13cc25e818d19f61e44671418d8586255c4b086e90246312a0a3c4ed09e60e5c25e833906660b944a889830de2360c6a182c319f5026e04d8c3107aa361a04dc3c707c230d2034c74d0e9613b42d3870d245e15b202ec06900ba026c0a3417184462d420a3c3d307be361a034c05d00d2071c0df8d57038635dc1c181c7035a34cc0e18d7719d60b0c199833d037e011402e83c306720b9490682411aae3254110832b07222d2a04dc05d00d60f0c7ae40878e9a0b82034c3c3191901760e3805d00d2026c6d1406980ba071c0a3864f038635dc0d68d33037e355c0348ceb21ee018c2d1829d10d621747e88137043e0af4043849b22ee370204dc05d038e051c32781c31aee06b469981bf1aae01a4675874b01363254110805b026e063c7e48591057a0b546e4409b838e06b40df81c300ba355c0a3864f1aee34cc0348ceb21ba0c82034c74d00be3bec1618fd10b22063c4558dc080bb051c32781c3037e06b43a683330672080c04d8851210e017417280690b32455c0c6874b09da13cc66d8c7900ca09ec67d817119c612d4031870d1fa216b467941718e9a13dc19f84ed09ca059c1cb85b31926162c2c68cdf19de33dc0b88ce707de0ada13dc4ed09e61b9c1628791096e0644671822301a633ca0c6c05f1df6458c0c98fd11afe360c10f823880d301740d68cd303860494691405d835a06fc0e181470406026c428908700ba16442cc818d047d01760d681bf0386051c101864f0e96017403491570326465410f82bd010e09ec16dc5b305ab12c4386427ba1ee193c7e89195057a064c10f915709ee1d2c27684e509e609ec38685ad10f2430a13dc49b075e21e46474087857a070c04380c390f2321a043c1470c9e3f2443c8ca280d301740d681bf0386051c10190f7010e34ac1d7849b00d2030c3a6833d066616b416a865280d301a48688c7e818706b4695814721ee462c6a14087835a070c69181bf028e080c04d8851210e0114199833901860b9c0c68087025632ba043c067010e0ecc041418d835a0e5c022874d0e96139427981670ada349c2c681811a7e096413d8cae81870e5c3a684f7067e13b42728167077a324c1f7858b0b1a349c6978d3702e234fa02ec1ad037e070c0a3820301362144843864f0e9a13dc3a5833f09da13940b38001031a01741cb85b30962324c386858d057a030c693916d1a7d030e8ab8191043e21dc645916d193d017600081ad037e070c0a3820301362144843805d00c6361c2ba91c508fa20148b68cbd216a36ba02ec1ad0386063400081bf028e080c04d8851210e0cf419982db0486349c15685ad1a4e34ac02e8c7f00ce1d343a5816702a24494061864918ae008c1e284170b1634da16dcd2b00ba42f463f418d835a06fc0e181470406193c0c682db072a34ac02e8c7e872b455c0318c8e85b7)) (q (ReplayFast.packedGroup 6 0x18dc2f6884b0d3a312c01d8875024a307a01dc33d066644e4123400980ba0024618800100ba002401d81af187606ac61687350752139427983fb007a1634623848f090a1d1c5ee403d80ba002400081af03560ea41fd803b0352059c6168c3b0e6a30a43a6874b06560ccc1c8838312d22f2486b856c807700040d7805d045200260048001035e06ac015c12d1aed00261eb859700ae00040d581a9025a351c6b580c30875000602e8001037a00f40048d1f184a349c01580af1a5500ae1cb83e30e9a13dc19f84ed09ca059c0158d431926162c2c68d371a7e19ac12f872b1c4100ae1f1857500661d2c3a485950e3e35848c78851195e421c152808922da11f46708d3e801300f402e802b001230d41e9802b00ba00f401d884f0c9e00040de8c29001230d40318fd118860a7410f805f0b5a312c8b18c1f0b32455c60b8069057a43dc2ef885c80bf1d34329400980c200ac02e803d0076213c32785990e9a1d2c0b38397010a017c2d780870ada087c618858d032600242428c4680bf017401e8599005600040de8c290076213c3278069057a1d2c6218fd100be307c04b82db1895025e015805d0ec2310a042c02b00ba00f41ef8c3080d30644435821f044630d40438c4280c30174000802b007a1c3c0308725188d01863a58749010900ee015805d1862017400081bd005630a401e85990aea00ec62387251ada170c2df8c35078619840348c42807700f42cc80010e961d24153817119d900ae015864f109e1f54843803d000206f4030803b012e027401983e309a2471204ec72b1b2d025e1f58d6880c31d2c3a482a70b1a1b8c676847d0e1e02240308d4a811315d41f191b480c30fac445402b807a0fac01e8001037a1d2c3a4802b00c20a9c676870f012e022444540978066025a030c055000206f401e802b1fa2455c2cc9195057a027410f80cd0112033c6ec8c9f010e36bc43c806119ed022602a8001037a00f4015885705da44244278fd122ae027410f8d931916317c044810322c6337c03680871dca361a081cd930e9a08e46cd40cf807a033442890872351033601d8599231100ae2cc80551a9600cc2ba80971ac600ac061c03321f5025e2ba874b0e920a9c2c686e319da11f438791c520f235a2042c2a719d900f604b80850002071402e8c3b1a6601540de8d570e9a0cf41998d8d006600f41208c950ca61644151403d8002071402e8c3b012e021401e8d3300aa030c06687db05da44247ce8c68819b01540668dc90b42465415e87d0819b1d343a585ad20ce194c15e80cc818700040e2805d018630ea066c21f031d025e0428001038a017461d8d3300aa06f404b8d568187048c67540979b823f443ed82ed00fa00cc6c640858002071402e822d187501a63a6833d066616bc2a382410ca500f600081c5007a33ac0e2805d024630ea01ec00106220c5c0e28d3300ba30ec0de8d571b1a00cc01e83e108560e5c02e8c3b00aa1d343a581670f3a1e6c843864f1fa237042d7856d053215bc0c18cc300d246d201ecc3b1b1a00cc6998d571b4600f42d187d1192a04dc3ed82ed085501a623e913c80a742c4180400180d20002005c76713150006000805300ba059c61d81c10b0e002c61a8085184a168c0318c29067a0ccc19c85d10b9a169c2d282e71896090c6218fc9058a088c3ed8b5304f6208424d8639076102160058c35184a1d343a5856d010a312c04d85a300c61d2c04b870307b61c1204bcc2906560ccc2f38391121d0216612833306721b9c16282e7010a1c744b040858e9225942f1876712b9002e3a6874b072e2d7a000c0530016017419983390b7607640348c25186216642ba8085186a030c000805b182e43741738c4b0e420b1404b8d690b7e0f0c10485471885025e02e8c4b0aea16643a5874910a2213c843864f0d72064410f90a709361bcc34e83df231e311c8e28c1b0b1a025a061c05d010a30d42cc874b103e213c3278fc9232a312c15e82da810b017408185750792018c43f8c4b072616640b28c0f01ee21444278857210e193c87b8193232a0ebc8ae821f057a0afc24d852522ee310c09884370c7e305c425806d0d163b942368c13010a00e43c791c521f2141c0af883b019e096434f409788fa0abc3714069825a014e6b58d2300ba014c6b7806903b235dc2ba805d185a0f2c2d1803300aa437c32a81470cd235ea034c05d185a014c6b783cb1a460cf419981670382161c6a380690b9a174c2d282431afe088c04b863916c901a66a38d230e9a0cf43a583330ada01a41218d7f0446025c49586390bca24da034c7490f9e17942f1898b0eca2622029c74d0e96059c1cb80531aee161c5af40539a46059c005805d185a01540348d830b420ce419982e7072e16ec1f181d900a616bc6bf80c322a6195432b81471af5030e02a884f0c9e064c16e821f0185014e2ba85a100ba30b4019839300aa05943a6874b02ce15b42c5858d030235ec6c080530d3a2144427884b210e193c2f6854b032635fc6b9821f226d01a61cb874d09ee1d2c19f84ed09ca0ef425885b319260f0c38687030ade177415e870f032a35da005c05d0016080a030c59900aa0ae442740538e961d242ba83e30b86014c3878ced1b01002e03481c100160334145800b0ec2002c03480cd031a08fc03080551e5a0fa40908cf30d0e) (ReplayFast.packedGroup 6 0x26643b781270aae009c00a802317c20d5c1aa80a9123a2394075894f031202641dc80e10bf639d4738803f1cf100763e785650abe0074341845b0d0e194c0ca809d0ede049c2ab801506322f841ab835500c206240ed401d8f9e00743b78127053a178c15182a500c201da152c76913150a8e3b78005024d0a763e78445003a0a663b488cc813b1ddc04e425f8aca155c12f862e851709b41fc427b81c639f2130c001042905161a781fb028908ae1a7822a8137098c04d425f8a3a18b212cc773130d08fe18891a484530d541144077872e01dc8ee83c907ae38ca03bc397202201dc812423986be06bc30f8cc719f108ce2f28082845b2d744c74229862a0e42104c8b5089222e2103c36b1911080e6748340837f15341c841af86be187c3ab419581760e9a00ec51d0039064e0ef80b304650646225900e831f146c0c6c61f2321060630f83ce82e30c1c3d5416586aa05920b7c51d10c1059613e83070569021613e830700fb0dd4172405d8bc21a62005c18100ba002a00ec399234d002e01e808502ca231400585170aca155c03e8329003a4224317826d0eea22a203ec08500161d2403e40858016145c00a8399004605c4042816f084d007600e8015225200da0b8c03d115e005401180a3072e0fdc00585170a7e14cc0b885650aae0634317835f02b207340e781c71a92084a0c6c00b0a2e14fc299825702b105fe1319080801700f40bf800b02fe05c43b3876d0bce271a0bfc03d02e2261c4e187650bce26fa0b8c39703020fd429e83fb02fe11642b28557003a008c08081710e9201f409c8329006e4224317826d02b105c61cb818107ea11641fd8023020205fc2b2855f0aae18ac466818d00fa0cac19e80010c92086c0b88dbd1b9a1974462418d872e06041fa845902fe0fec0118101119a15942ab862b003a0ca419d8037009605c40df821a815f39ec73c8e7f015e378a0c1c5310965060601e88ae82ff0e5c22f83f482f71b8c3a3417182e2264c302891482e317f42ff890a82cb116445741478a6212d204ec76912f1026e1bb91008113145c02ac5310a7d00f601e83c300c100f61e1809b013a0f841ea8397018600f4344868f0d0640547f49017011235541cb81b9038a3f6c7dc8055006215f40fb82071fa102260448733028e134c4db4147872e02742f180c387aa0fac1f09012813b030c01e8089028e059404e868909ae26dc26589a90a3646443bb8974807f15ec01f81f708a60b020b2c0c30bc602761cb809d02bf0f1c1e98e3482071b2c08141478112134c0a389b71376030c01e815f078e0f4c71a86890d0638dc71c87510ec238ec39b8e3c82bf0e5c71883df1c821a243418e431c8a1d443b08e470e6e39220a3c08909a61d944dd41378ede049e3b489c682431dcc3b489c282070e6c66240cf8a3a1d62066c9a50ee6268a061c3c3013700f42338089872e026c01e8089078e0f54617807c813b38c404bc3df1c81022601e839701360224619807c811300f41cb809b165601f61cc839b00f9021e1398bd6810b14548fc407d8a7a01a629d84fa807b00f41cb806880ef0f8c3d3406980d238c41e68e3280d30f641e38e3e807b0f8401e4061803a0054041405f86aa35d202ec39708be17941fa405189aa26fa027c9970892266a01ec39707ce0f54808403b8aa2156c31740398afa0b02019c03f238900ae28b8bce80131be425940058bc2120a000c001000a0f0c8b48005001200040d7805d186a0fac6d14005801200040d581af000a017c0158d6f1b460184019858d030606046d7803900d2171c42890870112096423e913d197900ce02f8001035e00240158da30aea06a46a781ab1ade0014019803d00ee02140bf8087012e36ac8f9885110ae421c17682ad00fa0484206804f00a2338c01d913b191d025e3a6874b2236353c6b7832b06660e441c188a8810f369c3a684f70e961394631842d0c1207ec20b8dab1216446a042c03d00ee00ac0048da700be00040d78da30aea06a46a7874d0e96059c0c48ce5009216c463186091b5501de03080010352002401581af1b4606ac6b7805f000a017419e832b07f2086401c85c710a2421c044812108fa049c671918d197900f600081af001200ac6d181ab1ade001402f8033035201743a68749007a21448438089055a048423e840d024e338c3198cbd07f205ec89e403d80c200f4004802b1b3e00040d48d4f035e368c0d58d6f00be1d242e391f3007236ac0bc867f10850186004802b000206a46a781af1b461d3432a8661126236aa01cc74b0e921c3c3968ced1b5d00ae0b38001007216342c585b700be00140d581a9035e00ac6ab8d5b00c21d3432a86570c92357a015c001035e06ac00281670072162c2c6805f0b6e00aa034c72d0b8e2144843808904b2048423e80ef194d00ae3a6802b00c2195433586610c923732030c033025a36043958e2122d9017e0028001035604b46b5403d800206bc02e803d088a16dc03b90d2807b00140048001035604b46b740398e9a1d2c1cb8d12800b002400081ab035206bc02e874d0e96059c61d8c35072e16dc2b6856f0b1616340be8183187e30b4623872d185219ac2e38851210e30c41c9807709ca13cc247848522da0e7c0028039081a304c02f8c430b2600f202fcc29185a0cac19992150722167c1c18bcc807b))) (q (q (ReplayFast.packedGroup 6 0x5240ac405b81461564009816b004a15ac0b683b102ae03ac03e86e307d20e3c1c68389051e0d0402d8945129a235c47683730a5e05dc0a680f701f60f1449f43e987620f8e18c83db82d2004c00d816710b6309a03ec02500260ec40758157014605a400d816d076a044c45183db119e23d41f188ef061e01f21f1c0e105ea03fc18c8f1c87b70ed446588bd112e14441ebc3731a790f3e2888d3c8797117c24443c582d205b403e43bf9e3a04a470b43b58a26480a1d8c0a311960ebe3b588a6874f0c4424c43978a2614fa0bbc0e301ca235a051c8a30026009407583a7072e225c45d834b072a052428b87490ff6133c26187b30f7e05641ac8257117a14c429f80a302ee25fa051c1590ace15640b5816708b2117c317821301460e24147906282ef14b43ad90e3113e22941878176874f009400980eb0a2e226429981570a7e229c1cb88bb099e22b422f839f8eea230a1cdc4590a7d0e6622f853e872f1b2c24a43958026008405080bb12d90e4e2f18c2685c3145c0d3845d0c3a3f0a161c0f71249028e009816b02ce00840ac80a3071e084a147c0130036009409c833901d60b840888393051e23b407d8cd902563292147c025003604e41708111051e336408f8cb4851f05a40b38395051e333c1618cfc872b32b41618ca48727009400d813905c20444009833901d6236449f80e1067f32d40928ca485c30cc409c8169003600940b682e08673004c012816d02ce0acc15886d301d905de0b4801b004a05b41bd914305ce418c37e8176830309940c04321922e0c0648186b312350bb648180e111a10b861728cb905cd0b4613c82d085bb0bcc65442db88963db216acaad0dd62952165cd71141628542fe8a1884c3091c1308240858f057c71842c5802e003405142c1820a0bdc376836b10150afe23b8109096d045e08b801121e10ae628b86cb0241083e1ae8758840b08141078340855b0d7c63684792112184c0f642a58b5a42242f780f4854701c41dd429f8bde16bc0f6429d8bc21cfa14cc5e30d2d024e2988092800b00144bd410b800a042a14ac005192d00d600280348527001426c41e9800a07a213dc0050a71066e002819a84c300144c8425f800a3f5a12cc005086108fe00283c484730014217422f800a482a111c00523dd0826002860c8407001488d40f5800a03d20f6c0050ad900a60028028837f0d540df4197a15e156c20541958616432a02dc00100b6341468c82931955016e6658291052a32da020c22f00b6010209bc1370c8218e45bd413796e618ec5ff412188de123a066c0e3028102961a980992125002e008914e800b002c0028160804f1bf411f4005800a002c4608121019a009a01ec3750149008e18390ca802b0ddc1319072800b002c460802304e20d5c0028015026e0c642f18bd70f520de401e86e70ed224f447e8d5d133d04de61b8022802b002c4608137004609c400580150c3e16ac6a2823906ae44bc153870a824f09cc5b3406186b205c2011c00b0046049c1ac81710016008c09385ab06b2230426a84cd1352018428d91be824f002c46080270016230401180cd9942133406640238016230409080230016230400285650aae04dc09384d304e6178c4c5869308b618ca093c00b0ed22302081c34f0ff502961838fa6813b0dcc0cb405184e60c64811403d807a048420782a4809f0d645eb40278ede1dcc4df4023801623040118927009e0e64213851d004e04dc00285e1007f09cc34b4027804e00fa027c399084e097c21440278016230401185ab0531008e00588c10046113c0278051203a0e5c8138027004602940dd809c814b013c028901d014a001c2c08005205e0e5c81380271fbe018c08181cd1fe6088c7e887d5217e3c2476c915b1e2e09144484103809e014480e8397204e008c04e40a5809e01441cb9027203a009c01181c7013b39341e588ae80a3002c46085650aae18bc0138023007a1dbc2f18988804f15942ab8051004e18ba028c04f00460e5c813901d205a0f24457404f8bf200140278695004600fe005803f1181013e011800b118209cc01fc03d04b1008e1cb83f50016230401f804f0bce0e5c1fb81c7000e15942ab862f000a005401181cd014a014475a809d09aa246204ec1ff03ea3fca013c273004d013e13985e5004d00fe00582091181009e0028696803b0cf41304005800a002c46040059ec214dc0ad876f009e00fc00e87cf002a008c09c8379014600143a480270206415428d87cd013a238481f827b1351027604e835906f22f5a081c3590a6e137c8c885f902e201864cb88e112320ee44cd4027803a008c00a80a30f9e09c430f90812322137c0134005800a049a013c5370f9e1594013856900461d241ac90550a360184340861f0e1607b4101406186b21d2401f801d0a6e1f3c00a8d4500c209c4897870b0d320a9c39e823880c300fc29b87cf0aca008c0f68341013a1c2c34c829f0e7a33e2002c00509a6040a002c03d000a13344c0404f803a1f3c29b876f0ed201844668359009e05c613983190e15040e08180050549027613987ce80ef0d540b8403f8f9e19fc01f809d00ee2d6c3bb84cd12d501de3bb876f12e901863bb88a8807f15942af8653007e1f3c33f91910a360d646a289b106320c4c67c403f8ed2157c2b287cf0ca61a1c00e8655133e) (ReplayFast.packedGroup 6 0x229c17f88a285c3229c44f8365112e1d2410e83851166201c404861d0f7e1ed445b875b113204e4831835d11460b8457888bf11762d6c3c288c681471ddc051443986b200d205fc6970bde1a6205ec0bf017a00a40858c76886f178c134843183b201140e942838dee0a0c174413f89d613a4872813f213110be28d86cb16b6185c30587590e7e0c942e4881103d910ae2ee8af2884f14cc0ac442588de48a220cc26520c1081622c84248003000410240cd8a160332052c50f01490fe609c86e482bf0f540af42df865a0b7a1f8c25110450e4e1ae839280ab144c02a42bf8a6a0afa1f7c3570fa5008e1ba80228243144c09043e98b0a359213dc32f04f50076195801c87b70fbc90b431d869e2c9a0cdc7490c31061e0c3819a85af0dec16b4231863a08c212cc37b04b109ee19e827a86630d7c19843c58e9231921d6c345068e23421c9c16d02ce1f9a1b0c427006d0d6e3c38783117e0a3446343318c3e181a0c0c35f030100860098021014225b413783e8864309cc0b0430182da059c8e942c185520c6a019c03312e50ac628b853e852311ec3ee428d9ab2016a119c1390e920f12110c16d02ce0d6c158421b862e016a0fdd1850a7d07ce10d868d042507c609988071012022c3da81f31a3504be3b8876b138902e612783848037006c01b88a7025e0c5c05c412f806e229c05c88a700b6046e3bb88be81731dc446340a98a3a3062051c76912ed018e3cb82ce80370f6c61380370152006c4b989670bca00ce3b6896e80370f6c00d8305118d006e1ed80a9118e342c613803702d2004c00d8167010617941f880a31fc63f947cf8fd90b02168c03184d10992460401940a99a16004c00d91e48147229c44d8255118500de1f180a9062602a4009801b0146342c1198037064602a40b6816705660ac42ac856b02361b6c246848b1a1601ec05180db01720de41b083330662159c2b08013004218b42f483f3014210a420584fb0a3e22640bb80fb025e053417e89c4823702a40b38037064605b415882b300260094079c6d901d902e6054803706ea0c8c0b6816706260acc05c80f30db22554268895e81e7257c3b28962817300dc19180a902da059c1ba890506260acc1bb89210ace15842ac80b90d9a192c4ad81fb0c5a40d205cc319072502a601b8379113202a401b837701e602e447f40f387c600dc1ba8361114a04d446388a311361bac33c40b986ea0ddc490891f026a0de400d8025022203ec05c87c1124902e61ba837712420bd413c834906c21fbc3c483ad070e3dc2054c0a911961da405c805b006e0ddc1ba837906c2244447b8959126a251c13c813519021f0432f40a98d5e02e40098021006e0c8c3ac851d015232841bb837506f20d8444d8025002603cc4518349023623c447988ef11d6233c70c827903be205a08dc349026a046c46d893312aa26340ef8b38823704d41a48167023624844a988d903be386404c80e70f660a34738411b826a0d240b382790236234c4968af101ce02643d98e7103e239d208dc279026a0d240ef808b0f662bc444b40b9817200dc46386af00560c8c3b786af128e1ad460489a081731abc01b837706ea0de41b08321085e02e456d811b138a253447d8963127609e409a8c810fea0b0443889ae82370dd41bb83790eca0bb409a836f085e15ac2b087050d5e0d840b4801b004a252c49c827919021f04438811b135a0414378846b1ede08847bb40b9817210643b3876d138902e61bc837506ee0d8414880b906021da41fc436f92be1acc49f43018ace158422e86530d290bb647c86b311d902e64e280b908ba1dbc1fc4291852210bc357812105da253447d8963127626bc1a481350a5e077c694864113390bb62b585610e0a0bb430280590602257c37889ac852310bc28983f90ed20a42180c6b30dd624fa176c36f128102e64e2894d11f6258c49d8349026a14bc13c86eb03be200c44a80b90ec50a463b789c4806f00dc14882ed0eca231a176c74911950a4618c803703ef0cac1c840a38626309a01bc01302d6006c0b6802101460d641a08003006e17e43ae80a88147028c0b5801b02da0e2c14840a3885607dc176891312360d54051891700b61df448840a386aa15642b5870f06021b7405142ed984e0d542ac856b0bc61b7448b832101470d5448180a305da0c0c7a041f783ee10aa1b7c6b313290a461a08c15006d07de1aa8291182a07dc02d8c270bc6179c46585670ac215642b585ff06de134c4c241fb92c617fc4ad41f78ab215ac0b386dd086207ec21c81f7086e3a5a21cc5f902ce10dc45841fb82ce07fc0fd8f9f086f1d4439489c4886310c40ff81fb1f5110c675181f71d7510ae0b5816d08560d02217c42f138a253435a89aa885f10bc4a286b112950a46001829120c510be35986b7134d0a4621783550ab215ac1c5829108621b72148c897184e228c2b385590026006c0b380a301061794070862d052110c64658c270bc6016c45f877d11850a4679e8f5705223cc2217c38b1a1510ae009801b0042028401b442782d605b41ab860715ae0d0220cc949137a1acc4e043f9936a251c35989b887d318a41af8606878b0de41ac906287630c642cf428f8ace15640b5816712da18ac10d402d86ae004c0b58167004209c4016860682ef238c3b388de8147004c01280ea80fb)) (q (ReplayFast.packedGroup 6 0x27545398af1146d15163b98a9c88a3071c10b444d8276217a1b7c35f0d920dba182c11d13b6038451e4219843211342248a8684332a4c2288a7e83cb079410c4259860a09642a28ba0860b0964182454b82f209bc76d4305860a0bfc5c2454586062e0a2a0c449152914e6270886c8a5b2ad435b8a448a4b133426a8a9e84b30bf412c451d8c4e185401b450986ce0dc469045078b9e176c01b418786fe061a27bc475096d068e1db81a30b7113b623a86ac89b3007c23b87dc899701ac782421383c2099410944a18942128e55a8781156512863be877b1561126e3b4876f156912363b487731565122e0388028890f158c2ad8702890b0e1c18986a4890709b4027447985fe038432d446d86be0c7a235c6a701ae11ea233c5b50e19114e0b58692889f0b14892443fa432044a127c271049d082e133830d16ce0c94105442f86ae09c45b3439f86ae0e7a1f1c5090d6e31f21e0c45f00b90ebe322800486730dac07d80e302990b6e1fa85b308690a2e189828a851f0de4147429384da1f5a127c6211815080607d8bb8832700f468b8022828b14b416d40638bc60a4c3a2402d93ba0514554842f005a3d8c552877514ca1db45538ca11532356451f8af10f661efc1368145155210bc0168f63154a1dd4532815713ee14bc3b68aa719620f02016c145155210bc508819314ca1dc43ba8aa7154a27740168a2900c627dc29782690402093c5418a5305a634243d9424f849e10ba100c45d0671018e0998145155210bc3b88aa71ab228fc3ba8aa506ce28441a28201049a0e0c1278a5304f20c7454c8d391506143c169806318a1093e2f18d5903320c440e98b1f086e0bbc30b8188805b27740a28aa9085e29943b88aa71ab228fc3ba8aa506ce093c100802d13ed0806217853305fe08740d38a82805b00b45474193828a2aa4217835904ae055c2fc89f706e614bc0c98aa70eda2a942d58a8313ba0d3c04c82d30f661ee43df88890fc2053c1008a2921c62cdc529420183be0804126822516ce0f8c3b14193828a2aa46508a99085e356451f89dd15e21ecc3df815713ee0d641d7843e828b10bc3b2876b0ece2a9c5328aa5028a28441ab8271131e294c4ee81930d821ecc3df865f02ae27da0c9c0db01c2038c51f8a99062a1b4c7c48390828b1d9c552876b14ca1d9455389dd0a22064c4fb83730a5e0514514826b00be0ddc51f80e1074205343d980f701f61efc4448a53029e0c3c4c780ad064a0c9c1748643048d064e0ab842e828b2a3c4ee851106a21d9c552876b14ca1d9455386410eb635740c987c10dce1ed443e81450632178c58b875285b718f4059875b21460b6a21fcbe1145110be2178aa915461ddc3b9876f14ca2a940308aa6887b0de4043443b8a46112421cc4030eb602cc3208f58885f1da4551442386aa021a20ecc8521c50f8e3758a528783438c52943af8eb62a3a1d6c40f0bc21a6488586970b5a05aa1cfc271131d0826104821b096504fe1a5813e87371bf401e41658da60592156c2ad0f710e6637c86f5006d042e0f3810a872b05dc27d83938be2422217bc27905ee33c21b7c62507810d8629a80f502a90d6e2989166867318745b882ef0d2a1af40b3433780ea42ba198c6cb1a990c062d982b685f7112c22042ed868e0bfc82c83a085cb072c0e483fe85c3109c29f42ad904a1072152c51507350a7e29a8f8c830f061c0aa42959516112454b429384de05e4384428f86ae021a146c3a10f260b4212fc611006d096617a82f9171503b60238c3d01d908fe34490708473079c859422f845e03840728ace845f2b0c0718b8e844716242f880368027004c21c40bd802602f2110c013085d086e009829e8413004c15241ed80260ab2002c0130009042e009810a8337004c14a4035802600d20c3c013052505de009819a82db004c0c3416b8026097a0b4c01304b1059e009823e8237004c11c40f5802608ba079c0130445028e009820880b7004c07a4037802607b2014c013005100ce8d58758805b19040c94025823e04ac7b8401b823e04a470a40138026006c0b5802502da00b4019805b04360cdc11090570da61502019c0330026006c01b833101e6229a01bc0a3006700b400983e2805b004c00d8033006e0d5c303811b072a00b414784230842059c1b084ed0a7d059e009801b00660d5c303803702360e54016828f0842108c2fc817702ae02545b38167070e232c3d280f90a7e1abc3d9851f0d8e1efc0b4411b917e1dbc46340338026006c08d8331073e00ca01bc01302d6059c3c58036825f0d74370411b823604bc4bb42338a62069a0b4c2ed21c60dba051c0a311a9046e097876512e5008628983988027004c46583af0026232c1c7838d0ed21d9445f88c70672016a009c021118e004c1c48771114d00860098389114e0a3408d401380260e3c453802101e70d6c46140138042230c009838d06b6229a009c013004a05b40b3816901e60c020b4c8a302d21d248318013004a08cc0758cb48467038444b41698042230c0b488a704ce08cc136889f1132226c1f888b682d30bc40b4801302da059c1c0843b06020e4c1ae82b30db202ac46382e505f62292010c24d04d209cc1378021114e226c1d682e105e209341348273004209bc44d88a7075a0b84009802502da059c21d830106ba03ce07982b28877) (q (ReplayFast.packedGroup 6 0x1f1c449887a82e31b4c3a3410b93b60b4c50740bd81fe03f44f64061862209a40cc8437017a058c0858b34803f3d84030801f02e21dcc3b48bf9194213345f9417180c2007c3b7877317ed0186030817104d60ddc00f8769009e2a2a0b8c01f0ed21dbc5fd8309094213345fa401f82e2007c3bb81ea82e3007c10c80610612007c1bf826b02e2013c00f876f0a8105c63b48294803f3d84030801f17c605c4246401f82e2007c3b4876f0ee6128c2928c01044e08b428d8c1107711186258873e875f09a42cd417182e23d82168c5e306321d1a0b8c4d506120184135837f0ede05c4250804f06b20e4416884cd15c10b461ac82d3099a1edc5fe87f1077217e46a28b6706261abc5d98561173105c60b8826b09361da429b82d30f6620a416880ad152e0ee429085f90c6e1a4c2ed869485a3140429182d309a61ecc3f9882911121334099826b0936017c2e587690a6a0dfc29b883101ee17b420183b90ffe17e423484610bc21a4c31b844107520ebc2598bb517361b9c1b682d0875f09ac34986450c8e18dc29183af06da1d8c0028c9c88c3118440c43af84d6172c5d685e1244e0ec41d786928bdb2ec45ec8b9706da0a34373907c89ab007c184806104d60dfc3b485ed0942013c26a45ed803e2862013c10f004d0d2617e834904f203945b145db8bc21182250c7490a6a04e428d84a12322182c26c45cb861e263c19286ba8b6f0d5418989288b4709a4323889c8b0342c467445258ede1dcc5a1450595da181458844ff939202644f344c18c8e172a21ec0fb06d61652116c76f0ee62b920b8c76913c901861168f610a6e13040b887690ee62dbc0308b6a82e313041168f6102e210f46508773099a2dda21ec4c1087a05c226ec359024d10f621e8f6082e308b40b887690ee62dfa0b8c22d09823d843b4801f163614dc55f82d30f6e1fc45b481710762176c1aa86af16ae15845a444c1845a13043b78b6c898308b426e8f6109821dbc00f8b19157a0d6416984cd0f6e2de43f888410a362d1c3ac86af04e62d9c2b08b5489bb1dbc2db44c18ede168a116c22d1ec213fc11685010a0a1dbc56c422d8ee608b45438f61098210f4116876f151113061168769151511263da8102845b3d841168449018a3d8465084cd0a89112600f83710ede1dcc3b48c0d168a077c2698be720fa0ec437e8ae7177604cc169834f099a1ecc045858104f21b4c5ce422d88923d84116843d86b210f4184443b8d9a13040ae831501e6178c37c8740845b10ec2248f610ed2007c4f2827306f208a426e86fd021e0c3c11644dd86e204cc50c8a5b148e077c29282d2887711247b08769003e27fc1b8813508762cec56e81df05a60d3c3d987bf0116197c4928277176203dc1ba86fd061e0ba2250c3590e9214d41bc813908de210428d90890eb213ec305840b011e02442a186a488931dbc29b801f142e278c16981330f661ef444488290bbe27f429a8a950a46100c22484dd08d212822efc14902b5140e2ef8bf089ff13fc28145db8dfa176a2efcca117d513fe65084fe8bb70c3c20744d589aa133459f45d38bfa180457745918b2212ca2e5c5cb0d2d17164f082d31429102620489cc8b8727641698a0c81b304ec06c4521889214822b0c34b0ac108fe2c1823e83e30d3c0f8416d84d205b22cac0e1029914961a787ba89430dc4320876308821b9c7e9448581c62e22232ca930c762892204c2d314010a3e3208a2283d7297c2248a60835710240f5418183a63d740ec401f830202ec7b0801f186e126a0c0cf61003e098c1ab837707220a3c23281810092187c24d4181813606ac0c0849a88cb007c61b8f60851f3d8400f8c370189037e00180df1a61063e3b48a7c803f0c247b0801f08ca0a3c0c7849a88cb14dc0ad85251ec20a3c00f4225945e02cc54a41e3945e1d6c54a40c58ede1dcc558401f9ec20d5c29b826d003e20ac06280c7027214d41bc83910fd2165407580c9044a11bc0f184a0844b14dc2508305044a02ec23282191e9e199479c42258ede2ac200fc53702b614dc7b0826d06ae1c2c3f481390a6a0de400f822508de12340f1c0bb03c50896064853701de0c1424680bb08ca086479c8f4f1dd219941128a2c83c70d5c1368b670e92146c27d91910eb217c40f184848b831bfc62645bf8df216e22dec3131a92415a2dbc77316f9169e600864116f9168e3b48b808a4314847b645a18bb200da2ccc5af0acd165e83385ad22e9089e2668c02802b00541138c6e8093098c0f083570091037e2fc80de83cb45240f2449188de12442cb80828923010c24841e583ca19322cbc06700d63e322c8c875096905fe8a882c50b2101260bf8049042916561ab83190f190d868d68ccc803f007c00880c506c1078e0f1840a8b2715f425b44f3868213cc66484b68b2330f4088458b873200143a145818ed230122becfbf096515e6683812d025638122bbc551107115ce2ce84b28ae3171410b456f858a472a2b6d169096515ae0328f2e8ad30c6463945678d2e02fc329417ba21605ea2b2c6a3162513ce27986ab06810bde53589d31492298c17b8a348ac309e40708c748abf0fac1ef8e3280c70c5c031455982120a1a0b5c6970d2a17240b545578da223721c9c46f096601d48b34177872605da2a7c6e30e7d0126024912a8a5b445c2968a9e8a9b) (ReplayFast.packedGroup 6 0x2a1c4f0836d04122acc420829714850826232807d09de27ea0f8cfb71429063e17982790a96142c18e81f1031d01f6104802d00fa2acc1cd8373079e2782104c9e10412295c07d836b00fa2acc1cd80e10a5e0532104c20914d2196c298807d15660e6c14483750a5e0dcc3b28ab10dfa0c3c3a2874313c21614070814d01ee459c14140f188de11dc078420980fa1dac559407d841201f224cc77115610826104802d089232842648ab0841327842978359073608245588ca1153a2bc43d987bf124a438c07b8a57131e0c3c37e8303893206d43a242098736196c298802b0a2e46442c485f906b20c0c1038a5709a22a7423786c304121414001838f1afa2cdc13d450580aa00ac361846f0a62145c8c8874909f6107c111870101260ecc231439b8cb6290c1cd8ab10a0a29a42a28ab300561b642688a9c8a8b0e6c3b28ab08a0b1414521420f8a2e083a1cdc39b148511963b58a6887370e6c2828a68873711941cd444989862a721cdc3730a5e0c541cd89e10cb63564559814d01b6038c54e86d308910e6e07d80fd14ae0e6c016446581ee05241b9852f0cb635645598545005a04542618a9d02ca11944f04545924a1f043da83730a5e196c6ac8ab313c2053410880db153a1b4c6a045058cb61dac3b88ab31ab22ac2277c1570cb512f618b874489271164158444982321d1c0e38070877f0c443a142cb8bf20b520b9c545168102d6133853704ce02d40ab89e8816b05cc1338a31059602d413383bf144a288c0c889cc877f099c1658173016a27341df802d0eda027451787c10892176a1dfc33b0eda28ba19dc2570c2200ac2c48359006a0e642b442cb84da099c50042159d0204ac76341738ece02d209ec55110cd02d61338273145901c61df812d0256380a037c5d315d217fc585406d8a0a2c22032c13d0276099c05a802900de01c4032806d02e634c41bb833b0486000c2fc84e7027246440ad82150596125c249868311ce2c945374493800617e424b8699005e025c0654215800617e491e406d86ee0cec133813d027602d4014806f04860194038806d000617e419484ef09ea04e468a82c5042a20340bc80eb02b6095c340830d0632071433c8493097a41ac8334493805a000c2fc867920d61b7400185f90cf213bc27384f5027214fc00d849308b219bc04b8b93160617b456946818652429233cc45d0d3119ae3b3865a85ab0bd413c86b71101001600282d4836700140d94661800a295232dc0051555195e0028a668ca70014542464f800a2e9a326c0051535192e0028b008c9300144fc4647800a2f12322c0051481190e0028a128c7f0014568463d800a277a316c005152118ae0028aac8c5300145574627800a2f92312c00514ed0e9e3779169074d188618887448c3f1dc43b58be88c371d945e446198c36317225ac4b5245612da309d21f0c9118363e3852f108d18261a390590ff9181e2e18a7e8be3145c0f642c38f7e0b0a2f6cbdb1a022ea2141c2830dc50a5615b82948a33001428c8a668a8b2cf42ff85fd1665114e13784528a6f001451545198eea2aaa269d0ad056d133631c8a8c898b02cc4ec449b816628ea246d1ad15f10ba64ec80b3139903160c582730632178c218859a800b14dc0b080c5000a328426682e8800b001424640c5800a0312174c0050a89063e17982e8803f34548e54005803e001429b85ab02c1001600f84cd000a14642f640058936134c26684c5031e17b4016845b10e2478435f85f1000917b63b48aa08b3709cc2cd45cf8bda28c22e5c5cf0e890d0e033811285d7099483942e9868624020d0c2e905d60c940d08034890b12142d1c0e101ca2b2a2a5c34b14e905de27581768947155425144d59ec61352104c209211105de271817689b304ec26c4287864e388a0f4c28703d1119606d814c858f0264502427b88ca190431c8a2c82bf15442e5410b82162a02061c167048e168c13d4097858e030c0af809682db07842a5860f02d906760ce85d103b10a9e15381d48c07107c3ae46018aaa154438645fb8c6e07aa2f8c0a3207916461d1859086170c2c61145ed81662a5a2edca311942289a2ebc12b024a05322eac55d159910c60e9843119b9172e2eb84348b931ba43788a588b5b1ed457c455f864a47f21dcc5ad0abe0ee22d6c3d907ca0f9c71a45819c960f4c71f454180ea044a292c589239218ca291c523025604b470745239e7e04a4717401b80363c6c0918e048a4316b401b44b9801a03aa21ccc5b0cbd0c2618490ae868b14bc21c42cfa1c610743e087150fde158214bc133068a038428780991a361edc3f8879705e609e414b82cf0439086e25c853904364222280c3530d6e2bc4442885489ab095c01586bd01e617246ac831904e62c7c2da856888830db4295844110f61d8c1d4802d0dce12ca251c37b03320c4408d8c4c83d707ac21944a18baa186c34c449788be125a170c45f05c110de66a920c878b1b14079426181e642220c8c50f0c0202641698dd3032106fe07681be806700ac12b858906b2145c3a4837704c607841f780df078a00cc0ab858104c10ee680d83e11c950b1e06182c686cb17440db90d6861316bc14ad169048909ae37e892501ee0d6a05cc34506ca02e2116c6cd02ba0c2c30b860b02362162113c327072108662618bcc803f007c262802c83d7))))) (q (q (q (ReplayFast.packedGroup 6 0x32c73c8e831cfe39cc72d8215008315ec020411780d21d3c32a811b04e205646ac85170a66117c7b181610ad6178c3a2910b0e8e119c58f868d21120c8c08b815482c301a43a78655023609c46ac80ef08ba3d8c22f80110bc61d148858eff08ce025c8ff807110f204c2034c74f0caa046c03482708237178c18881610c2e182c08d874482c300440b585170b3605820b5d19102c2004484485e30d222d6c116845f0622092437e8237005a03bc0b584c7045d05ae1a384c314e504c607780a70a46025c11780cb1ce6396c0988e7a82bb399424f8e5c80231d3c32a815d04e20044342816e80231d3c32a815d04e2004430b860b02361882008c15d00220c8434c415d802201a628b853f0a6613540ac40118cfe1d3c32a801104e211747b1845f005e032c28b908906462d6c12b815d0d0601a46868547242a14c403a815502b101a60778305068d00460b586c90cfe2d6c0ae86830d0e1d24658818b0a2e11747b1845f211200bc19480cb035e0c443a28b1f0dfa046c0cf85f5012e020c008913100d106be68685470a8605620c5c68702df32c40b0416b8cfe033e6a282ef02c1030e5e38b29177e06445de409f81ee03ec0c78a4a80c306dc0dc83ff036e06e4067916905b2027c0b7831900c2189a04fc0c302d614d404f84b309c214fa04fc16b018614d40d7818b01ee0bc43738209013e1fd43da853f09fa145c28983a104620c4c18b831c846308bc3608b9484130b640b582090a2e144c5d68ba309a21dac5d58319173d082606185350a7d05ae0d782d900e6030c0c580f705e205ac37384af0462082457b89250f821ed429f80550a2e2e8c1088bac84130bc404f87f50ff21ed43e389250a7e145c2898b0504222bf20d7c2d900e6030c0c580f705e206bc0b586e7156e082456342318c96193c104c52f097e438a0d7c0c305b206bc0b78535159214fc28b876b15a906be0ab863e82df191c3b5877504e105ae08880d7096614c4312415b951a134454a40cfa2d20822061d13f0372030c0db83fd0c4a06e40db83fd01860b6401681150a660ac41cb815709862f7c3b58bc0818706e40db820881170dfc06140618eca1db4138400582c2001431580610eda18a41ac8027024e09c2030c0050eca18aa002c161000a01840ad8379004e1d9c241862880c301840678629011605bc05a8cb08117056c03080cf0c520014013863d0c8605ac31d837104a2077c1be834f02660c3c650864d04561fec32987b300261f8c04586fb0461033e002866a80c3001431e86430cc20184322816f04f2009c31681910ca61d9c3148ca106b2193406782f5197d05be002851882d71dd432b4061800a009c321815b0c7a1d9c314816106f205bc3298229045602d2002c16100c21b9c002830f049100160ad837908460184330863d0caa001428886e70c8a0c642f181af0e8101860ad829b0caa18f421d853700be191403080050cc20db413c82f5063216b40b5443b82b60de414d863d06e209cc02782290c52191457c87b311121d8c320862c86932bc444283e282eb1dac603416b911a1fd40ba41678942059c0b5429b8a5618b2138c00502c106be35781dc800b18a401381af10821934330863d06da09c432181030f662224261802d08760014316852b0ec619042db853684e30d6413887de83bb31542b041af804e177c2d583590cc2194c324864506f218f413c82f501c20d2c2878ccd0f6e1fc414d86af035e1d64321851b0c9a0d24043862a82970dac09a808b03ba052a19ac48d0eb508f619a823c889319947c2428589da0a1408943cf879e04a408f8de4879f39bc0918de2863f009c3ba831e877f009c181877514d500960128f1b024a3cd21cdc4850b462b0205cca4301c202e21a3c3471e860f7c7a5438593b62a0404c8a0e868f0f4c1e38f44863f1d9c536431d8c3e186c5e543038eda009a17fce0f0cba3832179c12307d604a479042eda3963cca16ec5cd0b410a5e31a80ef060a14b47a04283821e156212fc62304bd087608a8ba500e1082610483e707ca0f3472042098b020fac1ea902483e3400c80584131d8d07b631c8b74828b05145df418f861e1bf41818cb082d30d1c23c40b99486039456f4027804e02e4224402782d2196c03e89fb02ae29a401682091566145c299877115620ac401381ed01761be440a8462804f02e454e865b00fa27ec4f0850b02ae29a41b3820915661dc45588d5914860bb40168a1504a6063c0138a5682d3196c03e89fb02ae29a405c8a9d13c21ff43da8809068e00b41048ab3021e134452b8ab105f20d8c6ac838514860b7413c86af063a07c205cc0b90cb601f44fd82091566055c534877108da2ac205cc65b00fa27ec1048ab302ae29a41b38283052e00b4293877115621b2c5ad831f064a02e40b487630dce0efa0b4c63704f6196c03e89fb04122acc141837d13c2055c53487711562356452182ff063e0c9c1928b5b142a0d9c0b4821d150e2dc4308811b18c105a603e89fb06fa093482f40b98cb608245598d5914860bfc50a888d112a1ed43cc85c501722a1c5168b710c22128c1888168852f196c03e89fb04122acc0ab829714d10a0e32d807d13f60824559815714d20a0c016829785721262141c65b00fa27ec1048ab3050614cc24984c714f10a0e52b8a150cb601f44fd815714d2) (ReplayFast.packedGroup 6 0x18940ab803d010a024c03e8ca10a9901f653d809300fa16ac181407d8c4a024c4f780ad00fa189404980ad018600ac12b8085007a27542a4811b0caa143c16983a1015d02b607a80ac8187189404980f50176030c056cca10159030e04980bb010a00f44ea80c30236143c1d08a368187024c05d89ef00fb01f453740938126021451b4093807a275457c8a7c810b021404986250a2e218453d84d10c4a145c4308a7b007a27540658bd305a62cc47b180c28197189428b886114f616ac061c76d17b5024e042803d13aa29f41088a72810b0d54042827d060e01dc04986d3013f1d1c0e082b2812729ec042884106aa049c061408593aa00f404280db0d82210453e408593de292c3128093022a00b4082808514961bc453d870705fa0c4c7bc4093876a1892042c5130da60c540b290450e8e04640e3821c807b1894049803d02ae2bd431280cb007a055c28b8861108229ec2688afc807b18940658517013e218453d87b30f7e24943b680f70262189428b886114f600ac362884104ae021401e85b501e641b204fc0cb06b2024c3d987bf124a027432f8b911496027c53d876d024e290a065c1170c4a1ecc3df81a3019505be13681790d8d032e065862502ae27ba065c7b30f7e00b406581318cbe292a065c30f0dfa1d140658077036a008a065c6fd0c4a1ecc3df892501ee0d6c09840938f661efc04980cb013a00b2065c62502ae062c0b780ca8317062c04987b30f7e18940ab8ca1033e2bfc2618afc833f1894650815706b203d449280f7174a02b41ba830f006a1bec0d040938c4a024c525816f0f6e1fc43d987bf13aa055c2b086af0056197c065cb030ece2c12049c6250a6205bc144818b061e1bf43a187450b0a024c28a81b109e213d4237833b18e1024e187837505122754070819f061e1bf43a281b503762d9c1ab80cb014e024c07781a51ced024e8b48092833f1bf43a287430b0a17040cf846300a9067e07a80ad0dc5062e53d830302df18940b7819f031606bc298846f169e06c618786fd0b261d120d7c02d0c4a1ecc3df81a382ae02744f7418b834600b43d987bf0c4a130c04e818a834705bc0d1830f03571bf412441a5825a378a0d1cb4f033d04c6298830f0dfa12dc8ef853909ea04c20cfc16f09ba29f20b7c16f1495062e0ab8afc82df18943d987bf02ae197c4f740c38eda030a07ac76b14fa03d43b88a7a82d71c9c397871b206d05860b087110e4a3d520b0cf530e323d6a0a2c0110a9d04c63a185650e8902be58e8f63148501f608b8625015e29ec5048f630eda01f208bca7b0eca29f2061c76517cd02be3128a7b0eca29f40f7840d014e275404c80af0f8229ec0a4892501ee027432f8a4b005a1d24289853108de0d6c02a87010dfe056412b802b044608fc27d872f18cd02be3da82d313a902b608b89d51ab208bc0568bc1171e2bf45e9834b0a1e050c1b987b31a7a1efc06140ad93aa004405680af02622f1c5de8afb028a2d62098caf10f661efc26180c393de00b404f8924815f1c3c05740ad9ab202b45f18b86815b2754285851715e21ecc3df80c31f6e0dbc1af85f118da00cc3578afb03ba130c0a7892514962f0c05680f70df6069410d9064818727545f180110185045e0ab811682372e345788bd2822f297407ac011016f1dd401340af946e356453d40a989c24762048c53103f5010e15d855d0ab6045a020c4ff13e100463a78655023609c426a874f0caa046c1388d590a2e178c02082ef0122004415c83310442123c346847108e6119c24a83a501d6010c0ea40918e9e195408d82710a2e0b82008c74f0caa046c1388d5900220104177860b0c2e08bc0488399098e00b2048c0410bc61cfa034cf470ec23d22008c0910e9e195408d827100820bbc30b860b1ab201a42f1873f073203bc00880a9015e117c17283ca815f00b43a7865504e23d8c0538eff068e032c2618e791d0639fc7398e7b17aa15d432081f881231d3c32a811b04e2010417786170c16356403485e30e7e0e640778f630152029c00881b1036e44fc1e581610121010608d874f0caa09c46ac80690bc63d8c00886cb01de01040d881b70d260f2c30e9169014e025c1178091819602ba020c74f0caa046c13880691ab21b2c07786bd0d92178c7b18011012203cc01b86910d2606ac22e845f039206f40538131009a05643e880f500820a8404b822e81231d3c32a811b04e2004403487390a2e356436580ef0d7a178c7b187490e1e156c2dc8159027214cc0d3853f014e117c08b81a30122020c007840b09f6129c18280b70196133c1c240b79cf239bc73f8e851ce60f7c05b40918e9e195413885170a66156c3a484d905563d8c09c85b901de04c43e88153094e13ec205809106821d54182804182c2029c0658e791d0639fc7398e5b00823a020b0c16107d60f847a2413181de04c418282f302c338341ef8e088263029c07780cb079d045e1dd801700320a42034c5e300d204c40b0811700220ebc034874f0caa046c13887470e8a442c6ac8f630d1a03cc2da8b1e82c31d3c32a811b09aa09c2098c6cb16b61a243a341178bc6045c034874f0caa046c13881591ab214cc22f845d1ec6145c008874522161d1c37c86c901e600dc84483270bee13c42c8816103ae0624006882b215e04c20b0c0ef014e220c2b58305068e)) (q (ReplayFast.packedGroup 6 0x254002845d029201242228015005e029c0f080eb018e045c0598e6d051e0aac0a780110269045e0a480eb018e001400a845d014e025408c830d022e04b47314119829203ac0638005002a1174053809500920c3408c81171cc604ac0ef8346822f0c3407581490092045a08cc005061a052407580c7002a117405380950092378408bc29b038e06ac01640eb800a005404a802f04e604640f08005002a11740538095005e09cc0a48049022e01ec07581b9048903ae03d8cd521621f4407583ce837345a41398e23064e26c40dc8096822f0ddc04a8015000a00bc13981490092081c21b88e91c4606dc08b4207800a005422e80a7012a00bc13980491bea1d846fb820722d20c041224207800a11740248095002a029c1e541e1800a005422e809504e6012422280770b6e029c0a480c7062602cc731812d02560d1c6f081dfa422396a059c45b0296197c3e087b50b860d142044015800a0054059845d0292113c16281e103be05e414583130d120a4a0f0c2730092078471183090d06025a059c45d009215ba00ac35704e6005204ac273012a02cc1ab8015802a16f40ef401586ae05244d884190cfe00520efc0051ec61174222842f029e0cd44eb414f8a5e052c0a7834513b228ec21e8a96829f2734518843d1435052e5278345143904d651783451529031616389d08167001422e8273016603144eb8a0b069e053c3e087b50fde04d40e98af908be00ac1ac86af024e15845264135829e1f143f287c114fe0dcc09a80770b6e2934511828f03be35741648234818b02cc2978445018a143c04c814f141a1f043e284030f6a1e541d08443140619042db8a00818b00144ec840308ba0dcc2978445029e1f143e187950fee110c31b8641139a16dc59b81d313a203ec17a820704f20b3406289e28167001422e852f04e6119405984c5139a16dc59b81d313a2081c20e89e30dce0c6412440b38a1e026450680b314020ddc2db8b3703a628141a583a105ea09e40a587b288cb14bc4eb845b0b6e2cdc0e98a4d040e10f4544801108bf2a2c4f280991431098628b8260866b29fc51c8a23066a2a2a22dca7f0166288a22cd169012d115e22b821b05663fc222bcfeb047a3fb2224c4c309922a7a223c5fd004d0a3e1478a7e82270b146208112887f3a440928ec6830b00c40c2443b807a395a177c2ef0009071e15581c685df176401387670b06161417785d9004e1774213c76d1569108e700803d1e25106e00590f0882f0f744944413882638cc1489010882700f41218e3e882300f46ff440f8ef22a521ffd0dd227e0b9a1f5d017052238e21f3c3e71c6e0acc72743e7807a08fc80f41f183e2390c1218e3683e300f4148901483170be430440ad83e2062c05643e595c603841f0cb9b01c62b12082c10513950f7e26f84e11f89065637e819485fb012424442e58a1e0b4c6e982fc802b098c1bb81e106ae0052170c2e505660b821eec32323990b5e13780a682330c340cc81188093117c002401d86ae00741f781e100920b5a1eccf8f0d0609121eace53056638f21e9ce39056639421e6cdfd048637ea1e5cdeb048637b21e4c3c91e1e0acc78a43c984860a3478843c7807a0a4411f8f0f216e3c421e2c3c51daa090c76743c5851a0acc766420f878a083a1e1c28d04864082047c51308de3e3404784fa87771d9c01343b99c92090c71e435b86b600121d7c05500090eae1d582910486389a1d5ce29007a3fa21d2c0a9028d0e762258026870b117c04443798826105c7264371882237aa1b7c76513f90d7e297833886a3002c68a843e868f049472e433b956a2a244f18a9f22de285a031c7470e8a0bcc34b405f80be0e7c0314331879620bc1e085ef05e6103a194c35306a2272a190c42700090c7622c90e485fb0264302841a85e71a8429042f1855608445e642e59fda090c7f742e1851a3fa216cc3c308ad0b3e1e185c6807b0f8401e42b387be00f2156c44700790aae26b803c853f0f9c01e429b898e00f2148c3d500790a361e9803c84e30f3401e4251879200f2121c3c7007908fe1f5803c847b0f9401e416784ca059a045c2690115057e22d815e82df0c4c0b7417789f205da11bc26f0c3108c6254846a841f083c002422f9ab20012116d19f1a6a067a112c0190971088600586de843b173c4ff421b87b200f210cd16708de15f2108c4cf007908261b580fb0412136c167420983ba1c54146412fa11204bc25641fb8dea13da0fcc459000907be0f0835706ee0d020b8c0d10bce07bc18c8aeb02e20f420f7c3fb01a2437403a8745061e055c088406f9efe00f41ee8e1e80db01bc03641ed8a6211320e9c23b139d071e11289fc83833b9c08f8ef083630eec15081af803200340d0c0eb00e306840928070834b18ec0f641a180e2047c0918e068253068408f81291c35068e707811f1c39068678f81231c15067e1dc83ff0079062e20a857e82cb143c1568140826304c433a844882633dd432e8f7282370eac01e411986f6090c12281e7206208f208bc3271251041607080e3164103d6264821881e7172401640d382ae0012065c0cb156a1dc453640cb8eca1dac53540c389a2283a057c07501a502b60f88ebf08223b0a04bc0970079024e1ce803c811f023c24540858636074a03ec10f0a860a7c1808cba807b00f407a8a5c807b) (q (ReplayFast.packedGroup 6 0x224002422385720012104c2b1000908162f880048407125c0024033806600120f6c20500090086010800482430484002402b805600120d3c1a7000907a612b800483c73d8c00241e18a6200120efc51300090776299800483a7117400241bf8a7e00120d9c53d0009069629d8004832b145c002418f8a2a00120c1c23f0566389a0bfc5a9052905e60c1800482cf3e047c18f7703663bd20abc09913a5053e120824720d2080a0a6c7490195052e85c91d482870014298914d22d215ca04bc3fb012d0476369886881ef0bbc2f440e78dee313202ec04900b9037e0ed81d50e7215b2066cbd11286026a003c007047a086c7de4063834a169a02fc29f04e2086c7184055a112098412f8462803b00743b3802700a206ac02a8765000a014402f405584e6001400a852f0eca296419c843d0cbe2a7c52287c10f8e01543da8893005a1c1c169887b04fe030c31b86950d2e183c16e401d8ece009c069806306e61d94002801504e601dc02881ab0a1e291457c8d3d0f6600b43df8055153e0cec1a480df0bf200740f1406380a20dba02fc15713f901460288ca1005e009c0d5850f000a017c03183730ece027c52380e1199a34f43d9802d0f7e09aa04fc30f06aa1b4c13e809f00ed018e0028ca102ae03fa02fc0511942017a028c02f004e014400281ab0a1e018c0668a5114660d2c0738157028614044f687b314b61efc1ac809d005a2f840028089088a052a066c30f00c600bc013800503560c140ab80cd19620472066c063000a06ac2878157019a00b407b84c307ae28f207bc4c313e9033600281ab005e009c031830f060a055c08e8517232217e4126850f0dfa02240c78745088a03dc2dd80cd13d633343dc88650cf618e44f940cd80c60c140d5850f019a28f41b08924819b16ec0028089088a145c8c885f900c600bc0138005124a1f043e287b510ca0334578867b03a618ec0198a1a823b001428780ff0216130c01687670a621bf452387430e8a33342c286e30f660b0c0fd410b8ece2a82031c02f004e08bc03180a5005a1d9c06dc4c3154102961aa898f06ea06540da830a80c708bc02fc02f004e01443b38a5a805f0144002827300be00bc0b78077014900be02f805100c600bc052c21114a100be0028273073e055c05285e30d321a4c00a8041005d029602f839f00221494168406380be09cc0088051000a17841e085f900c60c3c1cf85250e8d018e5288a330692296a02fc00504e6004402881ab0a1e144c0ab811d00be008402485e1078213a429880bf005a343c1cf8a3307ae27b202fc005023a055c008805103560b4436786bf00be018c4ff89f313da100c156839f05ca279a031c273002a178c031405f8d5e00441878a33149e27b452d80e1055a0054052814f02ce2812028c1ab0a1e034c06d805100be27cc201810b023b0c543698848821700144f9852b0a2604cc4f583a103ba1ecc35787ff08d2123a02fc00501b60144139801500aa00b40f586370531014602880d301b600444fa8aa106d603ec32f852f029a1f0418287b500be042a06dc005023a328401380d3035605e41aa83150da61d0c07f81210dce06ac01680db03d618e454b417981fe143c3b38439148d047601380d300a206ac28789f50ece2a8432f822f0f82316451e4051800a055c02840ff8ece27fa028c0e301fe08bc18a847d057a00140d585b7023a017c053816f0126014473c804106be117a028c92f00a105be13983150aae0cc2028c5e304e6433c0c08051213a48ec409411d81fe08bc2db817f062a0d5423e81ab004e04740b7826d02f21b440df857082ff27a41af8a30823b08ac4f3835f143103fe07f817f08fa03bc08e82bd000a06ac28787490a2e00448c8802b06b2162435786bd03be0ddc01980a70076088c0f08c4f098607a40f6802c83c3077411d41df802209ec0638eed03ba27ac24d8a1a82ff05fc1bb80ff0022032207fc1ab0a1e03fc0ee86af076208420bfc47d01de047415e80050356077c0bf81e101fe0bd418c8e770132081c0208a190a5e10f2103c35707de0e4413980c883c3045428b8011232200ac044858903c246ea0efc00503be145c0089191005617bc2c4862f03c300cc06441df88fa03bc08e80ff04f20c6417a8f1d01f62c544ff40ff93d60d7c52340db86a603fc1b58529086605343e080db10fa215435782b504ee175c4d941ab83be28e40d58a890eca2a2c42084d1150106ae0dc89f10a5e0dcc0ef8a390356297c4eb8355062a08bc5458767004e09cc114898f065a293407d8339029a243454041df83be07843b88a5e83c3077c18181b913e2077c4eb81e115160d641048127149907863b281df840e293413c81df151600140f0802b0d5e2a246508a8105ea25f44eb420783be2a2c54481e119422a040dc89f113ae130c578802d0f660b0c0c741e19512077c5458011004e1dd452f41df951206e44f883730a5e07840ef802c83c306e44f88767004e1dac52f80150a5e0dcc00285310a7e275c21e8595149a03dc1ef41df81fa16544eb41b9800a055c52f81ab8ed62a2c3ba8771004e00445444119925e433a031c0bf00c5030e50b80c30ee2281a061c00502ae279c08c802d142e1db4013801500aa030a08cc4c9142d045e3b5845e81d72984059c76b0ee22a5c0088a94812b3d8c00887ea802b) (ReplayFast.packedGroup 6 0x4411981ab075e021c04881410f6604cc3d2876b14c6298429584030ffe12040b24091841e274a043c01104e605bc028805d060a273c4f289d113b617e41a682d480c31784024802d0126021c0d3822b018a034c01f80510c6e0182043c0910c02021a049c381002200b4024815903ba08ac04940918022012404881dd01a608ac0168093018b130c53140938ed6036a048c29d0d5e010401681590bc200440248273007e017431b85f900c21e9452d81eb13fd01864e481eb13a1010602480a90022010404981dd01a608ac06289e514da296c550836705f2130c304802d049a01741d6819b02f2024414087d102a6018488040c58082024c3b581dd034e06ac024822b01a6052452489d314c60d4c3fd87b30f7a2224414888703e2031431b864105fa099450f40c58a56100c1b68049037e13f4054876308821b9c20a8c2b0539024e2f0801100920564139824f007e01440b7809300ba18dc4f289d1139e197c0f585f90f8200b443e83af07c6276a020c01102be01040ab8011009200b40d5845f02b20ebc062850d065209cc028816f00ba273c4ed83050595055e0dc80d302ae117a020c15f0bc2004402481ab08be01040698156808305640d58041007e17ec062415f8466069c0af808783ba05641398245070e0e2c04341578ed6055a140c5e10092166417e42778ee209aa13aca490ed6296a135c1ab02af055c503425583c212d2121ca6d0c0a281a11fca630ed62a8210dc5e30e8a437404b41dba476076a107c76b13c903ae20a837081670a7c05980eb03e327cc0698a6083a3130c01640b38166071a0c6c20f04bd03ae0e380eb13b207440ca818d06b2181c3d987bf124a049c7af41d1803a2a5a075c0eb038f009c0e8821b13e607c40e3844506e627642878089005a130c69e8a8d108228ea10dc1c7088a086a0f8c1d1038e11140f88b070437077410441f183a2071c2228149032a1d3c14a8bed0eda130c5f7850302b107461ce81aa838f06ac1ce8027152e27643bf826b00a2103a082c1dd02a9039605c80e50bfe04120cbc02700a206ac2fe89e481cb0f8414480e507c9061613a8253030500f60c2823f007a362a0c2cc39056630ba0b9c405080e00dc1db8028823f014413b40ff81fe009a07bc541022a0a04692403993c6007455a4031806200e43e5818481370e6c05c82550209012e02581f0812727fc00e89c880970f9c08f804b0366086c0cb404b81ee026c69a81e10b520adc7df9169023e05cc22286830d1e0f64208809300964224008832302aa071a049c11f1a6a129402c803d0ec23952025c11f048606ac04990b7002e34d40f08fbf22d20ea402584b709f61b9c200840b03a21cdc37e848f14a22a3451383690c8214ac4164243807a30fa0e8c1ab0126090c074812107d20abc15481d08487154c2b18a9f0db61c9c21d4173852a34d207bc09b046634d204dd0b7001a005c69a81e10b520adc7df9169023e03dc0df841108c605cc2168243004e0c7c06980a101361d9c10e4243801a005c05d80a083ff009c028876713c907d601381f516b60c7a0fac77514c5065e01e8e4c823f047c80f8fbf1ef6048c71b417383c207ec20285dd006d047e11f8e368107430402c40078486001c04183c32051020e14682b32031001e1218007047e00f4810400784860f5413f8243042201ac14791cb0106433c0228291059a04ac16381c9023e0bb402c82b5032e001c04481f503fe20640b9419787b61a4c0cb42b58852074c90a8197856a009a08fc27f048601ac86782cd023e0b4c253812b058e0724041800f03c217e4164800305a21d240ca84fb037e107c0cb42d39f0e0acc7bf42d1848601ac86782cd02560b1c14782d0858f090c16382b320190b4610882b9062e0f943b5839a859b3d541598f488593090c13f828f0556084454f82bd86321d12148cedf05663b4a121c2431e0e0af41488242857b090c69a82430b523efc1ad8e1f023e0af47084291807a048c7df8f7e8487090c164829107710b26724803d2031090e0e782c704864024092812b1f0248447a642c7a00a04940958f7f24223d22162c46f01a904a64978128857b24bc85742b9855608440ba82f0856b0af415a82b880370eac7df801a83470a2c7df86650346048c01e8f7c8587148c3328578857b0af415a8ff4857b0ad43329032857319d432e8ff8856b196433786691fed0ac62a885dd01ed0ab60d984fa854b19bc33281f1214209c2145c66504e30a2c12183ea84a30944138418383063fb401e8e2a83eb0aac108845703ea2cfa109c21306460baa14fc2ad03550a3e0f081df0921017e02f841285170fac01e8e4484ff0a6c016425184a2090c8004251875209441474271a00e0acc7fe423d84e208f413f4271851609c410d901285170a2c80d42998532090c1598f4a85333d141468f42852b07840df428f851a3ff2145c243204909fe14682b3202109de17489c884d706ac013844b14c101560f0805483b7075c0ed8269074501560c781be800b0154002416f82de001204ac09500090986130800484bf422c00242579aa20012124c3a50009091e1c28004848b0cc40024147828e0012120c31d000903a60748004811f023c002417182e2001211dc3b5000908ce1198004846b0a9400240a981520012048c091000908ae1cb80048113)))) (q (q (ReplayFast.packedGroup 6 0x3490a804b009a060c04d80270262048c17f404d863206f40268421001e08440fa405d801e0c6400d81850097003c231831901760c7a00cc1e1001e118c0c7831902b21b5c049801b0e721be418090af009620c400c800d083e05cc1bf858f02fa0612025c4ab02b20ccc418404788c6067a00dc5e30632009c13f81e1008e006c231404784120c7a00dc1cb039e0c6432a81e10036011c860828b0b5202440bf851d04a5011e337804a8037078439d83ab1f7e42dc25b800d00360c5c078402583c208d432a8025023203bc023892f00ee08a401783770b3a031c067813d078e37e485782a4804b063c0f081bf046a053400f805d004a241c1ba86fd02921d1202ec1e1046a053421b80110caa19bc332814320d241d402e41439c46033c043405d831e10b402e8405019e0e640a18416829b19542bc82c30cde41a483a804a82930e441ac82290366069400782b101a606ec2e8827f0922489464c86e30e861bf4483839106b2034c0078437082e0516067811a82830ccc0fb4029810201fc014413988060bea097c2c5028d03d62d281e48143130c264817501e9011e0238d1d014104a6350800f1e4a4744348411b838204ac0928ee2821b0a3c1288181125e043208bc1bb035a0d9415e86fd108904360958298811700b408d808a80ab07e402a410b8216009a01fc00f007d017e1fb805e81f31d9c22f40df8b120bca06dc0cf078e0f32067c3bb0439022e045870f0992033c0ef815a819f003c14a802c812b0c84104408b952a01ee03e8041001e07841d78233016601ec049808b033e48944418551097a0512045c00f216e3c1c7df812880f70104007807a80fb0104007822d00f7178c11e402f925e00ba024c22f01dd011606981148087034c8a88fbf21e204540f081a7002f09ec138401586ea41044c74011865e089a007c011002a012400781dd002e0a6c01685cd0432048403e91b6802f178c00740118092003c15582110bc62a7a007c01501a6012400b8011001e00de108823e801f06cc01b846f091e005400b8037084a034c02481d302720774007807b0366010c008831708de1afc3678739072632ec0bc921502a2054c14190af0116142402280df0d26000455d4045802a034c0e98049001e06ac03d824d0d1a09bc02582430ed6291c22f816913c9010e237910b0e8a1d1c37c842b0b16487c10d8453028e076c11d4037809209fa00bc01501a60124007807b03ba025c00b803705460a84065815510820df418d81b0806f005c024800f00f6025c8b4801501a6048411d80cb00fa078c1608c7a802f0124007807b012e45a400a80d303a605340d981dd0272010c06581e3006e01d408790af0aba154400b812f06ba1a3418d8430806f0054069804903a6003c0a6807b012e06cc0ee81390086032c01b9169096e11d400b835d0abe03bc18d8070802f0124007801501a601ec0d98097019645a4844875904c21a348f682a7002d00de0d9801503ba04e402484ab077a0c042d981770646055200bc45903b1003e0e98049001e1a3c3468273002e15bc0e4826f012a00dc067825f01b601141e240dba44a467c14791ec806f02540248037233e0a3c15c40378092074c2b78036812b01240e9856f00221d14441803783a6012406d40178092003c0e982ab006e005c04a826f08bd00de0e9800f04e61dac00b826f04d5005e007804903a61a3c16b80f8801f005c007809703a601240a082ab002e003c2f18037014e1fac1e5403783c6178c0654017801e05040e980490ade005c01b868908a100de02481d30ade0a6c016828f01c608dc0f1801503ba0b841c18251038606dc10b867f0c1e0ae464c85bf006d038e1088a62802f050400780170092074c2b7829b005a0a3c15c85e301b70f1408b826a802f012400b404583a6043200bc01105560a6c108802d051e2a7a007c1b303a6012400b856f1e0e48948cf828f09960f6c0228693001e0c8c19781f301c5003e024919f002a07740e984cb001e48942ad840b027215bc0228f0707b61a4c06d84fb094e0a3c8b481550ad6084c071c0e31575043613b809481c7004402482ab04222a7a06dc1d30e920cac19e81f31575005e0d9801503ba04e40e9804901b648fc34490b91f7e3e3c69a85a9002e05542a1832f0666038c255840b0ac6178c38240e3a3be12dc2fb847505b9036e024916903660054071829b005a036c0038149021a48543b083d281b7005409c81d3009216cc25590af01b6005c8eb869282930a6c01682110556077425b8cbb08ea2a7c008873f03aa12f4670414181a6005207ccdf1056637aa071cc3b056630c206dc1d30092485400b875e818b3074061402fa136095200ac1d30092056400a89c9005e0aac4fe40938aba0cdc0fd40919f7e07ec15d407980f2080458640879dda04ac786406186e6183404e405d9e1604ac77540418082178402483110e8a308c37d843480830044024804100c208cc14a83af09fa021c04985f900ba02440088275049a0ebc00880c514da2a841b1818a818b093411981ab06a603e430287b5101203141378a06818b0d8c41a409380c208cc02483af052a13f404380110122024c071823e81270124030829509fa0104008823303560ebc043809102821ecc099809315422a5c29584030ffe11fc0b240938092018414a84fd0082) (ReplayFast.packedGroup 6 0x9600380130e8a007c37c801701a6001411a8041014e113c1f782050289007e0038005046a004c00b80710102442c3a282db003e029c6209129020209b423d808d02820ab200fc007000a005c0698235003e0fbc063811f0235007e003801701a6004c0028235008200546248037007607a200bc00700261d143a38005046a0054077892f01da034c15785b7226a1c240eb826d01020f4406a8cd1000e05c40698049046a010400b802d212e009400f81aa804b034c08f401f8c62057405e845f088e3bca00bc007046a01040e38971019e00d473340138bce001600980050bc6005c08c80ef125e0d54069892904fe17442f190af002a426c09780c101b5005e009801f004a005401e8fbf04ce032400b40258026177400f801501a601140028141005e06cc02381ff004a34541f780c90085009600a8005003e004c01e80d3008a15e40ff8027004a068c1ab83ef01e9011e0038111089a052c1cc840508c500be003802e807b019c0698908803f001c002801f005f06fc0c781fe803f004c03881cd000a034c0a483770f3e0512002c01300561cdc2b4800700561af41048359032a0012009c74500f6007c01e8205002600ba01ec6f904fd00be00380150e8e01ec00f8359125207a402486c9045e034c0ca87490e8a00ec3178c4902ee17cc2268cc9005e0e241a0803d120e0c1419f402f8e8a1d1c6298b1f0956045c04b401f84fe007c023856f005e0f1401a83ef04da045c086402f8e8a007c44180468047442c3a38cc1052600d421f80e500a5007e13f801501a6442c3a287470046241c21b8883028e0f2401780cf07de007a017c0d30b3a0f2466085b7019d008e0118071005e129404b40238962025a00ac00700461bf43a2907d0432001c01186fd0e8a41f405285dd0e8600540da8cb10dc6024c64c4015800e008c37e874520fa02942ee85690e860dd407380150dc60e340ca80050411008e003802300a308d413f402380a201f40114051983a029a011cc1d01a6008c02880490c6200d40cb843e80933284024405181a6008c01b8ca1005a014426189da80a739dc0928e6e806f00b43188035042a01b407e8e6f02563a3201ac0f9004d008e01180590bce00d2011c007006e0164020805300460d0c1f9907d00ae167c09d80d7192203a402f8749032a0d640bb8fa480bf014c06480cf00bb09ec043403780b200dc033907d0bce425c1fa4037800e082402c823500820fdc01b80750aee425202cc37501ee106c02c805e806f044c0d580ad025a00da02cc00f01a6008c20d805300b2148c02b829b026d0166064805784ce066420b4035801600d402b874505c6075a02bc0570b0e16343a34057983a062201ac27d06ea09fc2f383ff012d008e0058221013e02aa006cbe104ce0a1a003c1e1005a0034011800709be13a42478448800f0c840078023000e049c1ac827300ee0c3401a80570baa01642b34007864207840ee85c9000d01662f2829a806b008c1908273001e078402c91d10252037c34b402383c201f2006c32103ba008c00684c313ea328407f400d80460c840d280270ece0174015800d0069008e0d2802703c2077428f80630eda2a544f189fd013a130c03087c10f8a2a7c37380f30f6a1e5424e80230272291409f81aa806b130c1908ca106b2009c26689db00c20a6c02886e70b9600d202ec32113ca0144261829b00ba042a031c0270eda12ea006c7390e7a003202ec32103ba13ac27481ed2132090408e8869044a02c478086bf224a083430a85070632033483e8c1d0e1101660f0848680470c841ba81e103ba064c1aa8307004611540d4839080af0664134837b03c207748d282e700a60b7a006c00d0e8900c60078208800f00b400384c900f1001e0188273022a1c1c1c78f790e66017402c80071f06015c5878c011aba02d202ec38f1ef21ccc1c4827304c6081c0318f8a800f07e40034059814e1fac74940578cda198c33980591f16096c7c340318e0e04540188f831eee0174206805700d2022c7c08d351a1a00fa034cf771f06015c32a838105b2179441b803f0fda01a410f825c80af009c33b86670ce23e1c0418f8a806304543838f77001e001c0188f870cea009a018c00f07da0fcc7c08e1f00ae04b47bc81c51ed6009c018866500b2096c7c5405d822a1c1c02e8f771f063e1c33b8027007e00b41c080b300d2087c12e910f10a6132416740699f0e159c06385af02cd017638381151f06071c7c185e501163e040fe806e809b296407d89fc8097003c34840379a2203ac6f983791c6d006e007867d033d003618c809506320034020831e801b006c006823d001a006c01b8319062e0a6c016828f001e012c3ba811907360a62025c29b005a0a3c08c80b9053100de006801b012d003613f81e106320034025828f041200da025c00d0036067a00cd16906460c9c26983dc801b0784007846301260c5c18c801b001a07241478883244a01ac1ed90cf0e7e154437180bb0032026c02582b300d1012e7a887611ea9006600c839b0eea02e200ccf3705663cea006c00f06320564188801b001a118403a84a70fa2054c90a90af0aa20064111831e80330c640f0800f08c6063c36b916901260c5c02e86e304961d24193860309f5003600d800f08c6078418c8159062e006439f82bf096e0d6c610805d030e)) (q (ReplayFast.packedGroup 5 0x8e0058199003a09a410185e5061a3074218401f800e0004068801d0042002c13485e5002a080c1e8801a802301ec050400b80f6002c00880ca801700742f282730016005c1d9801e8017001c00e82730406179401f80d300220004010807b008a002c1868077183a2d9c40d863508620d4419282e300e616c414280a30046009438987331d9100960038001008a3074186801d0bca09cc101807708620b8c5b380d3004201ec0088635007e16c40398325050a028c01c4023800e007401085e500f61fac18281608003001c000801d004201ec0078209005a008c13980a080470074000800f0bca005400b85af0869005e00e85e5001e0fd2000c007003a179403d800f00aa091c05484b7002e008c2aa86ff000209bc13486330b2e012a000c007001e007405484b700461aa437f829509ce139412483b3048e01542f2807b0406005400f8d0303de05641bf810507f2000467f80848047001c00e800f04920ecc05484b7048e179403d87050046007c10580ca804701ec00e82470045005e00e82470bca01ec00b802384e6032a00ec007034e001c007822b0022008c1088aa1003a276a011c007001e082403d80ca803f003c2b34019801e130200bc00f017d00560078696802702ec0194011800e00c2006c007001e003404c80c3008208ac1088a0e801b001c007800d008208ac10889da801b1dc43f540058632001c00a80051942034c0068011002608d44838007046a031c115800f019e003c064827b0845004e00380050456003c0094011800e0014115800f002208d4009cca103fd004613f800500221b4c237828f035e0952008c005024209fa006c0d3002a003485887d119aa004421b85b703410046003806507de001400a907d0bce167c13385b70d42050458f808f08cd0036003800503be0054008907d0b3e099c00686a10856314c17985eb0ca10046008800504ce2f8400c825704fd004600380050456003c0ef8015008a11bc008828f04ce0034629819d0c2500460028015008a05c411d4005802a001402080132216007c00b837704ce16dc008804f02f61f442a9814e802f001c0098745003e005400290dd0462010400b83fb01a61e8c08a813b0df2033c3a4819506b20e5200bc01f002e0014020801501a620cc064805c803f005c0698023018e007c08d4023800e00bc0128005002e01c404080130e8e08d4020837704ce16dc02791c10045007e003802f00261d1400f86f9000a005c038807f0102034c3a38041002a44d40678749032a07a41ac822f02ee016c2f98b1f01b203741c484f2805f004c3a2801f0df2005c069800500820fbc10280c70289) (q (ReplayFast.packedGroup 4 0x4e45038469075211b4102800903a2298a001c001004e001406980150eda000c4fe800d002200b2006c373001606ac28780051a7a130c0064011800a27f400581ab0112111454a81350026004200ac001004e00143b689e28023000400581ab004e278c0c880c28017002c007c001016d002e003805100aa0004007800b0022043c1d383be8023003c0ac800b800a002c54a8001000a034c4fe8027166e28bc1f880c4801f003c00a80e30002003c0088a4914c2009c31c831f045e088c51a802d04f2223a00ac0070469004600083bf001f0014069800b13fa296402689250f821ed43f78003017600ac06189e30d5e1584081800d948a210454f400b80020c0a001c001004e1d9c2134001803a17940078001001609a410180150bf2000c006801706fe05440b6801100aa0a54084801b014e138c11c80288023001c00e800b04d2003400c818d004216dc008802c802f002c00685b702b10036003801d000200842f2807b004600340ac811500aa091c31a8017096205ac01c400d800e0074011801f004201ec069825906360094006800700f6008c069831b04b2002c00e82690406008430e8296801b029c0d5830505ee003473b402580f6078c06540238016007413485e5002a0004007802302b20544087810702c602bc0f3802907f9) (ReplayFast.packedGroup 1 0x3001e29840008007001e000c1df831f045e28d44e9800b0356143c0708ccd0f6620a40998027080618e429581910ffe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34021 : (runProg 6 (evenMask 217) (s34021,get4 s34021 0) p34021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h44 h63 h64 h72 h76 h78 h80 h84 h98 h103 h108 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34021 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R Z7691 u98 98),(R u1 Z3 1)⟩,⟨Z1119,(R (R Z4799 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1871,(R Z5832 u103 103),Z1871,Z1871⟩,⟨Z2750,Z6744,Z2750,Z2750⟩⟩,⟨⟨(R u84 Z183 84),Z3876,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1292 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2144,Z6122,Z2144,Z2144⟩,⟨Z2870,Z6912,Z2870,Z2870⟩⟩,⟨⟨Z524,Z4316,Z524,Z524⟩,⟨Z1426,Z5272,Z1426,Z1426⟩,⟨(R u45 Z2331 45),Z6354,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3045,Z7087,Z3045,Z3045⟩⟩,⟨⟨(R u84 Z924 84),Z4564,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1606,Z5584,Z1606,Z1606⟩,⟨(R u49 Z2532 49),Z6524,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u64 Z3281 64),Z7368,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7757 u98 98),(R u65 Z29 65)⟩,⟨Z1154,(R (R Z4816 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1966,Z5974,Z1966,Z1966⟩,⟨Z2776,Z6798,Z2776,Z2776⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z3996 u8 8) u72 72),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1341,(R (R Z4887 u8 8) u72 72),Z1341,Z1341⟩,⟨(R u44 Z2199 44),Z6162,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u113 Z2921 113),Z6954,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z573 12),Z4374,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5436,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2384 45),Z6406,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3061,Z7182,Z3061,Z3061⟩⟩,⟨⟨(R u84 Z971 84),Z4654,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1734,Z5660,Z1734,Z1734⟩,⟨(R u49 Z2590 49),Z6578,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3357,(R Z7502 u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1195,(R (R Z4833 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1998,Z6014,Z1998,Z1998⟩,⟨(R u63 Z2807 63),Z6850,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4032 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1365,(R Z5116 u78 78),Z1365,Z1365⟩,⟨(R u44 Z2245 44),Z6210,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2976,Z6983,Z2976,Z2976⟩⟩,⟨⟨(R Z693 u16 16),Z4434,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1499 93),Z5492,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),Z6442,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3100 u128 128),Z7245,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u84 Z1028 84),Z4714,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1817 u103 103),Z5710,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2651 u20 20),Z6660,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3462,Z7531,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3821,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1228 84),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6066,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2847,Z6889,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z471 12),(R Z4180 u78 78),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1402,(R Z5175 u78 78),Z1402,Z1402⟩,⟨(R u109 Z2314 109),Z6258,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2996,Z7029,Z2996,Z2996⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4504,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨Z1553,Z5544,Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z6482,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z7309,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4764 u8 8) u72 72) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1833 44),Z5774,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2671,Z6713,Z2671,Z2671⟩,⟨Z3531,Z7625,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3615,Z7703,(R u1 Z11 1)⟩,⟨Z1134,(R (R Z4803 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u109 Z1917 109),Z5854,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2757,(R Z6754 u98 98),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z221 65),Z3880,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,(R (R Z4873 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2156,(R Z6130 u98 98),Z2156,Z2156⟩,⟨Z2878,Z6919,Z2878,Z2878⟩⟩,⟨⟨Z551,Z4334,Z551,Z551⟩,⟨(R u84 Z1441 84),Z5281,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2335 45),Z6366,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3049,Z7093,Z3049,Z3049⟩⟩,⟨⟨Z934,Z4580,Z934,Z934⟩,⟨(R u80 Z1640 80),Z5601,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2553 113),(R Z6538 u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3317,Z7390,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,Z7785,(R u65 Z34 65)⟩,⟨Z1161,(R (R Z4820 u8 8) u72 72),Z1161,Z1161⟩,⟨(R Z1973 u98 98),Z5984,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2780,Z6820,Z2780,Z2780⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4008 u8 8) u72 72),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1349,(R (R Z4892 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2231,Z6178,Z2231,Z2231⟩,⟨(R u113 Z2934 113),Z6962,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4383,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1487 93),Z5454,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),Z6414,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3065 64),(R Z7205 u98 98),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u84 Z1016 84),Z4664,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1765,Z5668,Z1765,Z1765⟩,⟨(R u113 Z2604 113),Z6586,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3382,Z7509,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1199,(R (R Z4838 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2032,Z6022,Z2032,Z2032⟩,⟨(R (R Z2834 u103 103) u127 127),Z6854,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4040 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1375,(R Z5138 u78 78),Z1375,Z1375⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6222,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z2983,Z6989,Z2983,Z2983⟩⟩,⟨⟨Z724,Z4454,Z724,Z724⟩,⟨(R u29 Z1505 29),Z5519,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2494 49),(R Z6454 u98 98),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7255 u98 98),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z1032 84),(R (R (R Z4751 u8 8) u72 72) u78 78),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1821,Z5714,Z1821,Z1821⟩,⟨Z2659,Z6668,Z2659,Z2659⟩,⟨Z3488,Z7541,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3837,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1234 84),(R (R Z4855 u8 8) u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨(R u64 Z2851 64),Z6895,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z505,Z4196,Z505,Z505⟩,⟨Z1409,Z5213,Z1409,Z1409⟩,⟨(R u109 Z2318 109),Z6270,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u63 Z3005 63),Z7045,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4516,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),Z5549,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2518 113),(R Z6494 u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z7314,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4770 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,Z5786,Z1837,Z1837⟩,⟨Z2675,Z6719,Z2675,Z2675⟩,⟨Z3545,(R Z7643 u98 98),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7733 u98 98),(R u65 Z21 65)⟩,⟨Z1140,(R (R Z4807 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1936,Z5954,Z1936,Z1936⟩,⟨Z2768,Z6762,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z239 65),Z3884,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1322,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1322,Z1322⟩,⟨(R (R Z2184 u98 98) u108 108),Z6138,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R Z2887 u128 128),Z6927,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z559 u76 76),Z4350,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u84 Z1448 84),Z5308,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2339 45),Z6378,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3053 64),(R Z7131 u98 98),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z958 u20 20),Z4604,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1654 u128 128),Z5611,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2575,(R Z6554 u98 98),Z2575,Z2575⟩,⟨Z3327,Z7490,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,Z7810,(R u1 Z38 1)⟩,⟨Z1170,(R (R Z4824 u8 8) u72 72),Z1170,Z1170⟩,⟨Z1983,(R Z5992 u98 98),Z1983,Z1983⟩,⟨Z2784,(R Z6839 u98 98),Z2784,Z2784⟩⟩,⟨⟨Z315,(R (R Z4013 u8 8) u72 72),Z315,Z315⟩,⟨Z1354,(R (R Z4898 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2235,Z6186,Z2235,Z2235⟩,⟨Z2958,(R Z6972 u98 98),Z2958,Z2958⟩⟩,⟨⟨Z618,(R Z4392 u103 103),Z618,Z618⟩,⟨(R u93 Z1491 93),Z5466,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),Z6426,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3070 64),Z7210,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u84 Z1020 84),Z4694,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1791,(R Z5685 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2614 113),Z6594,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3434,Z7514,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1205,(R (R Z4842 u8 8) u72 72),Z1205,Z1205⟩,⟨Z2044,Z6038,Z2044,Z2044⟩,⟨(R (R Z2838 u103 103) u127 127),Z6870,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4130 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,(R Z5152 u78 78),Z1383,Z1383⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6242,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z2987,(R Z6996 u98 98),Z2987,Z2987⟩⟩,⟨⟨(R u80 Z755 80),Z4476,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1509 29),Z5526,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),Z6462,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3169 64),Z7279,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u84 Z1036 84),(R (R (R Z4756 u8 8) u72 72) u78 78),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1825,Z5745,Z1825,Z1825⟩,⟨(R u84 Z2663 84),Z6680,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3496,Z7553,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1242,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1242,Z1242⟩,⟨(R u109 Z2115 109),Z6090,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2856,Z6903,Z2856,Z2856⟩⟩,⟨⟨(R Z509 u76 76),Z4218,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1413,Z5225,Z1413,Z1413⟩,⟨(R u109 Z2322 109),Z6278,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u63 Z3018 63),Z7057,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z905 u20 20),Z4540,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5559 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2523 49),Z6502,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u64 (R u63 Z3271 63) 64),Z7332,(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨Z1096,(R (R Z4775 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1854,(R Z5794 u103 103),Z1854,Z1854⟩,⟨(R u113 Z2713 113),Z6725,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3566,Z7661,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R Z7739 u98 98),(R u65 Z25 65)⟩,⟨Z1145,(R (R Z4811 u8 8) u72 72),Z1145,Z1145⟩,⟨Z1946,Z5962,Z1946,Z1946⟩,⟨Z2772,Z6770,Z2772,Z2772⟩⟩,⟨⟨Z267,(R (R Z3982 u8 8) u72 72),Z267,Z267⟩,⟨Z1329,(R (R Z4883 u8 8) u72 72),Z1329,Z1329⟩,⟨(R (R Z2188 u98 98) u108 108),Z6154,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R Z2892 u128 128),(R Z6949 u98 98),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z563 u76 76),Z4360,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u84 Z1457 84),Z5428,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2360 109),Z6392,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3057 64),Z7165,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u84 Z967 84),Z4616,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5635,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6562 u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3339,Z7495,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,Z7844,(R u1 Z42 1)⟩,⟨Z1181,(R (R Z4829 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1990,Z6006,Z1990,Z1990⟩,⟨(R u63 Z2795 63),(R Z6844 u98 98),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z323 u8 8),(R (R (R Z4020 u8 8) u72 72) u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1358,(R Z5092 u78 78),Z1358,Z1358⟩,⟨(R Z2239 u108 108),(R Z6194 u98 98),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2967,Z6977,Z2967,Z2967⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4410,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5482 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6434,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3082,Z7230,Z3082,Z3082⟩⟩,⟨⟨(R u84 Z1024 84),Z4702,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1812 u103 103),Z5695,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2626,Z6614,Z2626,Z2626⟩,⟨Z3455,(R Z7522 u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3800,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1223 u20 20),(R (R Z4846 u8 8) u72 72),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2067,Z6054,Z2067,Z2067⟩,⟨(R u64 Z2842 64),Z6876,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z455,(R Z4142 u78 78),Z455,Z455⟩,⟨Z1394,(R Z5162 u78 78),Z1394,Z1394⟩,⟨(R u44 Z2263 44),Z6250,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2991,Z7011,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4494,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1530 93),Z5532,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2510 113),Z6474,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3206 u128 128),Z7285,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u84 Z1040 84),(R (R (R (R Z4760 u8 8) u72 72) u78 78) u103 103),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u44 Z1829 44),(R Z5766 u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u84 Z2667 84),Z6692,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3503,Z7567,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨(R u29 Z1255 29),(R (R Z4864 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),Z6108,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2860 64),(R Z6907 u98 98),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u12 Z513 12),Z4242,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u12 Z1419 12),Z5255,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2326 109),Z6286,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3033,Z7083,Z3033,Z3033⟩⟩,⟨⟨(R u84 Z920 84),Z4548,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1582 93),Z5569,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2527 49),Z6514,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u64 Z3275 64),Z7351,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z1110,(R (R Z4779 u8 8) u72 72),Z1110,Z1110⟩,⟨(R Z1867 u98 98),Z5812,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2734,Z6736,Z2734,Z2734⟩,⟨Z3578,Z7678,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R Z7692 u98 98),(R u1 Z4 1)⟩,⟨Z1124,(R (R Z4800 u8 8) u72 72),Z1124,Z1124⟩,⟨(R u45 Z1873 45),Z5847,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2753,Z6748,Z2753,Z2753⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3877,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1293 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2147 44),Z6124,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2872,Z6913,Z2872,Z2872⟩⟩,⟨⟨Z528,Z4318,Z528,Z528⟩,⟨(R u12 Z1429 12),Z5273,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2332 45),Z6358,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3046 u127 127),Z7089,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u84 Z925 84),Z4568,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u64 Z1624 64),Z5587,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2549 113),Z6528,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u64 Z3282 64),Z7375,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R Z7761 u98 98),(R u65 Z30 65)⟩,⟨Z1155,(R (R Z4817 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1970,Z5978,Z1970,Z1970⟩,⟨Z2777,Z6809,Z2777,Z2777⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z3998 u8 8) u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1345,(R (R Z4889 u8 8) u72 72),Z1345,Z1345⟩,⟨Z2209,Z6164,Z2209,Z2209⟩,⟨(R u113 Z2927 113),Z6956,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4380,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1484 93),Z5439,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6408,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R u44 Z3062 44),Z7202,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u84 Z972 84),Z4656,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1735,Z5665,Z1735,Z1735⟩,⟨(R u49 Z2591 49),Z6580,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3359,Z7503,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1196,(R (R Z4834 u8 8) u72 72),Z1196,Z1196⟩,⟨Z2001,Z6016,Z2001,Z2001⟩,⟨Z2810,Z6851,Z2810,Z2810⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4034 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1368,(R Z5117 u78 78),Z1368,Z1368⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6212,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2978,Z6984,Z2978,Z2978⟩⟩,⟨⟨(R Z694 u16 16),Z4436,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1501 29),Z5503,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2491 49),Z6444,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7248 u98 98),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z1029 84),Z4716,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1818,Z5711,Z1818,Z1818⟩,⟨(R Z2652 u20 20),Z6662,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3463,Z7533,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1229,(R (R Z4852 u8 8) u72 72),Z1229,Z1229⟩,⟨(R (R Z2079 u72 72) u103 103),Z6068,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u64 Z2848 64),Z6890,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4182 u78 78),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1406,(R Z5176 u78 78),Z1406,Z1406⟩,⟨(R u109 Z2315 109),Z6260,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2997,Z7037,Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4506,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),Z5545,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z6484,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7310 u98 98),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4765 u8 8) u72 72) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z5777,Z1834,Z1834⟩,⟨(R u84 Z2672 84),Z6714,(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3536,(R Z7633 u98 98),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,Z7707,(R u1 Z18 1)⟩,⟨Z1135,(R (R Z4804 u8 8) u72 72),Z1135,Z1135⟩,⟨(R Z1920 u103 103),Z5864,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2762,Z6756,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1309,(R (R Z4874 u8 8) u72 72),Z1309,Z1309⟩,⟨Z2172,(R Z6132 u98 98),Z2172,Z2172⟩,⟨Z2879,Z6920,Z2879,Z2879⟩⟩,⟨⟨Z555,Z4336,Z555,Z555⟩,⟨Z1443,Z5283,Z1443,Z1443⟩,⟨(R u45 Z2336 45),Z6368,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3050 u127 127),Z7123,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z936,Z4584,Z936,Z936⟩,⟨(R u80 Z1644 80),Z5605,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2555 113),(R Z6546 u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3319,Z7393,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3682,Z7789,Z35⟩,⟨Z1165,(R (R Z4821 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1974,Z5986,Z1974,Z1974⟩,⟨Z2781,Z6823,Z2781,Z2781⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z4009 u8 8) u72 72),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1350,(R (R Z4894 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2232,Z6180,Z2232,Z2232⟩,⟨(R u113 Z2939 113),Z6965,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4384,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u93 Z1488 93),Z5460,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6416,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R u44 Z3066 44),Z7206,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u84 Z1017 84),Z4666,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1770,Z5669,Z1770,Z1770⟩,⟨(R u113 Z2605 113),Z6588,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3384,Z7510,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1200,(R (R Z4839 u8 8) u72 72),Z1200,Z1200⟩,⟨Z2033,Z6024,Z2033,Z2033⟩,⟨(R Z2835 u127 127),Z6857,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4042 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1380,(R Z5141 u78 78),Z1380,Z1380⟩,⟨(R u44 Z2253 44),Z6224,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2984,Z6990,Z2984,Z2984⟩⟩,⟨⟨(R Z745 u16 16),Z4458,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1506 29),Z5521,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2496 49),(R Z6456 u98 98),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7259,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z1033 84),(R (R (R Z4753 u8 8) u72 72) u78 78),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1822,Z5715,Z1822,Z1822⟩,⟨Z2660,Z6674,Z2660,Z2660⟩,⟨Z3489,Z7542,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3843,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1236,(R (R Z4856 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u45 Z2084 45),Z6081,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2853,Z6896,Z2853,Z2853⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4198,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1410,Z5216,Z1410,Z1410⟩,⟨(R u109 Z2319 109),Z6272,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u63 Z3006 63),Z7048,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4528,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),Z5555,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2519 113),(R Z6496 u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z7318,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z4771 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1838 44),(R Z5789 u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2681,(R Z6721 u98 98),Z2681,Z2681⟩,⟨Z3547,(R Z7644 u98 98),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7735 u98 98),(R u65 Z22 65)⟩,⟨Z1142,(R (R Z4808 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1937,Z5956,Z1937,Z1937⟩,⟨Z2769,Z6766,Z2769,Z2769⟩⟩,⟨⟨Z244,Z3885,Z244,Z244⟩,⟨Z1323,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1323,Z1323⟩,⟨(R Z2185 u108 108),Z6146,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2888 u128 128),Z6930,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z560 u76 76),Z4354,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u84 Z1450 84),Z5419,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2356 109),Z6382,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3054,(R Z7133 u98 98),Z3054,Z3054⟩⟩,⟨⟨(R Z959 u20 20),Z4608,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5613,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6556 u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3328,(R Z7491 u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,Z7833,(R u1 Z39 1)⟩,⟨Z1172,(R (R Z4826 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1984,Z5994,Z1984,Z1984⟩,⟨Z2785,(R Z6840 u98 98),Z2785,Z2785⟩⟩,⟨⟨Z320,(R (R Z4014 u8 8) u72 72),Z320,Z320⟩,⟨Z1355,(R (R Z4899 u8 8) u72 72),Z1355,Z1355⟩,⟨(R Z2236 u108 108),Z6188,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2959,Z6973,Z2959,Z2959⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4394,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),Z5474,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),Z6428,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z7213,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R u84 Z1021 84),Z4696,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1799,Z5690,Z1799,Z1799⟩,⟨(R u113 Z2615 113),Z6606,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3451,Z7516,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3795,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1210,(R (R Z4843 u8 8) u72 72),Z1210,Z1210⟩,⟨(R Z2053 u8 8),Z6046,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6872,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4134 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1384,(R Z5153 u78 78),Z1384,Z1384⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6244,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z2988,(R Z6999 u98 98),Z2988,Z2988⟩⟩,⟨⟨(R u80 Z756 80),Z4478,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1510 29),Z5528,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2507 113),Z6464,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3183 u61 61),Z7280,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u84 Z1037 84),(R (R (R Z4757 u8 8) u72 72) u78 78),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u44 Z1826 44),Z5754,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u84 Z2664 84),Z6681,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3498,Z7554,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3855,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1245 84),(R (R Z4861 u8 8) u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u109 Z2116 109),Z6094,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2857 64),Z6904,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4226,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1414,(R Z5227 u103 103),Z1414,Z1414⟩,⟨(R u109 Z2323 109),Z6280,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3023,Z7063,Z3023,Z3023⟩⟩,⟨⟨(R Z906 u20 20),Z4542,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5560 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2524 49),Z6504,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z7337,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨Z1101,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1101,Z1101⟩,⟨Z1863,Z5798,Z1863,Z1863⟩,⟨(R u113 Z2714 113),Z6726,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3572,Z7662,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R Z7742 u98 98),(R u65 Z26 65)⟩,⟨Z1146,(R (R Z4813 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1948,Z5964,Z1948,Z1948⟩,⟨Z2773,Z6771,Z2773,Z2773⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z3990 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1330,(R (R Z4884 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2189,Z6156,Z2189,Z2189⟩,⟨Z2893,Z6950,Z2893,Z2893⟩⟩,⟨⟨Z564,Z4362,Z564,Z564⟩,⟨(R Z1462 u76 76),Z5429,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2361 109),Z6394,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z7176,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R u84 Z968 84),(R Z4640 u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5636,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),(R Z6564 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3351,Z7497,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,Z7846,(R u1 Z43 1)⟩,⟨Z1184,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1184,Z1184⟩,⟨Z1994,Z6008,Z1994,Z1994⟩,⟨(R u63 Z2796 63),(R Z6845 u98 98),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4022 u8 8) u72 72),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1359,(R Z5093 u78 78),Z1359,Z1359⟩,⟨(R Z2240 u108 108),Z6198,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2970,Z6979,Z2970,Z2970⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4414,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),(R Z5486 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2470 80),Z6436,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3087,Z7232,Z3087,Z3087⟩⟩,⟨⟨(R u84 Z1025 84),Z4704,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1813 u103 103),Z5703,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2628,Z6654,Z2628,Z2628⟩,⟨Z3456,(R Z7523 u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4847 u8 8) u72 72),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2068,Z6058,Z2068,Z2068⟩,⟨Z2844,Z6884,Z2844,Z2844⟩⟩,⟨⟨Z459,(R Z4162 u78 78),Z459,Z459⟩,⟨Z1395,(R Z5163 u78 78),Z1395,Z1395⟩,⟨(R u45 Z2297 45),Z6252,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2993,Z7012,Z2993,Z2993⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4498,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1531 93),Z5538,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),Z6476,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3207 u128 128),Z7290,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u84 Z1041 84),(R (R (R Z4761 u8 8) u72 72) u78 78),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1830,Z5770,Z1830,Z1830⟩,⟨Z2668,Z6694,Z2668,Z2668⟩,⟨Z3505,(R Z7588 u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R u29 Z1261 29),(R (R Z4865 u8 8) u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2133,Z6114,Z2133,Z2133⟩,⟨Z2863,Z6908,Z2863,Z2863⟩⟩,⟨⟨(R u12 Z518 12),Z4246,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1420,Z5258,Z1420,Z1420⟩,⟨(R u109 Z2328 109),Z6288,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3034,Z7084,Z3034,Z3034⟩⟩,⟨⟨(R u84 Z921 84),Z4553,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1590 93),Z5573,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),Z6516,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u64 Z3276 64),(R Z7357 u98 98),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z1111,(R (R Z4780 u8 8) u72 72),Z1111,Z1111⟩,⟨(R (R Z1868 u98 98) u108 108),Z5814,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2744,(R Z6738 u98 98),Z2744,Z2744⟩,⟨Z3589,Z7680,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R Z7695 u98 98),(R u1 Z6 1)⟩,⟨Z1128,(R (R Z4801 u8 8) u72 72),Z1128,Z1128⟩,⟨(R u109 Z1905 109),Z5848,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,Z6752,Z2754,Z2754⟩⟩,⟨⟨Z194,Z3878,Z194,Z194⟩,⟨(R u93 Z1299 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2150 44),Z6126,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2873,Z6915,Z2873,Z2873⟩⟩,⟨⟨Z531,Z4322,Z531,Z531⟩,⟨(R u12 Z1432 12),Z5275,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2333 45),Z6360,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3047 u127 127),Z7091,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z926,Z4574,Z926,Z926⟩,⟨(R Z1627 u16 16),Z5595,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2550 113),(R Z6534 u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u64 Z3283 64),Z7384,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,Z7770,(R u65 Z31 65)⟩,⟨Z1158,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1158,Z1158⟩,⟨(R Z1971 u98 98),Z5980,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2778,Z6818,Z2778,Z2778⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4002 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1347,(R (R Z4890 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2229,Z6170,Z2229,Z2229⟩,⟨(R u113 Z2928 113),Z6957,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4381,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1485 93),Z5441,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2393 45),(R Z6410 u98 98),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3063 64),Z7203,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z980,Z4660,Z980,Z980⟩,⟨Z1736,Z5666,Z1736,Z1736⟩,⟨(R u113 Z2602 113),Z6582,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3373,Z7504,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1197,(R (R Z4835 u8 8) u72 72),Z1197,Z1197⟩,⟨Z2030,Z6018,Z2030,Z2030⟩,⟨Z2817,Z6852,Z2817,Z2817⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4036 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1369,(R Z5125 u78 78),Z1369,Z1369⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6214,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2979,Z6986,Z2979,Z2979⟩⟩,⟨⟨(R Z695 u16 16),Z4442,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1502 29),Z5504,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2492 49),Z6450,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z7251 u98 98),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z1030 84),Z4722,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1819,Z5712,Z1819,Z1819⟩,⟨(R Z2653 u20 20),Z6664,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3464,Z7535,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1231,(R (R Z4853 u8 8) u72 72),Z1231,Z1231⟩,⟨(R (R Z2080 u72 72) u103 103),Z6070,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u64 Z2849 64),Z6892,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4184 u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1407,(R Z5187 u78 78),Z1407,Z1407⟩,⟨(R u109 Z2316 109),Z6262,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2998,Z7039,Z2998,Z2998⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4508,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5547,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z6486,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z7311,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z4766 u8 8) u72 72) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1835 44),Z5780,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u84 Z2673 84),Z6715,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3540,Z7634,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7721,(R u65 Z19 65)⟩,⟨Z1137,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1137,Z1137⟩,⟨Z1924,Z5869,Z1924,Z1924⟩,⟨Z2763,Z6758,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z227 65),Z3882,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1316,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1316,Z1316⟩,⟨Z2181,Z6134,Z2181,Z2181⟩,⟨Z2882,Z6921,Z2882,Z2882⟩⟩,⟨⟨Z556,(R Z4338 u103 103),Z556,Z556⟩,⟨(R u84 Z1444 84),Z5300,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2337 45),Z6370,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3051 u127 127),Z7124,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z953,Z4594,Z953,Z953⟩,⟨(R u80 Z1646 80),Z5608,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2557 113),(R Z6548 u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3320,Z7395,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,Z7803,(R u1 Z36 1)⟩,⟨Z1166,(R (R Z4822 u8 8) u72 72),Z1166,Z1166⟩,⟨(R Z1975 u98 98),Z5988,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2782,Z6830,Z2782,Z2782⟩⟩,⟨⟨Z300,(R (R Z4010 u8 8) u72 72),Z300,Z300⟩,⟨Z1352,(R (R Z4895 u8 8) u72 72),Z1352,Z1352⟩,⟨Z2233,Z6182,Z2233,Z2233⟩,⟨Z2942,Z6966,Z2942,Z2942⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4386,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u93 Z1489 93),Z5464,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2397 45),Z6418,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3067,Z7207,Z3067,Z3067⟩⟩,⟨⟨(R u84 Z1018 84),Z4682,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1788,Z5670,Z1788,Z1788⟩,⟨(R u113 Z2612 113),Z6590,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3385,(R Z7512 u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3774,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1201,(R (R Z4840 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2038,Z6030,Z2038,Z2038⟩,⟨(R Z2836 u103 103),Z6858,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z406,(R (R Z4044 u8 8) u72 72),Z406,Z406⟩,⟨Z1381,(R Z5148 u78 78),Z1381,Z1381⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6226,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z2985,(R Z6992 u98 98),Z2985,Z2985⟩⟩,⟨⟨(R Z747 u16 16),Z4462,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1507 29),Z5522,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),Z6458,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7263,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z1034 84),(R (R (R Z4754 u8 8) u72 72) u78 78),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u44 Z1823 44),Z5735,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u84 Z2661 84),Z6676,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3491,Z7543,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3847,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1238 84),(R (R Z4857 u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u45 Z2095 45),Z6082,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u64 Z2854 64),Z6897,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4202,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1411,Z5218,Z1411,Z1411⟩,⟨(R u109 Z2320 109),Z6274,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3009,Z7049,Z3009,Z3009⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4534,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5556,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2521 113),Z6498,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u64 (R u63 Z3269 63) 64),Z7323,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨Z1091,(R (R Z4772 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1850,(R Z5790 u103 103),Z1850,Z1850⟩,⟨(R u49 Z2682 49),Z6722,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3551,(R Z7646 u98 98),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R Z7736 u98 98),(R u65 Z23 65)⟩,⟨Z1143,(R (R Z4809 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1940,Z5958,Z1940,Z1940⟩,⟨Z2770,Z6767,Z2770,Z2770⟩⟩,⟨⟨Z247,Z3886,Z247,Z247⟩,⟨Z1327,(R (R (R Z4880 u8 8) u72 72) u103 103),Z1327,Z1327⟩,⟨(R (R Z2186 u98 98) u108 108),Z6148,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R Z2890 u128 128),Z6946,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z561 u76 76),Z4356,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1452,Z5422,Z1452,Z1452⟩,⟨(R u109 Z2357 109),Z6386,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u44 Z3055 44),Z7139,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R Z960 u20 20),Z4610,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5615,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),(R Z6558 u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3335,Z7492,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3694,Z7835,(R u1 Z40 1)⟩,⟨Z1174,(R (R Z4827 u8 8) u72 72),Z1174,Z1174⟩,⟨Z1987,Z5996,Z1987,Z1987⟩,⟨Z2786,(R Z6842 u98 98),Z2786,Z2786⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4016 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1356,(R (R Z4901 u8 8) u72 72),Z1356,Z1356⟩,⟨(R Z2237 u108 108),Z6190,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2962,Z6974,Z2962,Z2962⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4402,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),Z5478,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),Z6430,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u44 Z3072 44),Z7227,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u84 Z1022 84),Z4698,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1800,Z5691,Z1800,Z1800⟩,⟨(R u113 Z2616 113),Z6608,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3452,Z7519,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3797,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1216,(R (R Z4844 u8 8) u72 72),Z1216,Z1216⟩,⟨(R Z2055 u8 8),Z6050,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2840,Z6874,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z441 65),(R Z4136 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1385,(R Z5155 u78 78),Z1385,Z1385⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6246,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z2989,Z7003,Z2989,Z2989⟩⟩,⟨⟨Z776,Z4486,Z776,Z776⟩,⟨(R u93 Z1527 93),Z5529,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),Z6470,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3202,Z7281,Z3202,Z3202⟩⟩,⟨⟨(R u84 Z1038 84),(R (R (R Z4758 u8 8) u72 72) u78 78),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u44 Z1827 44),(R Z5761 u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2665,Z6682,Z2665,Z2665⟩,⟨Z3500,Z7555,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3857,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1251 u72 72),(R (R Z4862 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 Z2121 109),Z6102,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2858 64),Z6905,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4230,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u12 Z1416 12),Z5237,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2324 109),Z6282,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3028,Z7066,Z3028,Z3028⟩⟩,⟨⟨(R Z907 u20 20),Z4544,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1580 93),(R Z5563 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),Z6510,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z7339,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨Z1107,(R (R Z4777 u8 8) u72 72),Z1107,Z1107⟩,⟨(R (R Z1865 u98 98) u108 108),Z5799,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u113 Z2719 113),Z6727,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3574,Z7673,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R Z7743 u98 98),(R u65 Z27 65)⟩,⟨Z1147,(R (R Z4814 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1949,Z5966,Z1949,Z1949⟩,⟨Z2774,Z6775,Z2774,Z2774⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z3992 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1336,(R (R Z4885 u8 8) u72 72),Z1336,Z1336⟩,⟨(R u44 Z2197 44),Z6158,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u49 Z2895 49),Z6951,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z567 12),Z4364,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1473 29),Z5433,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2363 109),Z6402,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3059 64),Z7177,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u84 Z969 84),(R Z4642 u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1723,Z5648,Z1723,Z1723⟩,⟨(R u49 Z2588 49),Z6570,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3352,Z7498,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1186,(R (R Z4831 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1995,Z6010,Z1995,Z1995⟩,⟨Z2797,(R Z6846 u98 98),Z2797,Z2797⟩⟩,⟨⟨Z340,(R (R Z4026 u8 8) u72 72),Z340,Z340⟩,⟨Z1360,(R Z5112 u78 78),Z1360,Z1360⟩,⟨Z2241,Z6200,Z2241,Z2241⟩,⟨Z2973,Z6980,Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4416,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z5490,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2476 80),Z6438,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3093,Z7243,Z3093,Z3093⟩⟩,⟨⟨(R u84 Z1026 84),Z4710,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1814 u103 103),Z5708,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2649,Z6656,Z2649,Z2649⟩,⟨Z3458,(R Z7525 u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3816,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z4849 u8 8) u72 72),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2070,(R Z6062 u98 98),Z2070,Z2070⟩,⟨(R u64 Z2845 64),Z6885,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z465,(R Z4170 u78 78),Z465,Z465⟩,⟨Z1396,(R (R Z5170 u78 78) u103 103),Z1396,Z1396⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6254 u98 98),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z2994,Z7022,Z2994,Z2994⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4500,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1533 93),Z5542,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),Z6478,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3208 u128 128),Z7307,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1042,(R (R (R Z4762 u8 8) u72 72) u78 78),Z1042,Z1042⟩,⟨Z1831,Z5771,Z1831,Z1831⟩,⟨(R u84 Z2669 84),Z6696,(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3506,Z7599,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3874,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1281 93),(R (R Z4866 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,Z6118,Z2136,Z2136⟩,⟨Z2867,Z6909,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z519 12),Z4248,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u12 Z1423 12),Z5270,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2329,Z6350,Z2329,Z2329⟩,⟨Z3035,(R Z7085 u98 98),Z3035,Z3035⟩⟩,⟨⟨(R u84 Z922 84),Z4556,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1591 93),Z5581,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),Z6518,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u64 Z3278 64),(R Z7358 u98 98),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z1112,(R (R Z4781 u8 8) u72 72),Z1112,Z1112⟩,⟨(R Z1869 u108 108),(R Z5820 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2748,Z6739,Z2748,Z2748⟩,⟨Z3591,(R Z7688 u98 98),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,Z7699,(R u1 Z7 1)⟩,⟨Z1133,(R (R Z4802 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u109 Z1906 109),Z5850,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2756,Z6753,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z195 1),Z3879,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1304,(R (R Z4872 u8 8) u72 72),Z1304,Z1304⟩,⟨(R u44 Z2151 44),Z6128,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2876,Z6918,Z2876,Z2876⟩⟩,⟨⟨Z550,Z4332,Z550,Z550⟩,⟨Z1440,(R Z5277 u103 103),Z1440,Z1440⟩,⟨(R u45 Z2334 45),(R Z6362 u98 98),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3048 u127 127),Z7092,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z927,Z4576,Z927,Z927⟩,⟨(R u80 Z1638 80),Z5598,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2552 113),(R Z6536 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u64 Z3284 64),Z7386,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3679,Z7771,(R u65 Z32 65)⟩,⟨Z1160,(R (R Z4819 u8 8) u72 72),Z1160,Z1160⟩,⟨(R Z1972 u98 98),Z5982,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2779,(R Z6819 u98 98),Z2779,Z2779⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4006 u8 8) u72 72),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1348,(R (R Z4891 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2230,Z6172,Z2230,Z2230⟩,⟨(R u113 Z2933 113),Z6959,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z579 12),Z4382,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1486 93),Z5445,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6412 u98 98),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z7204,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨Z988,Z4662,Z988,Z988⟩,⟨Z1737,Z5667,Z1737,Z1737⟩,⟨(R u113 Z2603 113),Z6584,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3375,Z7506,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1198,(R (R Z4836 u8 8) u72 72),Z1198,Z1198⟩,⟨Z2031,Z6020,Z2031,Z2031⟩,⟨Z2820,Z6853,Z2820,Z2820⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4038 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1370,(R Z5128 u78 78),Z1370,Z1370⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6218,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2982,Z6987,Z2982,Z2982⟩⟩,⟨⟨Z696,Z4450,Z696,Z696⟩,⟨(R u29 Z1503 29),Z5518,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2493 49),Z6452,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z7253 u98 98),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z1031 84),Z4724,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u44 Z1820 44),Z5713,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2654 u20 20),Z6666,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3465,Z7540,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1232 84),(R (R Z4854 u8 8) u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6078,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2850,Z6893,Z2850,Z2850⟩⟩,⟨⟨Z478,Z4194,Z478,Z478⟩,⟨Z1408,(R Z5188 u78 78),Z1408,Z1408⟩,⟨(R u109 Z2317 109),Z6264,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2999,Z7042,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4514,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5548,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2517 113),Z6488,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z7312,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4769 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1836 44),Z5784,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u84 Z2674 84),Z6718,(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3542,Z7638,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7725,(R u65 Z20 65)⟩,⟨Z1139,(R (R Z4806 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1931,Z5874,Z1931,Z1931⟩,⟨Z2764,Z6760,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z233 65),Z3883,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1321,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1321,Z1321⟩,⟨(R (R Z2183 u98 98) u108 108),Z6136,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z2885,Z6926,Z2885,Z2885⟩⟩,⟨⟨Z557,(R Z4340 u103 103),Z557,Z557⟩,⟨Z1446,Z5307,Z1446,Z1446⟩,⟨(R u45 Z2338 45),Z6372,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3052,(R Z7128 u98 98),Z3052,Z3052⟩⟩,⟨⟨(R Z957 u20 20),Z4602,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u80 Z1649 80),Z5610,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2574 u98 98),(R Z6550 u98 98),(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3325,Z7489,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,Z7808,(R u1 Z37 1)⟩,⟨Z1167,(R (R Z4823 u8 8) u72 72),Z1167,Z1167⟩,⟨(R Z1976 u98 98),(R Z5990 u98 98),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2783,Z6835,Z2783,Z2783⟩⟩,⟨⟨Z314,(R (R Z4012 u8 8) u72 72),Z314,Z314⟩,⟨Z1353,(R (R Z4896 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2234,Z6184,Z2234,Z2234⟩,⟨Z2946,Z6971,Z2946,Z2946⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4388,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1490 93),(R Z5465 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6420,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z7209,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R u84 Z1019 84),Z4686,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1789,(R Z5683 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2613 113),Z6592,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3410,Z7513,Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z88,Z3793,Z88,Z88⟩,⟨Z1203,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1203,Z1203⟩,⟨Z2041,Z6034,Z2041,Z2041⟩,⟨(R (R Z2837 u103 103) u127 127),Z6869,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z429,(R Z4122 u78 78),Z429,Z429⟩,⟨Z1382,(R Z5150 u78 78),Z1382,Z1382⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6238,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z2986,(R Z6995 u98 98),Z2986,Z2986⟩⟩,⟨⟨(R Z748 u16 16),Z4464,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5524 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2505 49),Z6460,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3158,Z7268,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z1035 84),(R (R (R Z4755 u8 8) u72 72) u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1824,Z5743,Z1824,Z1824⟩,⟨Z2662,Z6678,Z2662,Z2662⟩,⟨Z3495,Z7544,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3850,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1240 84),(R (R Z4859 u8 8) u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2110 109),Z6086,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2855 64),Z6901,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4206,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1412,Z5220,Z1412,Z1412⟩,⟨(R u109 Z2321 109),Z6276,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3015,Z7054,Z3015,Z3015⟩⟩,⟨⟨Z883,Z4538,Z883,Z883⟩,⟨(R u29 Z1567 29),Z5557,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,Z6500,Z2522,Z2522⟩,⟨(R u64 (R u63 Z3270 63) 64),Z7330,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨Z1095,(R (R Z4774 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1851,(R Z5793 u103 103),Z1851,Z1851⟩,⟨(R u113 Z2708 113),Z6723,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3564,Z7654,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R Z7737 u98 98),(R u65 Z24 65)⟩,⟨Z1144,(R (R Z4810 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1943,Z5960,Z1943,Z1943⟩,⟨Z2771,Z6768,Z2771,Z2771⟩⟩,⟨⟨Z255,(R (R (R Z3978 u8 8) u72 72) u78 78),Z255,Z255⟩,⟨Z1328,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1328,Z1328⟩,⟨(R Z2187 u98 98),Z6150,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z2891 u128 128),Z6948,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z562 u76 76),Z4358,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u84 Z1454 84),Z5427,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2358 109),Z6390,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3056,Z7147,Z3056,Z3056⟩⟩,⟨⟨Z962,Z4612,Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5630 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),(R Z6560 u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3337,Z7493,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,Z7840,(R u1 Z41 1)⟩,⟨Z1180,(R (R Z4828 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1989,Z5998,Z1989,Z1989⟩,⟨Z2787,(R Z6843 u98 98),Z2787,Z2787⟩⟩,⟨⟨(R Z322 u8 8),(R (R (R Z4018 u8 8) u72 72) u103 103),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1357,(R Z5063 u78 78),Z1357,Z1357⟩,⟨(R Z2238 u108 108),Z6192,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2965,Z6976,Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4408,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1494 93),Z5479,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,Z6432,Z2435,Z2435⟩,⟨Z3080,(R Z7228 u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u84 Z1023 84),Z4700,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1811,Z5694,Z1811,Z1811⟩,⟨(R u113 Z2617 113),Z6610,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3454,Z7520,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4845 u8 8) u72 72),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R Z2056 u8 8),Z6052,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2841,Z6875,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z447 65),(R Z4138 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,(R Z5158 u78 78),Z1388,Z1388⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6248,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z2990,Z7004,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z813 80),Z4492,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1528 93),Z5530,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2509 113),Z6472,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3205 u128 128),Z7284,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u84 Z1039 84),(R (R (R Z4759 u8 8) u72 72) u78 78),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1828,(R Z5762 u103 103),Z1828,Z1828⟩,⟨Z2666,Z6684,Z2666,Z2666⟩,⟨Z3501,Z7559,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,(R (R Z4863 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z6106,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2859,Z6906,Z2859,Z2859⟩⟩,⟨⟨Z512,Z4234,Z512,Z512⟩,⟨Z1417,Z5248,Z1417,Z1417⟩,⟨(R u109 Z2325 109),Z6284,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3029,Z7082,Z3029,Z3029⟩⟩,⟨⟨Z908,Z4546,Z908,Z908⟩,⟨(R u93 Z1581 93),Z5568,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),Z6512,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z7341,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨Z1108,(R (R Z4778 u8 8) u72 72),Z1108,Z1108⟩,⟨(R (R Z1866 u98 98) u108 108),Z5811,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2731,Z6729,Z2731,Z2731⟩,⟨Z3575,Z7674,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,(R Z7754 u98 98),(R u65 Z28 65)⟩,⟨Z1148,(R (R Z4815 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1953,Z5968,Z1953,Z1953⟩,⟨Z2775,Z6777,Z2775,Z2775⟩⟩,⟨⟨Z292,(R (R Z3994 u8 8) u72 72),Z292,Z292⟩,⟨Z1337,(R (R Z4886 u8 8) u72 72),Z1337,Z1337⟩,⟨(R u44 Z2198 44),Z6160,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z2916 u61 61),Z6953,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4370,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1477 29),Z5434,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2382,Z6404,Z2382,Z2382⟩,⟨(R u44 Z3060 44),Z7180,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u84 Z970 84),(R Z4644 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1733,Z5653,Z1733,Z1733⟩,⟨(R u49 Z2589 49),Z6572,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3353,Z7501,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1193,(R (R Z4832 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1996,Z6012,Z1996,Z1996⟩,⟨Z2803,Z6848,Z2803,Z2803⟩⟩,⟨⟨Z343,(R (R Z4030 u8 8) u72 72),Z343,Z343⟩,⟨Z1362,(R Z5113 u78 78),Z1362,Z1362⟩,⟨(R u44 Z2243 44),Z6202,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2975,(R Z6982 u98 98),Z2975,Z2975⟩⟩,⟨⟨(R Z692 u16 16),Z4422,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1498 93),Z5491,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6440,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7244,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z1027 84),Z4712,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1815,(R Z5709 u103 103),Z1815,Z1815⟩,⟨(R Z2650 u20 20),Z6658,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3460,(R Z7527 u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3818,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z4850 u8 8) u72 72),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2073,(R Z6064 u98 98),Z2073,Z2073⟩,⟨Z2846,Z6887,Z2846,Z2846⟩⟩,⟨⟨Z466,(R Z4174 u78 78),Z466,Z466⟩,⟨Z1400,(R Z5174 u78 78),Z1400,Z1400⟩,⟨(R u109 Z2313 109),(R Z6256 u98 98),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2995,Z7025,Z2995,Z2995⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4502,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u93 Z1535 93),(R Z5543 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2513 113),Z6480,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3209,Z7308,Z3209,Z3209⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z4763 u8 8) u72 72) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1832 44),Z5772,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u84 Z2670 84),Z6704,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3527,Z7607,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3875,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1287 93),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2138 44),Z6120,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2869,Z6911,Z2869,Z2869⟩⟩,⟨⟨(R u12 Z522 12),Z4314,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u12 Z1425 12),Z5271,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2330 45),Z6352,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3041,Z7086,Z3041,Z3041⟩⟩,⟨⟨(R u84 Z923 84),(R Z4558 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1593 93),Z5582,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),Z6520,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u64 Z3279 64),(R Z7360 u98 98),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z1114,(R (R Z4782 u8 8) u72 72),Z1114,Z1114⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5824 u103 103),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2749,Z6743,Z2749,Z2749⟩,⟨Z3594,(R Z7689 u98 98),Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34021 ok34021)
