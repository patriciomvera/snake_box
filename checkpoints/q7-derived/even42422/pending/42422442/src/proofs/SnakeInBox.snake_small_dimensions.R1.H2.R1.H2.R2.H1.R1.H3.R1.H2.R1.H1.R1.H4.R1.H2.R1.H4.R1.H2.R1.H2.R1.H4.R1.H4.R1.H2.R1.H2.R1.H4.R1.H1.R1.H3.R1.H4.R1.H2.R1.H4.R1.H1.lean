import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s35438 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918821190502998046) (lf 972867685371740196) (lf 57349)) (node (lf 59926672416781) (lf 8265060166213724373022) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947084) (lf 9371954901322555981888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224480056519836713138) (lf 1062977065811017832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 900812293645844612) (lf 810743601377476654) (lf 1153056756349190192) (lf 900812293645844612)) (node (lf 3557187621) (lf 1008918477992099916) (lf 3557187621) (lf 3557187621)) (node (lf 123709622509769) (lf 140754333794312) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445872513900345131228) (lf 8707836055084459556872) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 98966046916740) (lf 105564055699520) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362575917) (lf 9371909854331165917228) (lf 4362575917) (lf 4362575917)) (node (lf 17248821471) (lf 1130537656821645332) (lf 17248821471) (lf 17248821471)) (node (lf 3408159) (lf 7969786151448175050766) (lf 3408159) (lf 3408159))) (node (node (lf 1400995) (lf 783718704742776862) (lf 1400995) (lf 1400995)) (node (lf 1026932878649893058) (lf 9298059832039456702516) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577781927) (lf 972874286937866288) (lf 16577781927) (lf 16577781927)) (node (lf 3440987) (lf 738672807629848598) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 94569275613228) (lf 1153051257985663012) (lf 1597587)) (node (lf 1433647) (lf 900814494748966956) (lf 1433647) (lf 1433647)) (node (lf 15973728398) (lf 1135019264605585484) (lf 15973728398) (lf 15973728398)) (node (lf 69826975031351) (lf 1130538762775740532) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 13758734477) (lf 1135002771931029550) (lf 9002983993249698086980) (lf 13758734477)) (node (lf 1499191) (lf 7379481350381815316524) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 972862741059141644) (lf 1810587) (lf 1810587)) (node (lf 9445881521099734106302) (lf 7231862344203410636812) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 100615985488007) (lf 109962102210632) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564735) (lf 819750795330633774) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 1130533258909286422) (lf 1925349) (lf 1925349)) (node (lf 3375405) (lf 6124994653782087483412) (lf 3375405) (lf 3375405))) (node (node (lf 6641602578041397330052) (lf 7527046288075924013086) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933703852103) (lf 9372080995515052818484) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943787) (lf 972885282054144068) (lf 16040943787) (lf 16040943787)) (node (lf 3211625) (lf 882787995705966614) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13221568645) (lf 123156577935456) (lf 1153040263003439142) (lf 13221568645)) (node (lf 7010555477762724118670) (lf 819754099502661684) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972254741) (lf 9372081019704308629600) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310192311) (lf 6051207670890045292552) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1433743) (lf 963877534721294388) (lf 1062977062656868422) (lf 1433743)) (node (lf 1107989974220062870) (lf 7084369473998944649260) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8389369941) (lf 85221681184782) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 1044912086343794700) (lf 3187075) (lf 3187075))) (node (node (lf 5972860937) (lf 1008918473160097859) (lf 5972860937) (lf 5972860937)) (node (lf 12819292319) (lf 9371846805035894243374) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 1130531060825522212) (lf 7047258181) (lf 7047258181)) (node (lf 3473729) (lf 8707601874500905631764) (lf 3473729) (lf 3473729))) (node (node (lf 127005875298439) (lf 6715425577628246376478) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485861384) (lf 8265060179407863906358) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 130307497500845) (lf 138003205521478) (lf 130307497500845) (lf 130307497500845)) (node (lf 3187075) (lf 1153049058022850582) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617434119) (lf 900827139401121836) (lf 1044931877553176624) (lf 2617434119)) (node (lf 11879702697) (lf 1144014372185554998) (lf 11879702697) (lf 11879702697)) (node (lf 1108007568621101266) (lf 85221278531592) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140753999036632) (lf 7969786148149640167432) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 1204243) (lf 963877534855512118) (lf 140753998102608) (lf 1204243)) (node (lf 1548459) (lf 900814489111822380) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 882790749048438804) (lf 15101321431) (lf 15101321431)) (node (lf 3326217) (lf 6493929531958414721038) (lf 3326217) (lf 3326217))) (node (node (lf 1288081174635470862) (lf 139651063988308) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 565315) (lf 7527091336166825705524) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1130522264866586662) (lf 15369543845) (lf 15369543845)) (node (lf 3195211) (lf 1153029266679037972) (lf 3195211) (lf 3195211))) (node (node (lf 1044931881915957412) (lf 9371765731446508404766) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1925323) (lf 8265042170506912530496) (lf 1925323) (lf 1925323)) (node (lf 16040911023) (lf 127553751547984) (lf 16040911023) (lf 16040911023)) (node (lf 11275624515) (lf 8707655926492527198244) (lf 11275624515) (lf 11275624515))))) (node (node (node (node (lf 548875) (lf 963859941058854942) (lf 1098968476817162276) (lf 548875)) (node (lf 130303739125925) (lf 1008893184392724510) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 9371864833728054919240) (lf 130306960629957) (lf 130306960629957)) (node (lf 13724904574675183108148) (lf 1130537662458789992) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7453250302387237781643) (lf 900815587817930787) (lf 1062957271447289924) (lf 7453250302387237781643)) (node (lf 7852171301) (lf 123156577386580) (lf 7852171301) (lf 7852171301)) (node (lf 123159866687688) (lf 1130485979237498892) (lf 123159866687688) (lf 123159866687688)) (node (lf 9335178535360133824700) (lf 9076861008551869251592) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12080816260) (lf 1008911876090232867) (lf 12080816260) (lf 12080816260)) (node (lf 499765) (lf 6715425586424339398702) (lf 499765) (lf 499765)) (node (lf 1153045214564942040) (lf 1130493676490096662) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178789) (lf 1153029266276384782) (lf 3178789) (lf 3178789))) (node (node (lf 10773348927599370608674) (lf 900812295054622750) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1026932878448541828) (lf 8265060178308352278580) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257865) (lf 1062946279485440048) (lf 15638257865) (lf 15638257865)) (node (lf 3318163) (lf 1153011674626949142) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 105564391891008) (lf 9076590809066900946982) (lf 1409359877)) (node (lf 34637904994319) (lf 1008900885806055468) (lf 34637904994319) (lf 34637904994319)) (node (lf 6510223437) (lf 9371909871923351961676) (lf 6510223437) (lf 6510223437)) (node (lf 16577880247) (lf 630578719991365640) (lf 16577880247) (lf 16577880247))) (node (node (lf 9961448981879698046982) (lf 1144009971319988270) (lf 1153049061109858372) (lf 9961448981879698046982)) (node (lf 65424633258023) (lf 8264925065921484406828) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826971) (lf 1062934733606715404) (lf 1826971) (lf 1826971)) (node (lf 17249067261) (lf 8560027917512914272268) (lf 17249067261) (lf 17249067261))) (node (node (lf 819742003734659206) (lf 1008916274136809507) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523358271) (lf 9371765740242601426990) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 140754333909014) (lf 1925351) (lf 1925351)) (node (lf 3408175) (lf 675621313334919188) (lf 3408175) (lf 3408175))) (node (node (lf 8412526040113556504708) (lf 9297933719155262193694) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964745) (lf 7896071254737473241142) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792478797) (lf 1062957274601717828) (lf 68726792478797) (lf 68726792478797)) (node (lf 3482023) (lf 1153029266813255702) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 139649252352126) (lf 882802288686039088) (lf 11074183301)) (node (lf 8781505959783715618958) (lf 98967321477172) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400632852) (lf 698136016694919176) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896681) (lf 675614715594063880) (lf 16577896681) (lf 16577896681))) (node (node (lf 11745222791) (lf 1008913530995081268) (lf 140753326932038) (lf 11745222791)) (node (lf 532535) (lf 7896026213243641315372) (lf 532535) (lf 532535)) (node (lf 1024093) (lf 1062934733740933134) (lf 1024093) (lf 1024093)) (node (lf 3318163) (lf 1044912086343876620) (lf 3318163) (lf 3318163))) (node (node (lf 1302683) (lf 1135019269370642508) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 9298077843139431333934) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 1130534359360454692) (lf 7852564549) (lf 7852564549)) (node (lf 3178821) (lf 747678907372978196) (lf 3178821) (lf 3178821))) (node (node (lf 8486322021408760414342) (lf 810734799982854174) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668906121) (lf 1008906378532257846) (lf 128107668906121) (lf 128107668906121)) (node (lf 1067481769849749676) (lf 138004547862598) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3416479) (lf 6494001601647080685604) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134560903) (lf 94568939421740) (lf 140749300170800) (lf 10134560903)) (node (lf 12953460909) (lf 963875884648546368) (lf 12953460909) (lf 12953460909)) (node (lf 1108007568621101206) (lf 972862740790706184) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2072827) (lf 7969876220142187741192) (lf 2072827) (lf 2072827))) (node (node (lf 14161191059) (lf 1008913531129298998) (lf 1153051261475323992) (lf 14161191059)) (node (lf 1564843) (lf 9371846803936382615596) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 85222083919892) (lf 17114587351) (lf 17114587351)) (node (lf 3293453) (lf 6493992582353198022670) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140077751713934) (lf 1135024762163740739) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 9371765743541136310324) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 1130533259983028262) (lf 7047274535) (lf 7047274535)) (node (lf 3178833) (lf 1044916484390387732) (lf 3178833) (lf 3178833))) (node (node (lf 1044931881915941000) (lf 7896071241543333707806) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 44535388921925) (lf 7896125303430559924288) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976913) (lf 130852286480464) (lf 7449976913) (lf 7449976913)) (node (lf 878296495940796446) (lf 882795691616272420) (lf 878296495940796446) (lf 878296495940796446))))) (node (node (node (node (lf 1335429) (lf 1008893184392585246) (lf 8707836070477622345764) (lf 1335429)) (node (lf 130304812884133) (lf 9298122870339612098590) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062962225558880396) (lf 8265105225299742343240) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104664576181) (lf 1130537662727225452) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3020005381) (lf 918829986596020270) (lf 972885277557784644) (lf 3020005381)) (node (lf 134702859460757) (lf 1135024765116842070) (lf 134702859460757) (lf 134702859460757)) (node (lf 778323) (lf 792718755963994124) (lf 778323) (lf 778323)) (node (lf 14093884496544902398014) (lf 5534689831825006821388) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3691241495) (lf 1135012670153392192) (lf 3691241495) (lf 3691241495)) (node (lf 1024061) (lf 810743596075876398) (lf 1024061) (lf 1024061)) (node (lf 827427) (lf 85222218055702) (lf 827427) (lf 827427)) (node (lf 3309861) (lf 140747018387470) (lf 3309861) (lf 3309861))) (node (node (lf 99517413531813) (lf 1008898686111711262) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736542807803314182) (lf 1008905279020630068) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241449) (lf 1130537658700693552) (lf 15638241449) (lf 15638241449)) (node (lf 3473761) (lf 747680006884605974) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2483134469) (lf 112161460944931) (lf 7969876236634862157862) (lf 2483134469)) (node (lf 61026049777679) (lf 819750800967778350) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 1135024762163740756) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 5534689829625983565832) (lf 16577781975) (lf 16577781975))) (node (node (lf 1215997190170861574) (lf 864790088998453300) (lf 127550328799302) (lf 1215997190170861574)) (node (lf 135801968418983) (lf 7084360466799689891884) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056395) (lf 1098963530625744908) (lf 2056395) (lf 2056395)) (node (lf 17249067201) (lf 792710504929165324) (lf 17249067201) (lf 17249067201))) (node (node (lf 963870386419851398) (lf 1135017070347386952) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228243487) (lf 7896071250339426730030) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 1130500274499485732) (lf 1925315) (lf 1925315)) (node (lf 3359035) (lf 1153003977911222292) (lf 3359035) (lf 3359035))) (node (node (lf 10847144907794593103878) (lf 7084333437505344225310) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 7527172402059630149686) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315497005) (lf 1098986071620747332) (lf 7315497005) (lf 7315497005)) (node (lf 3277173) (lf 140747555258390) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1105927) (lf 783720904101576748) (lf 8707746005082144538672) (lf 1105927)) (node (lf 3288719405) (lf 1144013272673927220) (lf 3288719405) (lf 3288719405)) (node (lf 48934106488855) (lf 738675560167014408) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577798361) (lf 1153003977105915912) (lf 16577798361) (lf 16577798361))) (node (node (lf 1171593) (lf 1144013269854871604) (lf 1108004263508508752) (lf 1171593)) (node (lf 1007677) (lf 7379562415175108132908) (lf 1007677) (lf 1007677)) (node (lf 138553499295948) (lf 675621316220600340) (lf 138553499295948) (lf 138553499295948)) (node (lf 3449251) (lf 8707836057283482812428) (lf 3449251) (lf 3449251))) (node (node (lf 156134677839884) (lf 117653516222531) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953575601) (lf 1135002771931168814) (lf 12953575601) (lf 12953575601)) (node (lf 16443580645) (lf 792724804284579878) (lf 16443580645) (lf 16443580645)) (node (lf 3342661) (lf 8707655917696434176020) (lf 3342661) (lf 3342661))) (node (node (lf 128104447402149) (lf 9371756724247253647390) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874296242312) (lf 9298122883533751631926) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1957999) (lf 138005084799046) (lf 1957999) (lf 1957999)) (node (lf 3539325) (lf 7969741127546529169444) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11208417415) (lf 1008900880973979692) (lf 8707908134668730171440) (lf 11208417415)) (node (lf 3691421747) (lf 918844286421270600) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603593) (lf 1062934733338279944) (lf 48934106603593) (lf 48934106603593)) (node (lf 2072701) (lf 972852292208869384) (lf 2072701) (lf 2072701))) (node (node (lf 172051) (lf 1144014369366499382) (lf 9076861061328427384936) (lf 172051)) (node (lf 1466523) (lf 9298077842039919706156) (lf 1466523) (lf 1466523)) (node (lf 17114587295) (lf 1130522263658627092) (lf 17114587295) (lf 17114587295)) (node (lf 3424537) (lf 7969732108252646506510) (lf 3424537) (lf 3424537))) (node (node (lf 15033958558) (lf 1135030259721961539) (lf 15033958558) (lf 15033958558)) (node (lf 46734412161093) (lf 7896071253637961613364) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 1130538757541249062) (lf 7986798663) (lf 7986798663)) (node (lf 3539285) (lf 1153040261795479572) (lf 3539285) (lf 3539285))) (node (node (lf 11611234443) (lf 7527172388865490616350) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710733) (lf 963875879145603136) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449747505) (lf 138005219033168) (lf 7449747505) (lf 7449747505)) (node (lf 810734798842003486) (lf 9076680879959936892964) (lf 810734798842003486) (lf 810734798842003486))))) (node (node (node (node (lf 1597575) (lf 1135014319085289502) (lf 9003056033251550101540) (lf 1597575)) (node (lf 8707655931444491223180) (lf 9372080983420424912926) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15973728458) (lf 9371954905720602493000) (lf 15973728458) (lf 15973728458)) (node (lf 139104664461493) (lf 140754334613612) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11610988683) (lf 963877534318641198) (lf 1107993268392165444) (lf 11610988683)) (node (lf 1098981675319574676) (lf 1144052855092527228) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1827037) (lf 85221546967052) (lf 1827037) (lf 1827037)) (node (lf 141304358887615) (lf 7969660049559096819724) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 47832447049751) (lf 1144021520621748288) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 9371756733043346669614) (lf 12685058221) (lf 12685058221)) (node (lf 942147) (lf 972859991139221526) (lf 942147) (lf 942147)) (node (lf 3227943) (lf 1153040261392826382) (lf 3227943) (lf 3227943))) (node (node (lf 125906229469349) (lf 6641602572536254922782) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453701) (lf 9298122882434240004148) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742795) (lf 107762541969476) (lf 7315742795) (lf 7315742795)) (node (lf 3162467) (lf 8781442895090918227990) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630814725) (lf 13087604820) (lf 140748629000230) (lf 4630814725)) (node (lf 131404458762415) (lf 963865989043896366) (lf 131404458762415) (lf 131404458762415)) (node (lf 1089988771729391762) (lf 1144052852273938516) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140204310421687) (lf 666607517010395144) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11745222791) (lf 98966985932852) (lf 17180524614) (lf 11745222791)) (node (lf 855784546461073558) (lf 7896017206044386557996) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321749) (lf 1130485979371716622) (lf 6510321749) (lf 6510321749)) (node (lf 141304224555201) (lf 882782498147827724) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 5972877333) (lf 112163272949836) (lf 5972877333) (lf 5972877333)) (node (lf 12953575599) (lf 7527172397661583638574) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 137999715713060) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522875) (lf 738671707447132180) (lf 3522875) (lf 3522875))) (node (node (lf 100616656707719) (lf 7895990176750040891422) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333810761) (lf 9298059833138968330294) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104127639725) (lf 140754334285892) (lf 139104127639725) (lf 139104127639725)) (node (lf 3252619) (lf 140747555340310) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764803079) (lf 864785697394393132) (lf 1044931877553094704) (lf 4764803079)) (node (lf 97318524526761) (lf 100066833104950) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511432038939215151174) (lf 792718755695558664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248887001) (lf 1153011673687425032) (lf 17248887001) (lf 17248887001))) (node (node (lf 11879424137) (lf 900827140072210486) (lf 140753058463824) (lf 11879424137)) (node (lf 417835) (lf 8265006130714777223212) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 747682760227078164) (lf 6510338079) (lf 6510338079)) (node (lf 3383707) (lf 6051198666989325418510) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 123158389325908) (lf 1302559) (lf 1302559)) (node (lf 141300197728433) (lf 9371954891426951331886) (lf 141300197728433) (lf 141300197728433)) (node (lf 15906676933) (lf 91269867552806) (lf 15906676933) (lf 15906676933)) (node (lf 3260743) (lf 882786895523250196) (lf 3260743) (lf 3260743))) (node (node (lf 128104984289445) (lf 819741999237611550) (lf 128104984289445) (lf 128104984289445)) (node (lf 12175328511995280900106) (lf 9372080996614564446262) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 140203773485231) (lf 17180876870) (lf 140203773485231) (lf 140203773485231)) (node (lf 3441023) (lf 792723699068698660) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13490004103) (lf 1135014320024813612) (lf 9076861030542101807152) (lf 13490004103)) (node (lf 12282388627) (lf 1135017068535447624) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 1098963530357309448) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088513050138345532) (lf 1044909887320621064) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 696341) (lf 900827140743299136) (lf 1153055660864077932) (lf 696341)) (node (lf 2056347) (lf 1135001672419541036) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348688) (lf 1130533258775068692) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473693) (lf 1153011674090078222) (lf 3473693) (lf 3473693))) (node (node (lf 352291) (lf 1144052854756982908) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 7527172400960118521908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 96767425691696) (lf 16577798375) (lf 16577798375)) (node (lf 3490135) (lf 6125057705276382412822) (lf 3490135) (lf 3490135))) (node (node (lf 1417261) (lf 9298059819944828796958) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 8265105220901695832128) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047094321) (lf 1130533263338471512) (lf 7047094321) (lf 7047094321)) (node (lf 864777994370547742) (lf 1044925280483328036) (lf 864777994370547742) (lf 864777994370547742)))))) (node (node (node (node (node (lf 548869) (lf 918841536971112478) (lf 1044925280483409956) (lf 548869)) (node (lf 59926403915789) (lf 9298077834343338311710) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 9372081002112122585152) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007157) (lf 1130533264412213352) (lf 2007157) (lf 2007157))) (node (node (lf 1006739467) (lf 819750800632234030) (lf 107757508804676) (lf 1006739467)) (node (lf 7852171315) (lf 1135019267558703180) (lf 7852171315) (lf 7852171315)) (node (lf 15101272279) (lf 698139315498287116) (lf 15101272279) (lf 15101272279)) (node (lf 9445872513900345131196) (lf 1153040260990173192) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10000416900) (lf 105558753960000) (lf 10000416900) (lf 10000416900)) (node (lf 532541) (lf 9298167914032467279916) (lf 532541) (lf 532541)) (node (lf 15101305049) (lf 1130538756333289492) (lf 15101305049) (lf 15101305049)) (node (lf 3440927) (lf 1153018271159943182) (lf 3440927) (lf 3440927))) (node (node (lf 1466531) (lf 810740302507048990) (lf 1466531) (lf 1466531)) (node (lf 918844288368394372) (lf 9371846808334429126708) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1108016365787996326) (lf 1130522265537675312) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3473755) (lf 7969732112650693017622) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7158066364012550996100) (lf 95668787241006) (lf 1153052357497307172) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 918828893258481708) (lf 26941189349391) (lf 26941189349391)) (node (lf 130856783528078) (lf 1144026463994544204) (lf 130856783528078) (lf 130856783528078)) (node (lf 13798700558169410289718) (lf 140754334679156) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 918828891447050372) (lf 1135014320159031342) (lf 9076770969544670511172) (lf 918828891447050372)) (node (lf 3691307031) (lf 7527055302971760164908) (lf 3691307031) (lf 3691307031)) (node (lf 1827027) (lf 1130522263121756172) (lf 1827027) (lf 1827027)) (node (lf 9445881521099733975230) (lf 738667309400621068) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 118208171532423) (lf 109964249694280) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592311) (lf 7896026214343152943150) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 1071941933532561430) (lf 1990885) (lf 1990885)) (node (lf 3391789) (lf 6493929535256949604372) (lf 3391789) (lf 3391789))) (node (node (lf 8412526040113757855906) (lf 774706002963824670) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874311) (lf 7379562420672666271798) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224444023324234301610) (lf 1130522266879852612) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309929) (lf 8560172038198548529174) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10000375941) (lf 123156577386563) (lf 9076861025044543668262) (lf 10000375941)) (node (lf 8781505959783715651750) (lf 864790095776448564) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327403610133) (lf 96767426125872) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805189939383) (lf 6124994647185017716744) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 96217938911371) (lf 1008905279020367907) (lf 1108013059601662022) (lf 96217938911371)) (node (lf 9076653868811560468630) (lf 7379517379178834346028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761941) (lf 137998239399950) (lf 761941) (lf 761941)) (node (lf 3195139) (lf 1062926485121712140) (lf 3195139) (lf 3195139))) (node (node (lf 729109) (lf 1008918479804039244) (lf 729109) (lf 729109)) (node (lf 17114325175) (lf 918829987132964910) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 1062939682415673380) (lf 7047258149) (lf 7047258149)) (node (lf 3506497) (lf 9076536755975767752724) (lf 3506497) (lf 3506497))) (node (node (lf 6715398561535624495238) (lf 7084360459103108497438) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107668906181) (lf 9298077847537477845046) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104127393965) (lf 127553751547974) (lf 139104127393965) (lf 139104127393965)) (node (lf 3219847) (lf 9076861016248450646038) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 918828892922937388) (lf 1062946276331094064) (lf 4764917767)) (node (lf 12953460911) (lf 900825489865244736) (lf 12953460911) (lf 12953460911)) (node (lf 999917878962176150) (lf 137997836664840) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140753864818904) (lf 1153018270757289992) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1543675923) (lf 1008906378532012067) (lf 8707908156658962727000) (lf 1543675923)) (node (lf 1548443) (lf 7896107278036934131756) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 1130511268542185492) (lf 1843423) (lf 1843423)) (node (lf 3178765) (lf 7969669057857863204878) (lf 3178765) (lf 3178765))) (node (node (lf 10671546511) (lf 1008923970718318659) (lf 10671546511) (lf 10671546511)) (node (lf 581699) (lf 7896026217641687826484) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1044926383417786406) (lf 1892455) (lf 1892455)) (node (lf 3375437) (lf 81369229738004) (lf 3375437) (lf 3375437))) (node (node (lf 8560081976655523119240) (lf 7379562407478526738462) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663115) (lf 9298059838636526469184) (lf 1663115) (lf 1663115)) (node (lf 17114718383) (lf 138004279394384) (lf 17114718383) (lf 17114718383)) (node (lf 92369916772382) (lf 8781442902787499622436) (lf 92369916772382) (lf 92369916772382))))) (node (node (node (node (lf 77978150488493595035746308) (lf 963857187447791646) (lf 1107975676206120996) (lf 77978150488493595035746308)) (node (lf 103915728511141) (lf 1134993975838146590) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886822541) (lf 1008916274136907848) (lf 130305886822541) (lf 130305886822541)) (node (lf 13724936101521842143284) (lf 1130538761970434152) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1155085) (lf 900815587818102830) (lf 1098986069003124804) (lf 1155085)) (node (lf 7852171285) (lf 138549740404820) (lf 7852171285) (lf 7852171285)) (node (lf 778333) (lf 738675560435449868) (lf 778333) (lf 778333)) (node (lf 2089087) (lf 1153051256106614792) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 1008911880586788928) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 7084360467899201519662) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 1130494776001740822) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 78070694854670) (lf 3195173) (lf 3195173))) (node (node (lf 10773348923200854310916) (lf 918826693564137502) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687899719) (lf 9298077846437966217268) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257833) (lf 1130533260654116912) (lf 15638257833) (lf 15638257833)) (node (lf 3375457) (lf 6494001593950499291158) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483101701) (lf 105564391104576) (lf 1153018272770555942) (lf 2483101701)) (node (lf 61026184060943) (lf 1135001675372658732) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510223433) (lf 9298167931624653324364) (lf 6510223433) (lf 6510223433)) (node (lf 17114783975) (lf 7969624018563054534664) (lf 17114783975) (lf 17114783975))) (node (node (lf 1215988393071165446) (lf 1144021519413788718) (lf 9076861041537218084932) (lf 1215988393071165446)) (node (lf 65424633258007) (lf 9297942734051098345516) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728715) (lf 1130533258238197772) (lf 1728715) (lf 1728715)) (node (lf 141304359002337) (lf 9076536751577721241612) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 963857191810515078) (lf 1008916280780783688) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228309039) (lf 7379562416274619760686) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 747687708499165220) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 7969669061156398088212) (lf 3457327) (lf 3457327))) (node (node (lf 1368103) (lf 9371720695450234617886) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 8265006136212335362102) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693613) (lf 1130533261996294212) (lf 7315693613) (lf 7315693613)) (node (lf 3178869) (lf 82468741365782) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13221666949) (lf 139649252048963) (lf 882802289357127728) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 963869287578779700) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726246480931749908) (lf 698139315229851656) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896665) (lf 675614716265152520) (lf 16577896665) (lf 16577896665))) (node (node (lf 11745353871) (lf 1135006073083625524) (lf 1044953867785797712) (lf 11745353871)) (node (lf 532533) (lf 8264961094718503436332) (lf 532533) (lf 532533)) (node (lf 15101305037) (lf 1130538755930636302) (lf 15101305037) (lf 15101305037)) (node (lf 3326211) (lf 1062926485121794060) (lf 3326211) (lf 3326211))) (node (node (lf 1269907) (lf 1144026466477916236) (lf 1269907) (lf 1269907)) (node (lf 9371810785588483047582) (lf 9371864819434403758126) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564517) (lf 1130537657895387172) (lf 7852564517) (lf 7852564517)) (node (lf 3195205) (lf 7231916391796985692180) (lf 3195205) (lf 3195205))) (node (node (lf 8486322024707295297670) (lf 7896017198347805163550) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127557845983428) (lf 1135007169977679926) (lf 127557845983428) (lf 127557845983428)) (node (lf 1135037413930401964) (lf 130852286480454) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3441021) (lf 7231871364596804927524) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11208302727) (lf 963864884028997667) (lf 8560262124484747264048) (lf 11208302727)) (node (lf 12953460905) (lf 1008911880922333248) (lf 12953460905) (lf 12953460905)) (node (lf 1108007568553951382) (lf 1130522262853320712) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2089211) (lf 8560172030501967134728) (lf 2089211) (lf 2089211))) (node (node (lf 12013723795) (lf 1135007172595253302) (lf 1153052360986968152) (lf 12013723795)) (node (lf 1564827) (lf 918828887621337132) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 137998642053140) (lf 14967038111) (lf 14967038111)) (node (lf 3162383) (lf 7231862345302922264590) (lf 3162383) (lf 3162383))) (node (node (lf 1581215) (lf 1144031961552699459) (lf 1581215) (lf 1581215)) (node (lf 1663171) (lf 7379562419573154644020) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 1071947981182058534) (lf 7986864231) (lf 7986864231)) (node (lf 3375445) (lf 1107966880113098772) (lf 3375445) (lf 3375445))) (node (node (lf 1400875) (lf 8265006123018195828766) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 8265060184905422045248) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449976881) (lf 138004682096720) (lf 7449976881) (lf 7449976881)) (node (lf 783715955963707422) (lf 882795692287361060) (lf 783715955963707422) (lf 783715955963707422))))) (node (node (node (node (lf 1597573) (lf 1008913529518686238) (lf 9076770951952484466724) (lf 1597573)) (node (lf 130303739076749) (lf 9371909846634584522782) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464460) (lf 9298122893429356281928) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16980549861) (lf 1108015261108060268) (lf 16980549861) (lf 16980549861))) (node (node (lf 5167489029) (lf 918841538044854318) (lf 1044942872669454404) (lf 5167489029)) (node (lf 134702322458773) (lf 1144031964371599446) (lf 134702322458773) (lf 134702322458773)) (node (lf 778315) (lf 1130500272888872972) (lf 778315) (lf 778315)) (node (lf 14093884496544365527102) (lf 6051198665889813790732) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5838725143) (lf 1135012667535679552) (lf 5838725143) (lf 5838725143)) (node (lf 12953559221) (lf 7896017207143898185774) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 137998776188950) (lf 843843) (lf 843843)) (node (lf 3326245) (lf 972855590743834638) (lf 3326245) (lf 3326245))) (node (node (lf 95119098552453) (lf 1134999475678314526) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821732469624815622) (lf 1135006070466052148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474212521) (lf 1130538758212337712) (lf 128108474212521) (lf 128108474212521)) (node (lf 3490145) (lf 8781397859094644441110) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 112161461657676) (lf 1153029267886997542) (lf 4630618117)) (node (lf 91277957943850287122169894) (lf 864786797241565230) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16309215443) (lf 1144031961552699476) (lf 16309215443) (lf 16309215443)) (node (lf 16577781943) (lf 6493920521460625080328) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671480971) (lf 900818892459933748) (lf 129749620490310) (lf 10671480971)) (node (lf 135801968418967) (lf 7379508371979579588652) (lf 135801968418967) (lf 135801968418967)) (node (lf 1663131) (lf 1130537656284774412) (lf 1663131) (lf 1663131)) (node (lf 141304358772929) (lf 792710505600253964) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 7896026205551422750854) (lf 1144024264971190339) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341871) (lf 8265006131814288850990) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 882795697320525860) (lf 1925283) (lf 1925283)) (node (lf 3391803) (lf 6125057704176870785044) (lf 3391803) (lf 3391803))) (node (node (lf 10847144912192639614982) (lf 7379481342685233922078) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745221) (lf 900819986669961270) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792429645) (lf 1130537660042870852) (lf 68726792429645) (lf 68726792429645)) (node (lf 3309941) (lf 972859988790345750) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1006706695) (lf 810742501865848876) (lf 1153029268558086192) (lf 1006706695)) (node (lf 4362477615) (lf 864791195288076342) (lf 4362477615) (lf 4362477615)) (node (lf 65426781003847) (lf 1130493675550572552) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248985321) (lf 6493992579054663139336) (lf 17248985321) (lf 17248985321))) (node (node (lf 11879440521) (lf 1144021519816441908) (lf 140751984590928) (lf 11879440521)) (node (lf 516147) (lf 7527136367765052981292) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 1130485979774369812) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 1153040261258608652) (lf 3482023) (lf 3482023))) (node (node (lf 156136825323532) (lf 117660831105108) (lf 156136825323532) (lf 156136825323532)) (node (lf 141300197744817) (lf 1144009971320127534) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638241477) (lf 1130500274633703462) (lf 15638241477) (lf 15638241477)) (node (lf 3162439) (lf 8781442893991406600212) (lf 3162439) (lf 3162439))) (node (node (lf 97318121824393) (lf 7084369466302363254814) (lf 97318121824393) (lf 97318121824393)) (node (lf 127557845983368) (lf 9371909859828724056118) (lf 127557845983368) (lf 127557845983368)) (node (lf 8523735147) (lf 135250333057094) (lf 8523735147) (lf 8523735147)) (node (lf 3359103) (lf 8560036937906308562980) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1122313) (lf 1008913530458210348) (lf 8781695110963702595632) (lf 1122313)) (node (lf 12282405043) (lf 109962437754952) (lf 12282405043) (lf 12282405043)) (node (lf 5973401685) (lf 1130533257969762312) (lf 5973401685) (lf 5973401685)) (node (lf 14020088513050675347548) (lf 1044909887320539144) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5704425491) (lf 1144021519950659638) (lf 1153051262549065832) (lf 5704425491)) (node (lf 2056371) (lf 9371864818334892130348) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 1044920335634071572) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 8560027918612425900046) (lf 3375389) (lf 3375389))) (node (node (lf 1335331) (lf 1135030264486920288) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 8265006135112823734324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798631) (lf 140754334040102) (lf 7986798631) (lf 7986798631)) (node (lf 3359063) (lf 9003074038853966594068) (lf 3359063) (lf 3359063))) (node (node (lf 15772000427) (lf 900806792530427934) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 1008911876090396736) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315726417) (lf 17181139024) (lf 7315726417) (lf 7315726417)) (node (lf 819744752982736926) (lf 1153029267752779812) (lf 819744752982736926) (lf 819744752982736926))))) (node (node (node (node (lf 1204363) (lf 1144003926154002462) (lf 9076843009546522525732) (lf 1204363)) (node (lf 8707709976289488486540) (lf 810742502201393196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14899822734) (lf 9372081006510169096264) (lf 14899822734) (lf 14899822734)) (node (lf 1135041812513980596) (lf 1130537662861443182) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13758472331) (lf 1008901984982138926) (lf 140750642348100) (lf 13758472331)) (node (lf 1098977826827436180) (lf 6641611587432091074604) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810643) (lf 137998105100300) (lf 1810643) (lf 1810643)) (node (lf 141304358756543) (lf 6051207673089068548108) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 100615985488019) (lf 918844280247222307) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091061) (lf 7084369475098456277038) (lf 16980091061) (lf 16980091061)) (node (lf 548899) (lf 1130522263792844822) (lf 548899) (lf 548899)) (node (lf 3260711) (lf 9076861011850404134926) (lf 3260711) (lf 3260711))) (node (node (lf 99517413499013) (lf 6715389548831227346974) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 9371909858729212428340) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960235) (lf 138001863196740) (lf 16040960235) (lf 16040960235)) (node (lf 3260771) (lf 9076590800270807924758) (lf 3260771) (lf 3260771)))) (node (node (node (lf 9463472261) (lf 117659019796566) (lf 972868784883367974) (lf 9463472261)) (node (lf 131403519221903) (lf 1008901985317683246) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327135158341) (lf 9298167937122211463254) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805995245751) (lf 7969660047360073564168) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1171591) (lf 98961684193332) (lf 1044953867785797702) (lf 1171591)) (node (lf 1107989974220161190) (lf 8264952087519248678956) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321741) (lf 738675560569667598) (lf 6510321741) (lf 6510321741)) (node (lf 17248821441) (lf 7969876222341210996748) (lf 17248821441) (lf 17248821441))) (node (node (lf 188425) (lf 963882476215304259) (lf 188425) (lf 188425)) (node (lf 12953575583) (lf 900815588623450158) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 1130522264732368932) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 738671708118220820) (lf 3350935) (lf 3350935))) (node (node (lf 127005875314855) (lf 8264925058224903012382) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852041) (lf 9371846809433940754486) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307900154029) (lf 10402529350) (lf 130307900154029) (lf 130307900154029)) (node (lf 3277175) (lf 8560262110191096102934) (lf 3277175) (lf 3277175)))) (node (node (node (lf 1543626759) (lf 864785690951942188) (lf 1062946276331012144) (lf 1543626759)) (node (lf 106114751783085) (lf 963870387090407478) (lf 106114751783085) (lf 106114751783085)) (node (lf 103366625961301253300994070) (lf 1130500272620437512) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140753999134952) (lf 7231871349203642138632) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1450125) (lf 918834390481076278) (lf 1071986461069115472) (lf 1450125)) (node (lf 11585104751533025017898) (lf 9298023798844391161900) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8523604055) (lf 1130494775867523092) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 666610815545278478) (lf 3178761) (lf 3178761))) (node (node (lf 1288063580368977934) (lf 138549404860500) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 17248559293) (lf 9372080992216517935150) (lf 17248559293) (lf 17248559293)) (node (lf 15906676901) (lf 137999849930790) (lf 15906676901) (lf 15906676901)) (node (lf 3293511) (lf 882786896194338836) (lf 3293511) (lf 3293511))) (node (node (lf 128104447385737) (lf 7896026205547059920926) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679563) (lf 7527172407557188288576) (lf 1679563) (lf 1679563)) (node (lf 16040943791) (lf 17181925446) (lf 16040943791) (lf 16040943791)) (node (lf 3473791) (lf 792723699739787300) (lf 3473791) (lf 3473791)))) (node (node (node (lf 11342520453) (lf 1144008874291871788) (lf 1153051258790969392) (lf 11342520453)) (node (lf 16308953267) (lf 1144024267790205000) (lf 16308953267) (lf 16308953267)) (node (lf 6510288981) (lf 1130537656016338952) (lf 6510288981) (lf 6510288981)) (node (lf 114852565098911132447113276) (lf 1062924286098538504) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5704687637) (lf 918839882200645667) (lf 1153056760375722092) (lf 5704687637)) (node (lf 9224227824150015983770) (lf 1144008871808499756) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457315920) (lf 1071941933398343700) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490077) (lf 1153012773601722382) (lf 3490077) (lf 3490077))) (node (node (lf 417827) (lf 1144052852273938499) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 900818887158333492) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 138000521019440) (lf 15638257831) (lf 15638257831)) (node (lf 3539287) (lf 6493992586751244533782) (lf 3539287) (lf 3539287))) (node (node (lf 24741897609229) (lf 9371846796239801221150) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 9298122889031309770816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1657385143260282928) (lf 1130537661385048152) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 878307491057238046) (lf 1062939679261245476) (lf 878307491057238046) (lf 878307491057238046)))))) (node (node (node (node (node (lf 90119) (lf 86867056287774) (lf 1062939679261327396) (lf 90119)) (node (lf 90673421238059478307651620) (lf 9371864810638310735902) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886871749) (lf 7896125307828606435400) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727329169461) (lf 1071984265065775208) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5033271307) (lf 878301994572759086) (lf 972885277557702724) (lf 5033271307)) (node (lf 29140480991253) (lf 1144026466813460556) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384969) (lf 1130484879725854732) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345000124) (lf 8707908112678497615880) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12080816274) (lf 963875884313002048) (lf 12080816274) (lf 12080816274)) (node (lf 8389140541) (lf 9371954890327439704108) (lf 8389140541) (lf 8389140541)) (node (lf 17248821469) (lf 140754333892628) (lf 17248821469) (lf 17248821469)) (node (lf 3490079) (lf 882783596988366862) (lf 3490079) (lf 3490079))) (node (node (lf 1351717) (lf 819747501761806366) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 918833285667848244) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 1044931880975925296) (lf 1908841) (lf 1908841)) (node (lf 3490139) (lf 8560027923010472411158) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1089541) (lf 98967322124340) (lf 792724799251415078) (lf 1089541)) (node (lf 26941189316623) (lf 94569274966060) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750395977) (lf 8265105227498765598796) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783987) (lf 140754334695542) (lf 17114783987) (lf 17114783987))) (node (node (lf 1171471) (lf 1144009971319816227) (lf 1153040265016705092) (lf 1171471)) (node (lf 7986405415) (lf 783720898799976492) (lf 7986405415) (lf 7986405415)) (node (lf 1827019) (lf 1044920335097200652) (lf 1827019) (lf 1827019)) (node (lf 9445881521099197104318) (lf 738667310071709708) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118209782210711) (lf 963880277192015907) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592303) (lf 8264961095818015064110) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 1130537656955863062) (lf 1876163) (lf 1876163)) (node (lf 3457325) (lf 7231799298206673846292) (lf 3457325) (lf 3457325))) (node (node (lf 8412490009117514285188) (lf 7895981169550786134046) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120453641) (lf 7527136373262611120182) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 1044942876092203076) (lf 1941613) (lf 1941613)) (node (lf 3285391) (lf 8707745990788493377558) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 123158389915744) (lf 1153051258119880742) (lf 11074117765)) (node (lf 8781442908838841073806) (lf 900818892795478068) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327135043605) (lf 698134917183275016) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372058511608756486326) (lf 6493929528659879837704) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 11745222795) (lf 1008905283517022260) (lf 140753058463814) (lf 11745222795)) (node (lf 4362526773) (lf 7527091331768779194412) (lf 4362526773) (lf 4362526773)) (node (lf 8389369933) (lf 1130522263255973902) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 140746884169740) (lf 3219847) (lf 3219847))) (node (node (lf 729097) (lf 1135019267223158860) (lf 729097) (lf 729097)) (node (lf 12819226783) (lf 7896125293534955274286) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 1130533259848810532) (lf 7315693637) (lf 7315693637)) (node (lf 3522881) (lf 1153011674492731412) (lf 3522881) (lf 3522881))) (node (node (lf 8486322024707362447522) (lf 7379508364282998194206) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 119310502109321) (lf 9371864823832450269238) (lf 119310502109321) (lf 119310502109321)) (node (lf 1135037413930598604) (lf 138004279394374) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3375485) (lf 1153051257046138902) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4765048839) (lf 918828887084392492) (lf 1071953475720052784) (lf 4765048839)) (node (lf 106114751766697) (lf 918839888374759488) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076798002144061571222) (lf 85221278613512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1024123) (lf 882780298453483528) (lf 1024123) (lf 1024123))) (node (node (lf 10134659219) (lf 1008906383028650038) (lf 1153049062452035672) (lf 10134659219)) (node (lf 2056381) (lf 8265042159511796252716) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 85222083837972) (lf 17114603743) (lf 17114603743)) (node (lf 3195149) (lf 8781325797102559870990) (lf 3195149) (lf 3195149))) (node (node (lf 12819095703) (lf 1008923977362178134) (lf 12819095703) (lf 12819095703)) (node (lf 614467) (lf 8264961099116549947444) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 1130531060959739942) (lf 7986815079) (lf 7986815079)) (node (lf 3457357) (lf 1044916484390305812) (lf 3457357) (lf 3457357))) (node (node (lf 1044928033423917192) (lf 7527136360068471586846) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772246155) (lf 9371846814931498893376) (lf 15772246155) (lf 15772246155)) (node (lf 1144045712696983726) (lf 129752774836304) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 92369580482590) (lf 9002803831672416895012) (lf 92369580482590) (lf 92369580482590))))) (node (node (node (node (lf 1106053) (lf 963877533244899358) (lf 140748494864420) (lf 1106053)) (node (lf 97318390243469) (lf 1144001175227105310) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472097464516) (lf 1135017065582329928) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16980549875) (lf 140754334580840) (lf 16980549875) (lf 16980549875))) (node (node (lf 3020005387) (lf 900827139535339566) (lf 1107993268392083524) (lf 3020005387)) (node (lf 64324987297813) (lf 139649252048980) (lf 64324987297813) (lf 64324987297813)) (node (lf 761939) (lf 1130493675819008012) (lf 761939) (lf 761939)) (node (lf 14093884496544902529118) (lf 1153052355618258952) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2080563219) (lf 1008911876090257472) (lf 2080563219) (lf 2080563219)) (node (lf 499757) (lf 7379508373079091216430) (lf 499757) (lf 499757)) (node (lf 942181) (lf 792718756635082774) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 972855590743752718) (lf 3227941) (lf 3227941))) (node (node (lf 10773348927598900822020) (lf 92369580621854) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027736550504451858498) (lf 9371864822732938641460) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 128108608430249) (lf 1130534360165761072) (lf 128108608430249) (lf 128108608430249)) (node (lf 3408225) (lf 7231871356900223533078) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630585349) (lf 109962438402120) (lf 882796791127900198) (lf 4630585349)) (node (lf 25841409253391) (lf 1144008874627416108) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513262256791060552) (lf 9371954907919625748556) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114783959) (lf 8559919828922833928200) (lf 17114783959) (lf 17114783959))) (node (node (lf 1215997189164187654) (lf 819754099167117364) (lf 1153051260133146692) (lf 1215997189164187654)) (node (lf 65424633159703) (lf 9371729710346070769708) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 1071941932861472780) (lf 2056403) (lf 2056403)) (node (lf 141304359002305) (lf 1153011673955860492) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 963870386419851410) (lf 1135017068199903304) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228309023) (lf 7527136368864564609070) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 1130494776941264932) (lf 1892515) (lf 1892515)) (node (lf 3211569) (lf 8559964871516177481748) (lf 3211569) (lf 3211569))) (node (node (lf 10846928735012479320070) (lf 6641611579735509680158) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852101) (lf 9298023804341949300790) (lf 48933703852101) (lf 48933703852101)) (node (lf 8389501005) (lf 1071964473856475204) (lf 8389501005) (lf 8389501005)) (node (lf 3195253) (lf 972859988790263830) (lf 3195253) (lf 3195253)))) (node (node (node (lf 13221798021) (lf 139651064332414) (lf 7969876242132420296752) (lf 13221798021)) (node (lf 1450033) (lf 1008905283852566580) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1130484879457419272) (lf 1761367) (lf 1761367)) (node (lf 17249001705) (lf 7969669054559328321544) (lf 17249001705) (lf 17249001705))) (node (node (lf 9597722761) (lf 1135006070465912884) (lf 1062968266563715152) (lf 9597722761)) (node (lf 171528109342772) (lf 9297978762848117375020) (lf 171528109342772) (lf 171528109342772)) (node (lf 16980386013) (lf 140754333843470) (lf 16980386013) (lf 16980386013)) (node (lf 3350935) (lf 140746884251660) (lf 3350935) (lf 3350935))) (node (node (lf 1269899) (lf 1144026463994478659) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 963865983540953134) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1130538757407031332) (lf 6778560549) (lf 6778560549)) (node (lf 3227973) (lf 792714903646765076) (lf 3227973) (lf 3227973))) (node (node (lf 97318121824421) (lf 8264952079822667284510) (lf 97318121824421) (lf 97318121824421)) (node (lf 118760746287240) (lf 1144014369366638646) (lf 118760746287240) (lf 118760746287240)) (node (lf 9298226494919463764140) (lf 138004682096710) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3473789) (lf 747687702794911780) (lf 3473789) (lf 3473789)))) (node (node (node (lf 10134610055) (lf 1008900880973791267) (lf 8707836077074692112432) (lf 10134610055)) (node (lf 864788446912544936) (lf 1135012670488936512) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1777753) (lf 1044920334828765192) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 1153029265873731592) (lf 2056435) (lf 2056435))) (node (node (lf 14161207443) (lf 1135007169977540662) (lf 1153055659521900632) (lf 14161207443)) (node (lf 2056383) (lf 7896125292435443646508) (lf 2056383) (lf 2056383)) (node (lf 2089183) (lf 972862741596012564) (lf 2089183) (lf 2089183)) (node (lf 3211535) (lf 738668408912248846) (lf 3211535) (lf 3211535))) (node (node (lf 1843359) (lf 1144031966183538774) (lf 1843359) (lf 1843359)) (node (lf 1728707) (lf 7527136372163099492404) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 1130534359494672422) (lf 7449927751) (lf 7449927751)) (node (lf 3391829) (lf 140747421122580) (lf 3391829) (lf 3391829))) (node (node (lf 3154485291) (lf 9298023791147809767454) (lf 3154485291) (lf 3154485291)) (node (lf 59928551710789) (lf 9298077853035035983936) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449944145) (lf 134150821412944) (lf 7449944145) (lf 7449944145)) (node (lf 878297595452440606) (lf 7969876235535350530084) (lf 878297595452440606) (lf 878297595452440606))))) (node (node (node (node (lf 1204359) (lf 1134996726899245086) (lf 1153040262869221412) (lf 1204359)) (node (lf 6936768500368374268044) (lf 9298167906335885885470) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 9371909869724328706120) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980549813) (lf 1108015258960576620) (lf 16980549813) (lf 16980549813))) (node (node (lf 5167751181) (lf 95663149309998) (lf 1062957271447371844) (lf 5167751181)) (node (lf 846776247694688404) (lf 1135030262674980960) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 680011) (lf 882790748511567884) (lf 680011) (lf 680011)) (node (lf 115457101795695841518534718) (lf 7231790286609372577804) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3691175943) (lf 1144019866924613667) (lf 3691175943) (lf 3691175943)) (node (lf 12953559213) (lf 8264952088618760306734) (lf 12953559213) (lf 12953559213)) (node (lf 843811) (lf 137998776270870) (lf 843811) (lf 843811)) (node (lf 3162407) (lf 140747018469390) (lf 3162407) (lf 3162407))) (node (node (lf 125905692598437) (lf 1144006674933071902) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504384708614) (lf 1144013269855010868) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638012073) (lf 140749300785200) (lf 15638012073) (lf 15638012073)) (node (lf 3514795) (lf 7969786155846221561878) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 112163273637964) (lf 972868784883286054) (lf 2483200005)) (node (lf 91277957943850287122169870) (lf 900815594260594734) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 1135030259721961556) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 7231790284410349322248) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222795) (lf 918833285130903604) (lf 134148203872326) (lf 11745222795)) (node (lf 135802505322663) (lf 7527082324569524437036) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956932425629850) (lf 140754333827084) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249050849) (lf 7969786150348663422988) (lf 17249050849) (lf 17249050849))) (node (node (lf 1543675913) (lf 1144024269602144328) (lf 1543675913) (lf 1543675913)) (node (lf 8523341855) (lf 9298023799943902789678) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 1130511269615927332) (lf 1990851) (lf 1990851)) (node (lf 3473723) (lf 6493992585651732906004) (lf 3473723) (lf 3473723))) (node (node (lf 88859811120685952352403462) (lf 7527055295275178770462) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 7896107283534492270646) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792233005) (lf 1130538759554515012) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342709) (lf 1044917583902015510) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1543577607) (lf 810742495423397932) (lf 96762392526896) (lf 1543577607)) (node (lf 4362477613) (lf 900819992307105846) (lf 4362477613) (lf 4362477613)) (node (lf 65427317907527) (lf 747682759421771784) (lf 65427317907527) (lf 65427317907527)) (node (lf 17248985305) (lf 738665111048454152) (lf 17248985305) (lf 17248985305))) (node (node (lf 1450127) (lf 864791194952532022) (lf 1062977062656868432) (lf 1450127)) (node (lf 516139) (lf 864785692092792876) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 738675560972320788) (lf 6510338135) (lf 6510338135)) (node (lf 3514795) (lf 9076861010750892507148) (lf 3514795) (lf 3514795))) (node (node (lf 156136825651220) (lf 123156241842260) (lf 156136825651220) (lf 156136825651220)) (node (lf 17248559295) (lf 9298122879135705120814) (lf 17248559295) (lf 17248559295)) (node (lf 15638241445) (lf 882796796832153638) (lf 15638241445) (lf 15638241445)) (node (lf 3211591) (lf 9002803822876323872788) (lf 3211591) (lf 3211591))) (node (node (lf 128104984289447) (lf 7379517371482252951582) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044953874296242312) (lf 9298167919530025418806) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8523735087) (lf 138005219033158) (lf 8523735087) (lf 8523735087)) (node (lf 3383707) (lf 1153012775078117412) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1188989884648439812) (lf 1135001675037114412) (lf 8781713125362212110384) (lf 1188989884648439812)) (node (lf 12148170899) (lf 963880282695057480) (lf 12148170899) (lf 12148170899)) (node (lf 6510288983) (lf 1071941932593037320) (lf 6510288983) (lf 6510288983)) (node (lf 14020088513050675347516) (lf 140746615734280) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 172037) (lf 900825489529700416) (lf 9076870070726705397868) (lf 172037)) (node (lf 1400987) (lf 963864884029325356) (lf 1400987) (lf 1400987)) (node (lf 12986944728738600517712) (lf 1130531059751780372) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391773) (lf 8781388847497343172622) (lf 3391773) (lf 3391773))) (node (node (lf 303139) (lf 1144037459110920259) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 9298023803242437673012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 882802294390292528) (lf 6912794663) (lf 6912794663)) (node (lf 3408215) (lf 9076861015148939018260) (lf 3408215) (lf 3408215))) (node (node (lf 11745452171) (lf 7896107270340352737310) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 1135012667535818816) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315726385) (lf 17181925456) (lf 7315726385) (lf 7315726385)) (node (lf 819741998096760862) (lf 90165322760228) (lf 819741998096760862) (lf 819741998096760862))))) (node (node (node (node (lf 1597579) (lf 1144001175226966046) (lf 1153049058962374692) (lf 1597579)) (node (lf 8707709974640019669132) (lf 819749701456150572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15973564558) (lf 963882476215369804) (lf 15973564558) (lf 15973564558)) (node (lf 2023543) (lf 1130538762373087342) (lf 2023543) (lf 2023543))) (node (node (lf 11610988677) (lf 1008901980485607470) (lf 8560262135479863541828) (lf 11610988677)) (node (lf 9002857884217955877012) (lf 6715398563727063498796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 85221547048972) (lf 1810635) (lf 1810635)) (node (lf 140204310388927) (lf 6125057699778824273932) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 118208171532435) (lf 918844280247222339) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091053) (lf 7379517380278345973806) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 1130531059885998102) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309863) (lf 1153051256509267982) (lf 3309863) (lf 3309863))) (node (node (lf 125906229502117) (lf 7084324430306089467934) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 9298167918430513791028) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 107762542051396) (lf 15906726059) (lf 15906726059)) (node (lf 3342691) (lf 1153018271696814102) (lf 3342691) (lf 3342691)))) (node (node (node (lf 10000343173) (lf 117660831776854) (lf 1062940778772955174) (lf 10000343173)) (node (lf 131403384971431) (lf 1135002774884286510) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 9371954913417183887446) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310323415) (lf 8559955857719852957704) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11745353871) (lf 963869282075574307) (lf 1062968266563715142) (lf 11745353871)) (node (lf 1107989974220161174) (lf 9297969755648862617644) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8389402717) (lf 1130493675953225742) (lf 8389402717) (lf 8389402717)) (node (lf 1157564759124213952) (lf 1153029266142167052) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 729111) (lf 963882483530252364) (lf 729111) (lf 729111)) (node (lf 17114341567) (lf 8265042160611307880494) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 1044925283906158628) (lf 7315726437) (lf 7315726437)) (node (lf 3375425) (lf 7969732111551181389844) (lf 3375425) (lf 3375425))) (node (node (lf 100617059360903) (lf 9297942726354516951070) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 918834385179476022) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127590605) (lf 16844980294) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342711) (lf 8707836062781040951318) (lf 3342711) (lf 3342711)))) (node (node (node (lf 2617368583) (lf 900814494413422636) (lf 140749300088880) (lf 2617368583)) (node (lf 11879702701) (lf 1008906383364194358) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151126) (lf 882790748243132424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753999134936) (lf 747672309632122888) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1450121) (lf 100066497560630) (lf 1108015258624950352) (lf 1450121)) (node (lf 1564861) (lf 9371810775139363586092) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 792718756500865044) (lf 6376054815) (lf 6376054815)) (node (lf 3211529) (lf 6051207674188580175886) (lf 3211529) (lf 3211529))) (node (node (lf 1288081172555022350) (lf 138546787287107) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 17248559281) (lf 7084369478396991160372) (lf 17248559281) (lf 17248559281)) (node (lf 16443547845) (lf 91269867634726) (lf 16443547845) (lf 16443547845)) (node (lf 3342663) (lf 8560172037099036901396) (lf 3342663) (lf 3342663))) (node (node (lf 128104984289417) (lf 8264961087021922041886) (lf 128104984289417) (lf 128104984289417)) (node (lf 15772262603) (lf 900825484228100160) (lf 15772262603) (lf 15772262603)) (node (lf 17114718439) (lf 118757658394704) (lf 17114718439) (lf 17114718439)) (node (lf 3506559) (lf 7969786163542802956324) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13490004101) (lf 1144008871808360492) (lf 9003083061446384140336) (lf 13490004101)) (node (lf 16308920467) (lf 112161461010508) (lf 16308920467) (lf 16308920467)) (node (lf 5973385289) (lf 1130538755527983112) (lf 5973385289) (lf 5973385289)) (node (lf 141304224719085) (lf 140746615816200) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5704425477) (lf 918839888039215168) (lf 5704425477) (lf 5704425477)) (node (lf 1548349) (lf 8265105209906579554348) (lf 1548349) (lf 1548349)) (node (lf 1585320401323098192) (lf 1130534358286712852) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522845) (lf 7231916388498450808846) (lf 3522845) (lf 3522845))) (node (node (lf 1351843) (lf 1144052856904466556) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 7896107282434980642868) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577847527) (lf 96767425773616) (lf 16577847527) (lf 16577847527)) (node (lf 3359067) (lf 7231862349700968775702) (lf 3359067) (lf 3359067))) (node (node (lf 26941055082509) (lf 918821191039942686) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 9371909865326282195008) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986913395) (lf 1130538760896692312) (lf 7986913395) (lf 7986913395)) (node (lf 900806791725080606) (lf 1098968476817080356) (lf 900806791725080606) (lf 900806791725080606)))))) (node (node (node (node (node (lf 548871) (lf 107212987596830) (lf 1071946878650286116) (lf 548871)) (node (lf 90673421238059478307651596) (lf 963857187447930910) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 9298077857433082495048) (lf 112713566560397) (lf 112713566560397)) (node (lf 13724936101522781667380) (lf 1130534363923857512) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 9597722763) (lf 864786796906020910) (lf 1044942872669372484) (lf 9597722763)) (node (lf 3557072917) (lf 117659019165780) (lf 3557072917) (lf 3557072917)) (node (lf 15101272265) (lf 698140415009931276) (lf 15101272265) (lf 15101272265)) (node (lf 9445872513899808129212) (lf 1153049057083326472) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 98966046916740) (lf 963875879145463872) (lf 98966046916740) (lf 98966046916740)) (node (lf 4094074925) (lf 9372080991117006307372) (lf 4094074925) (lf 4094074925)) (node (lf 17248821465) (lf 738675561106538518) (lf 17248821465) (lf 17248821465)) (node (lf 3522847) (lf 882783597659455502) (lf 3522847) (lf 3522847))) (node (node (lf 10773132750418740527108) (lf 864783498035593246) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026930679425286276) (lf 7896125296833490157620) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1621353597059760200) (lf 1130531061630828592) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3539291) (lf 9076536757075279380502) (lf 3539291) (lf 3539291)))) (node (node (node (lf 872488965) (lf 100066833752118) (lf 8707655927592038826022) (lf 872488965)) (node (lf 61026184060967) (lf 963864889532268588) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436448841) (lf 9298122895628379537484) (lf 5436448841) (lf 5436448841)) (node (lf 16577880279) (lf 5460866824533992112136) (lf 16577880279) (lf 16577880279))) (node (node (lf 25840603750411) (lf 1144009973803499566) (lf 8707908145663846449220) (lf 25840603750411)) (node (lf 7986405399) (lf 7895990184446622285868) (lf 7986405399) (lf 7986405399)) (node (lf 2056415) (lf 1130531059214909452) (lf 2056415) (lf 2056415)) (node (lf 9408965512754617893054) (lf 7969732107153134878732) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118209782145159) (lf 963880284506996808) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592287) (lf 9297978763947629002798) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 1130538756467507222) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 675621312663830548) (lf 3359023) (lf 3359023))) (node (node (lf 8412526037914533249156) (lf 8264916051025648255006) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333745223) (lf 864791189650931766) (lf 57730333745223) (lf 57730333745223)) (node (lf 8389501035) (lf 1130531062973005892) (lf 8389501035) (lf 8389501035)) (node (lf 3457393) (lf 8781532967083465801750) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221601413) (lf 138549740724348) (lf 1153052357631524902) (lf 13221601413)) (node (lf 8781505959783715651726) (lf 918833291304992820) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762089264516544363790356) (lf 1130480481410842632) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17249001717) (lf 7231799291609604079624) (lf 17249001717) (lf 17249001717))) (node (node (lf 96217938911367) (lf 1008905279020490804) (lf 1108015258624950342) (lf 96217938911367)) (node (lf 450613) (lf 819749695819005996) (lf 450613) (lf 450613)) (node (lf 761933) (lf 1130531059349127182) (lf 761933) (lf 761933)) (node (lf 3227907) (lf 972854491232206860) (lf 3227907) (lf 3227907))) (node (node (lf 1261056275651919880) (lf 1135019264605519939) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 17114325167) (lf 8265060175009817395246) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 1071946881670430756) (lf 7315693605) (lf 7315693605)) (node (lf 3547567) (lf 7231871355800711905300) (lf 3547567) (lf 3547567))) (node (node (lf 8486285992611741450374) (lf 7527082316872943042590) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595131529) (lf 963870381587464246) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930598572) (lf 129752774836294) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3391869) (lf 9003083047152732979222) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9597689991) (lf 918841537910636588) (lf 1107982273275887664) (lf 9597689991)) (node (lf 11879686313) (lf 105564391243840) (lf 11879686313) (lf 11879686313)) (node (lf 1108004270019068054) (lf 137997836746760) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1040507) (lf 882780299124572168) (lf 1040507) (lf 1040507))) (node (node (lf 12013707411) (lf 1008906378532118582) (lf 9076861052532334362712) (lf 12013707411)) (node (lf 1564851) (lf 9298059827641410191404) (lf 1564851) (lf 1564851)) (node (lf 1827031) (lf 137998641971220) (lf 1827031) (lf 1827031)) (node (lf 3244301) (lf 6125057700878335901710) (lf 3244301) (lf 3244301))) (node (node (lf 14966579351) (lf 1135024764781297750) (lf 14966579351) (lf 14966579351)) (node (lf 680003) (lf 9297978767246163886132) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 1062940781927301158) (lf 7047274567) (lf 7047274567)) (node (lf 3490125) (lf 972858889278717972) (lf 3490125) (lf 3490125))) (node (node (lf 1044931881915957384) (lf 864777995511398430) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1679437) (lf 918839882737614912) (lf 1679437) (lf 1679437)) (node (lf 7449976937) (lf 138004547862608) (lf 7449976937) (lf 7449976937)) (node (lf 774708756708950046) (lf 1153018272636338212) (lf 774708756708950046) (lf 774708756708950046))))) (node (node (node (node (lf 1204357) (lf 1008895937332641822) (lf 8560262117887677497380) (lf 1204357)) (node (lf 130304007577765) (lf 8265105202209998159902) (lf 130304007577765) (lf 130304007577765)) (node (lf 990904631520952460) (lf 1144024264971288648) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662517) (lf 1130534364192292972) (lf 16443662517) (lf 16443662517))) (node (node (lf 5167489035) (lf 918829992434565166) (lf 140750642266180) (lf 5167489035)) (node (lf 99517816152213) (lf 1008923975550238806) (lf 99517816152213) (lf 99517816152213)) (node (lf 761931) (lf 747682759690207244) (lf 761931) (lf 761931)) (node (lf 14093884496544902529086) (lf 1153055654153191432) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3691175955) (lf 1008913531800387648) (lf 3691175955) (lf 3691175955)) (node (lf 8389107757) (lf 7527082325669036064814) (lf 8389107757) (lf 8389107757)) (node (lf 827459) (lf 1130511268676403222) (lf 827459) (lf 827459)) (node (lf 3260709) (lf 1044913185855422478) (lf 3260709) (lf 3260709))) (node (node (lf 88255274414894044026257412) (lf 963862689837924382) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027664485213765386246) (lf 963869282075836468) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241481) (lf 1098975076504469552) (lf 15638241481) (lf 15638241481)) (node (lf 3440993) (lf 747680006213517334) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409392645) (lf 109964250382408) (lf 882796791798988838) (lf 1409392645)) (node (lf 34637770711055) (lf 810743601713020974) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 9372081008709192351820) (lf 1728595) (lf 1728595)) (node (lf 17114783927) (lf 1152998479547695112) (lf 17114783927) (lf 17114783927))) (node (node (lf 1215997190170861578) (lf 864790095440904244) (lf 118753162035270) (lf 1215997190170861578)) (node (lf 100617327796375) (lf 6715425585324827770924) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728667) (lf 1130534357749841932) (lf 1728667) (lf 1728667)) (node (lf 17249067233) (lf 1153012773467504652) (lf 17249067233) (lf 17249067233))) (node (node (lf 963870385950048390) (lf 1135017065582231619) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341879) (lf 864786791604420654) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 792723704772952100) (lf 1990891) (lf 1990891)) (node (lf 3277113) (lf 8707538824106122330132) (lf 3277113) (lf 3277113))) (node (node (lf 10847144912193109418018) (lf 6715398556030482104350) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729796874309) (lf 9371810780636921724982) (lf 57729796874309) (lf 57729796874309)) (node (lf 8389500973) (lf 1130534361507938372) (lf 8389500973) (lf 8389500973)) (node (lf 3228021) (lf 1044917583901933590) (lf 3228021) (lf 3228021)))) (node (node (node (lf 7231862348606289805445) (lf 783720896249823267) (lf 8560172052492199690288) (lf 7231862348606289805445)) (node (lf 35737416622125) (lf 1135006073419169844) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426915254343) (lf 1130485978969063432) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249001689) (lf 8707538817509052563464) (lf 17249001689) (lf 17249001689))) (node (node (lf 1171597) (lf 1144013272338382900) (lf 1098997064119550032) (lf 1171597)) (node (lf 516157) (lf 9371765739143089799212) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 698140415546802196) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 8560262104693537964044) (lf 3416479) (lf 3416479))) (node (node (lf 4093812749) (lf 1144026468625399884) (lf 4093812749) (lf 4093812749)) (node (lf 1441187619047702576) (lf 1008901980485746734) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906709733) (lf 140754334023716) (lf 15906709733) (lf 15906709733)) (node (lf 3293509) (lf 7969786154746709934100) (lf 3293509) (lf 3293509))) (node (node (lf 92919941079177) (lf 9297969747952281223198) (lf 92919941079177) (lf 92919941079177)) (node (lf 127556839309448) (lf 8265105215404137693238) (lf 127556839309448) (lf 127556839309448)) (node (lf 1135037413527748780) (lf 134150821412934) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3506557) (lf 747687703466000420) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11208351879) (lf 1008900885470511148) (lf 1153040263674527792) (lf 11208351879)) (node (lf 1466419) (lf 1144019869743693888) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 1130531058946473992) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056427) (lf 74772159971336) (lf 2056427) (lf 2056427))) (node (node (lf 1220629) (lf 1144014371850010678) (lf 8781713156148537688168) (lf 1220629)) (node (lf 1466539) (lf 8265060173910305767468) (lf 1466539) (lf 1466539)) (node (lf 1826975) (lf 972858891627593748) (lf 1826975) (lf 1826975)) (node (lf 3244303) (lf 738668409583337486) (lf 3244303) (lf 3244303))) (node (node (lf 1843393) (lf 1135030262339436640) (lf 1843393) (lf 1843393)) (node (lf 1613893) (lf 864790090139303988) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 1130537658029604902) (lf 7449927719) (lf 7449927719)) (node (lf 3424597) (lf 8560262109091584475156) (lf 3424597) (lf 3424597))) (node (node (lf 11745468587) (lf 9371810767442782191646) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 9371864829330008408128) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944113) (lf 138005084799056) (lf 7449944113) (lf 7449944113)) (node (lf 810737553727979550) (lf 8560172045895129923620) (lf 810737553727979550) (lf 810737553727979550))))) (node (node (node (node (lf 1335431) (lf 1134993975838007326) (lf 8781695104366632828964) (lf 1335431)) (node (lf 8707709976289488486564) (lf 9371954882630858309662) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472097415308) (lf 9298167929425630068808) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16443547829) (lf 1130538762238869612) (lf 16443547829) (lf 16443547829))) (node (node (lf 9887797121270128132100) (lf 963865983540813870) (lf 1098986069003206724) (lf 9887797121270128132100)) (node (lf 1098981675319574692) (lf 1144037461929738336) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12765696389844770111562) (lf 1130511268005314572) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 141304358953199) (lf 666609716033650700) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 5838921751) (lf 1144019866924638272) (lf 5838921751) (lf 5838921751)) (node (lf 16980123837) (lf 9297969756748374245422) (lf 16980123837) (lf 16980123837)) (node (lf 876611) (lf 972862741730230294) (lf 876611) (lf 876611)) (node (lf 3211559) (lf 8707836058382994440206) (lf 3211559) (lf 3211559))) (node (node (lf 99517145063557) (lf 6420241643651337650206) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646665) (lf 8265105214304626065460) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 140754334122032) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3539297) (lf 8707655918795945803798) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630683653) (lf 11275624532) (lf 1044926379994955814) (lf 4630683653)) (node (lf 131403519221927) (lf 918829992770109486) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309182611) (lf 1144037459110920276) (lf 16309182611) (lf 16309182611)) (node (lf 140204310421719) (lf 666607516339306504) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1171595) (lf 918841538447507508) (lf 135247849717830) (lf 1171595)) (node (lf 135801968320663) (lf 810742496564248620) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 1130484879860072462) (lf 1810525) (lf 1810525)) (node (lf 17249050817) (lf 1153018271025725452) (lf 17249050817) (lf 17249050817))) (node (node (lf 188437) (lf 112155823800387) (lf 188437) (lf 188437)) (node (lf 12953575607) (lf 9371810776238875213870) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 90170355925028) (lf 1990819) (lf 1990819)) (node (lf 3506491) (lf 7231862348601457147924) (lf 3506491) (lf 3506491))) (node (node (lf 100617059377319) (lf 783713202218582046) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259970569) (lf 8265042165009354391606) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639757) (lf 140750642962500) (lf 139104127639757) (lf 139104127639757)) (node (lf 3162487) (lf 1062931982679932950) (lf 3162487) (lf 3162487)))) (node (node (node (lf 2617319431) (lf 819749701120606252) (lf 972874282441424944) (lf 2617319431)) (node (lf 1369129474381430828) (lf 918834390816620598) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 65426780905495) (lf 1130494775062216712) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443580633) (lf 7969732104954111623176) (lf 16443580633) (lf 16443580633))) (node (node (lf 1155209) (lf 900819991971561526) (lf 1071984262045827152) (lf 1155209)) (node (lf 1007679) (lf 7896071249239915102252) (lf 1007679) (lf 1007679)) (node (lf 8523620447) (lf 1130493676355878932) (lf 8523620447) (lf 8523620447)) (node (lf 3547567) (lf 1153051256375050252) (lf 3547567) (lf 3547567))) (node (node (lf 156136825651212) (lf 123151745450051) (lf 156136825651212) (lf 156136825651212)) (node (lf 12953559217) (lf 9298167915131978907694) (lf 12953559217) (lf 12953559217)) (node (lf 16443613413) (lf 1130511269750145062) (lf 16443613413) (lf 16443613413)) (node (lf 3227975) (lf 1153018271562596372) (lf 3227975) (lf 3227975))) (node (node (lf 128104447402121) (lf 7527091324072197799966) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 9371954895824997842998) (lf 1663051) (lf 1663051)) (node (lf 17114718443) (lf 17181139014) (lf 17114718443) (lf 17114718443)) (node (lf 3408255) (lf 7231916400593078714404) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11342520455) (lf 1135001672419401772) (lf 9003074054247129382960) (lf 11342520455)) (node (lf 16308936883) (lf 1008916278968844360) (lf 16308936883) (lf 16308936883)) (node (lf 5973401673) (lf 1130534357481406472) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050675216444) (lf 972852292208951304) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 434197) (lf 900825483422752832) (lf 9076897092324469669996) (lf 434197)) (node (lf 2056363) (lf 1008900880974118956) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348696) (lf 1062934734143586324) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440925) (lf 9076536752677232869390) (lf 3440925) (lf 3440925))) (node (node (lf 319523) (lf 1144037463741677664) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 9371810779537410097204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 1130511270421233712) (lf 16040927463) (lf 16040927463)) (node (lf 3424599) (lf 1153055654958497812) (lf 3424599) (lf 3424599))) (node (node (lf 15772016811) (lf 8265042151815214858270) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 1144019866924777536) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315529777) (lf 1130531064315183192) (lf 7315529777) (lf 7315529777)) (node (lf 878301993499017246) (lf 972867685371658276) (lf 878301993499017246) (lf 878301993499017246))))) (node (node (node (node (lf 1335443) (lf 1144021518340046878) (lf 9076861023945032040484) (lf 1335443)) (node (lf 8707709976289488437388) (lf 864785697729937452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130856783528078) (lf 1008918473160163404) (lf 130856783528078) (lf 130856783528078)) (node (lf 69826975260727) (lf 140754334629998) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 13758472325) (lf 1008913530592428078) (lf 8707836088069808390212) (lf 13758472325)) (node (lf 1098981675319459988) (lf 7084333445201925619756) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056413) (lf 137998105182220) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106334) (lf 6493992581253686394892) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 118209782145171) (lf 918844288233209928) (lf 118209782145171) (lf 118209782145171)) (node (lf 1135012671898681516) (lf 7527091332868290822190) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892581) (lf 1062934734277804054) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 1153052356020912142) (lf 3326247) (lf 3326247))) (node (node (lf 125906229436549) (lf 7379472335485979164702) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 9371954894725486215220) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 138001863278660) (lf 16040943819) (lf 16040943819)) (node (lf 3178857) (lf 882787995034877974) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11074084997) (lf 123156577386531) (lf 140748629082150) (lf 11074084997)) (node (lf 131403384938639) (lf 1144009974139043886) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610181) (lf 9372081014206750490710) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310323383) (lf 1153002877594271752) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1302671) (lf 963869287243235380) (lf 140751984590918) (lf 1302671)) (node (lf 1107986125593821334) (lf 9371756731943835041836) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 794717) (lf 1130494775464869902) (lf 794717) (lf 794717)) (node (lf 3162371) (lf 972854491232124940) (lf 3162371) (lf 3162371))) (node (node (lf 172041) (lf 1008918477656555596) (lf 172041) (lf 172041)) (node (lf 12819292335) (lf 9298059828740921819182) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 1044925281758674980) (lf 7852597349) (lf 7852597349)) (node (lf 3408193) (lf 8560027921910960783380) (lf 3408193) (lf 3408193))) (node (node (lf 127005875364007) (lf 9371729702649489375262) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 7896125297933001785398) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127590573) (lf 118757658394694) (lf 139104127590573) (lf 139104127590573)) (node (lf 3449251) (lf 1153040261929697302) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764852231) (lf 900814488306475052) (lf 972874282441506864) (lf 4764852231)) (node (lf 106114751783081) (lf 1135007172930797622) (lf 106114751783081) (lf 106114751783081)) (node (lf 135804250415255) (lf 1130511267736879112) (lf 135804250415255) (lf 135804250415255)) (node (lf 135256306680024) (lf 747672310303211528) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 96766553849992) (lf 100061195821110) (lf 140753326932048) (lf 96766553849992)) (node (lf 1548467) (lf 7527172396562072010796) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 1130500273425743892) (lf 8523603999) (lf 8523603999)) (node (lf 3293449) (lf 6124994650483552600078) (lf 3293449) (lf 3293449))) (node (node (lf 1288081174635470870) (lf 139646433132611) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1153027620231151792) (lf 7379517383576880857140) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443547813) (lf 137999850012710) (lf 16443547813) (lf 16443547813)) (node (lf 3457353) (lf 8781532965983954173972) (lf 3457353) (lf 3457353))) (node (node (lf 792726454291169416) (lf 9297978755151535980574) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13758980235) (lf 7896107289032050409536) (lf 13758980235) (lf 13758980235)) (node (lf 140203773452463) (lf 138003205521488) (lf 140203773452463) (lf 140203773452463)) (node (lf 3539327) (lf 8560081973902582349860) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13490266249) (lf 1144021519279570988) (lf 1153052358302613552) (lf 13490266249)) (node (lf 1482805) (lf 963882481718313036) (lf 1482805) (lf 1482805)) (node (lf 6510288969) (lf 140747891343368) (lf 6510288969) (lf 6510288969)) (node (lf 141304224653501) (lf 8560262102494514708488) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5704687637) (lf 918839882200670272) (lf 5704687637) (lf 5704687637)) (node (lf 4362575925) (lf 9298122878036193493036) (lf 4362575925) (lf 4362575925)) (node (lf 15101321433) (lf 1098963531162615828) (lf 15101321433) (lf 15101321433)) (node (lf 3359007) (lf 792711605111881742) (lf 3359007) (lf 3359007))) (node (node (lf 1368227) (lf 774711505488019486) (lf 1368227) (lf 1368227)) (node (lf 125907840311429) (lf 8265042163909842763828) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 138000521101360) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 738672806958759958) (lf 3391835) (lf 3391835))) (node (node (lf 59926672416805) (lf 7896125284738862252062) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827885064449117683724) (lf 9298167925027583557696) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577896691) (lf 140754334449752) (lf 16577896691) (lf 16577896691)) (node (lf 900827138461597726) (lf 140748494782500) (lf 900827138461597726) (lf 900827138461597726)))))))
set_option maxRecDepth 524288 in
private def p35438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x384017800aa4f73f3c06e80d11fb63bbc1128a55146a47e419f82ef048149e60688eeea4ef0b841205275854e188a939c2a3036549c62058388a4d30da40239268a4df48f491791e4a4db0f6c20f51e582ee4792935c363055a484c925922fa45e1d6a934c40b0709499e27384b4a483490438f52658ada0e42931c6250a710ad602c923c85630ac415a82faa4c3142c8e6525da4ba400a92fc73b0f791d3e0bf81c88d931b243a747b78f561f043db525d88d2496e32c900ca48f154c9235259a012194c806525782ee015c8f2c57323c949562cd85c8a4930d8401683768dbf0164924865100ea402c36f82a50f121c749255253889a0a84097524786d2491a928d23b2015493e37a8700a3a307dc17d474ba3a21d2a926c02d2439491e0259246a49705dc2ba81b2a49300940168feb06d2154c923c3c3070d491611281b0a4871d6c91781b0a4831cec3ae8698a47f010c8d7523d86c615c42278392a47719348065183846e460a91cc5fd0c45444e0068019222548de8a48754a46b04ec7c05233801a48c600a8102a45f1e2438e522da3e61d22910d22100e948ae29e8586a453488c2c352278b0e48961c89223a37e1e7a910c0291e7603940128102a43f089c0d8521d86c2152421f8376a4371b8439d875d072111a60a29000871f0d8c1c7446788ce128c23452198bfe157429c52178aba470a90ac3692225481e1569206a42715c422b8392a423059c8fb520f8f121b7a160c06901010afe15f82e7058146ce0ba91b2a40f05dc903520d82ee08940d880a90f731c64377c7b90ddd482e007800d02514826006812aa40f15a403081b2853f18b4317812c85370a7c16f829aa40b139c2305153868e454a098c49f09320d0c351412d8262005409651858c5e46120d0c17d008a06822e7c3db0835172e2e785210b95480e10392018f9a1c963d48724a3ff159c2c351fd8ac206a28fdc59b0bc947e619f82b8a3ef039409551f58ab244e28f9c7c10ea60e420c5c1750062080c0c551f181ca041a832d06320ca179c83051ef82fe072e2c081ca88070ce420151ed86d2132c1c451eb8fbe1ce616d87470e7147a61b485610711479e0c081f100451a5e34b85e4a39b01648e651e5854a06ca8f1c0170a711a662ba839186c60e4211cc2390d3217928f0c36300ca0e4a8efc70f0f631e943d851dd84e60bea8edc04b020547660bf857f0a71475e3a286daa3ab138c20d51d380ea1c2e38591d18f861b728e7c7450f3d1da68df8768a39b0d8c1c891cb80ea1d4c3e086daa3930ef41d18c62a38f07bc12051c5850e34023dfc7cb0edf1efc3b751c386d20f143e3c041070d1b3e3e386cf0f1a13da339c4bd0ce50dd61b08374a3830d8c1c651bf8f821d4a8dec4a10966103a8ddc2a514a946e60ba818a8ceb199433a46738cca19ca8dbc3610a820ebc1ba51b58dce1c328d9c2870a8600d40c651b18a820ecc2c351af81ca040a8d6c4f106921a92359c6b309ed46ae33584e90c821a8a8d4c32d0222057a8bec32522f9469e18785b50cf1469627c86b3869e1e4c3ca87428d0f19ac19e84e50d661a8c2be8317099a1a1c2cd8108a34713948d1440383de096c12343ff87fe123c20151a38cd61acc8d0c33d0d49467e22e919d8da21c0a8cdc4f7088605528ccc4cf0d0d465e1f0866f09da175c35282e90b45042633486850d0e17fc2ab8538820b04140078108a32b012c1c146c580161b1436151938cd6189435184a30c01464627c8693231f1f4c3c546f18f7e1bc28c6c3470d4d462e2a98380a31315540e88596a30f150c0c5518586861a828c1c17f0af607540e3518184f60bea8bfc273057545f6182834ea2f7012c08351798f821e7a353c66b0d4d1cbe3d2872e8f670da40be804d00451b2636487b2a2ef45c43d051758ac201341c251738f121d3a8b8c7c30e1545be07382faa2db039402487138526041a366c6cd0e2502260a68088a2d7132c8b4c3db081d455626484bf16051bfe8aa86fea2cf174412346d98dfe1b643c584f8a2cb156c2e451638cd6072c2bf85810d4d45862c081c8a2bf05fc0e5515d81d604a28adc0e5025145660f78259048d455e0658246a2ab1f543c547798ef213e28a9c66b09da178c35251518d5e1ac43548bfea29f1d34373c7b90dcd4536265840ea29719a434351498f861d2a3b9c7d50ee5451e37a878c8e471f243914779a2221e323bbc7950ef11b463688776a28b097c1af51438e9e1e243885141899e105289fc315225d44f62ca86608d4319ac350513b8e961f0c3d051398b36171a89bc1ef048506560f785c1032a085a89ac6d50f9d1e9e04585a5225d1b4e36987a6a2430c3489051338fa61f12898c18103060bea897c1ef043544b61ef84b4a22b199488a512b8e7e1bd63e486f4a2530644893c319042944961b5836d0969448e218845ca24313242d78678a23f09cc88ec1ef06320bea88dc4c902a94466888873ea22f0c941918b1ca22b132433b51138aba0e1a3ccc7090e8b1f0438a46d78dae1d12360c6c10f321472395c7a90e551c9e3ea8726a2231f243e3510f8e7a44363ea86fea2171f74382c7950e091f4e3ea87d2a213022c10d510785be0aea882c319042d440e1a791018fa61f5439e46d58daa1bea87fc4bf0606055227ec4d9064e057a27dc4fd091613ea87ec3e10831) (ReplayFast.packedGroup 6 0xda490c479380ca49aa3c4c36324251e1e032925e8f0b05d48c347838cca469a343c687234519ee332867a831305d40c4418f82ea063a0c3c175030d06360ba818c86e70d841b9437986c20de20dac177036906b60bb81ac87270d8c1c941b182ee06c20d7c177035d1a3e333868e8d2b199c34a46918cce1a42346c6670d19065612c81948e8f199489046778cca19da1cac363072919e633286788d27199c34947078e8e1c1a37ec7470df91cd63ca87348ecf1e543c9473b8f2a1d9a365c73b0d951b8639d86e08eb71e243ad46e98f121ba23b2c7a90ec91d7e3d4875e8e671f2439946c78f921b1a3b0c7d50ec11e063d287ba87b31f0c1ec46e58f861b9235fc7c10d7d14763cd851c892f1e1c24b477f8f02125a3bec783092d1d863be84968e6b1e1424b47338efe125a1ecc76107b10b6e39a82da8d8f1ccc16d400b8d8e002a35fc6bf00151b2e365800aa32b14bc2e3518d80be49928c5c06524950ad61d482b4a31305f48fe418b8a8e062a34cc0650d3145e63349198a2eb0da48ca51618cd6468288fc369231544562bd91888c0319b4300469f8cd61a7a351c66b0d451a9633586a4838f05fc0e341c582fe07120d4c17d0351069e0be81a6834705f40d141a582fa06920e1c17f03850e0e1b4838287130da41c445a38cde168a342c6690d091a0e33486828d0319a4340443986da10e20b4c14902d11a263348688a01b0c4488a438586d20e121c0c3690701402e0389160a01313b48c65007868646aa802c66b235940061b491749feb017c0328ee69cab0bbc17482ba839339547fa81c900be49e21c6c56706c648a41c647c786d21f1a7f5c29123e13f6e01e91ae9f9f4a743a44f818bfa1822059c0b300453cee33f86bc836715a40bb91cf0365087e13f810484330864170821e9d4b03740f04715810602b2375c59b0b890e1e2b3871522f247fa0e4d2b30dd640049488e55070e07247ed8f3b1f0201a47fa85670dd640041d385ef200e00f407287150f821e7c2c3922b236248ec806853b200a3fac804867d0b360da42e3810724e23a9279dc6eb251d1eb62ac92688e6f0cfc88f46eb9caa4a340e48ff51caa1eb41cb839d0e6e3faa1c3c1c91fea39547e7806b0dd60e5c1ce8feb06d2010404081d3070e3f6a777c0eb025d1cde020836903920e1e1c385590bea401237dc6fb05b61e5439b46eb9f9e1bac79d87ad200204f495b8f809d4b0c648f382148f5b4a4c0e492b11fe91d4e13f81068dd73f3c72a8ff5039204dc0a18f8120024a4c3a981cb056e117c110812d23fe05640b1879f1dde1f0406b86eb25363a923a9d00b201a050c80081c91fea159c1b18e550caa141c804828b247617f43d0879f0f861f043d68753254a0e4c7f5844d078a122238fc73b0e3d1c560bb83630e2a1d4c0d9925307254ae6226812ea56f39548008ff501ca4adc3ad87890f464a340e483a70ace46c48ff923b245617bc7f5853b2012401480383690b3645ec30791d8a56f395403581c9074e159c1b18393247a113480582b7025d4ad61ef8412a567037472a52b18ace489a949ce55039214ec2a09292a55f0f6c20950fd8b3643f2956d1e5239f473c2c3516182fe0adc8b052ab895611aa910c3db0831395672a81c924420eac7fa476d8f921db292dc36324b50dde1b08376a52b05dc0d9527382ee15a49395271808e49c2910d2211fe9490e0bb92650462490a910ce5500b24a54955873b0dc248820e5c07102fe0adc0e5527186d207242b391ff245614ec9389004a5571d740e492a78ace0e4292ec0c50045496e2288392a43f05dc90f52598ad248d291dc53f23fd48962b39224a32344ec8ff518d8bc64632801c4cb25511e7638f851d0e761e72364c0570d911ef626b91908393497472a925b20020724034813d1f0107267fa925b039240041cd8feb20060e5c1d48e55254e3f3c03285752476402c22782a523ca1c7c39d87bd0c4617f492c523ba476400a954c3db09694a9e020842183ae020220ec41d094a108292dd25b20054a962a484450c114a8e0ac812aa5430104040529f8dc602b494ec7c10dd54a6e04180a8a53300f4040529782c604aa398c7d50e620b6a94acf8102763952234c5910a7107260e4846920054a4e8e18feaa4f7036c10e524586320a7291ac17724891b7e271850888d311a40348f81251e01ac03483c900ee3f3c7c082a324f511a67fa8e5508d248d403886df1f9d49562a79254a513142c1c85283888a292292fc2a324951b262b991e50bfa188c92f871e8d8718d415f41c9a4ba39548018ff525121b242ca8589079240040e48fcf01ae3a9406e80d11fb61b0c77741c982fe07240e382b70442402c06b8ea501a23bbc02f925181064a0a364cff50d924a4c7e786c920024944937c06524dd4a4e80081d7010200f4948c1431e751b261b186510cae402c80485fd0d9202040eb8fcf2483019492091e48d930094020803d1fd63cec2a4828b088a0ddc3648608a5133e0494483c9251f04f4800528d81ba3f6a945c31504294a267fa8f8100c604f409b90011e76194401e900b0102075c9358fcea50f18d4233528586d20e1a941d27f24794a061c8927f815a49f63778756a41b12ac25284608d8715d4032817706c6089404181b1241a1c5c38f81590f861cec361875d072611348fb812b1e76)) (q (ReplayFast.packedGroup 6 0x20c0198201229f025c8a78374a35b072405480dd23320f1c7f48fd9072e47a4112805d010600cc1fa80ad0dda45241ba850b23594a862798170a2c705648b181b4a5130fcc8db527187b61032935c34305f548e63ea86dea42f1bd487f4f458ab20e223acc36101060fd43ac8f44a34f1d843794f458e920dca3acd29d0d7e02ac07092a2891301fc05443958f3e06ce8df8698835b15040d940a9839202a40d6806b072a3b743658081007a1222365c1d703a6469c7794395839202a41ca81ad00d61d640eb8081004a010401d857b038e08847f2803d0d9619647a251ab815a3f3c1b94f45826e3d127f2cf7f1efa3a6c02f808307ea3bae94480ac8eb306b41ca80a9039246ac3ac8eea8f133f7c7eb92ad1d3d1d660e480a9072a06b48d5805b03a646647f2926b00b617e490b901d0ae21e2422b82a70caa1d6480c8781247149ae09e85f9201d3f9609e8fe4a42f17e480d864f20393f967ef8fdd0ace035c1c88e9f0eaa46fc8a4879f1a7e3f5c90b8fe5245f14fc2c34d3f806634fa8d5c06b23560204020803b254146ae0e992be835b06b47768ee701523b741ca92ba9f0f15241bb445581ae3a6a0d6cf8701ba02a41ca81ad23564aec09e84550cb23f520d6cf7f1f9a3f64112805b054606b438c86ef015a020c8f4c0d71d4527d68f489f502222ed28f4c117022627527c3c1c91f0e3bcc06e91a78bf23ba27c4d295245e0e4a7c3c39501523a9406e92bd1dd73bac3dc8a7502262622775ca75022e29523dcc4ef068205a2365c137027a3cf21cac0a9072a3b740e4926b23d23bac9238489826e3b621cad26b015207241ca806b0912075c040929900824ac432c9271026e3ce2244d26b03921b2c020848925860e0a1cac1c924d63e1c05486591f121e1c1cc83951f96491c09b8f32872b49ac1ca8f868017002c056439581ba0e523c3c6591ffd0e5632c80a91f12016c7ff85750f0e1c743ad83951fce044c3dc4f87815207249628f87258e016c06b80dd25824adc8d352c78ad215d47fc52c59f9a0e8c7e952c389fe173a960cea907463a8a95bc083235b08948d6526b83924adc9358ef107423bb295bd19b008201ac04081d7224149ae0e480a901ba4adc935805b25820e847e885750f0e1ee438e875b02260e52960c13d1fed46ae02f91ab1ef14afe7c285f91ef54af67bc805d1efe46ae8d58f7aa5770a8c7fa52b79fba0e847ec52b38a160dd2958cf7f07323df2005c6ef001548de01985671a7e48dc1c952ad806634fc2b3922ca54b074c03591a2a5433a6c7c28f7f1efa159c02f8033245a34fa94dc559255d49e62788168a4d73e0c1d08f7ea43334dc69c84b49f0f3e141d18f7e829f0a8c1528f8681530724034814f001e0094020803b007a49ac93c812b02b2486405480dd25263b640a18ef10cb23be2949c05f24d24a34805857b038e088405886ed0dde45243ab83910a1615c47f88eab25230fd41ba528d80be3a747e59229010602ac944c6ed0dde45243ab928906e902a690c814f001e01a40958159025e49e4935803d0076010401281c91dda3a8c7f48f3901060fd406e816d015215ec0e38221251a0dcc3a4929d015d4a3e2a78596a51b11042448ff681530a847768ea31fb202a47e65279a4d6053c02081c9233619640e48fff24e30e647f940a98106017411280a89dd73bb41cc8eea9deb17e42f68ee923463bd2935d21900d2053c007812b0392010436584ef02da173c53b842914e149a602f86990eae1bbc05580b10106089474f525987ea29c2914ce9d07ea3f2a90cc07b029d1b2e3658ff9075e3fa2909d10d02bd48462b481b0a3d33bcc1d18eeca34f3f641d18fde8f73017411281b10f7202c2883c5f90be2405a7fac699245e462a79fd10706bd02a605487b9035934fe1fa91b68bff198c2ff8660924b0b245b246cb87460e647f7414f80d202040349213029e07740eb80d70d9610742bb924b24b11b2e8d7922923d2050c22acff51de23f748d58fd08453017c8d54223a34e1a620a7c06901ba07840bf9211243201a40e4921301ba035c0f09199029e0adc096816d0911053e934836302163f7c7798d3f20363aa479f805f0ae2020c01783910eae1d7437780ad0156088c114815902560384365817b124a11540af8701029e1b1a934c5670bf23f9c774865500be3f9491dc391244648ea932c5590709497e01786c4a43301a406e81e102fe48440e492190bf2403c0a18f3ea4333f740a18f34a42701a490c924b083a15dc9099259891213fc0b6841b025a04ac1b583e104f2007c929c5910ca2195c3008538a497128c255841aa4870cfc15d52299fb23bb47e68f391d4605dc112805d005e020c05686ed0dde1c640d681b10542144c09780e10d894846072921108360dac1f18022a433484c0e4921907461224283901ca433484c24485071ffd484e0e49121233647f62a99284a3d33fd479a8ed923563cca8e7d1110e8d46b605687b9036144868908ff70746403a8d5c6990aea08948d3c75d0e3e06c28d1c237234315fc0e3519ba3363fdc1cc8feca3370eb41d08fe88fab12643ea51999fb217e47fc518789c6173a8b1c2a1025944861dc83a11ff11f5624e841a8f9312fc8cd47c38ad24ab23e0c56d24851eee1e192a08f5301348f447a582fe458a3cdc05324b11b2615286c88f2b) (q (ReplayFast.packedGroup 6 0x431c1d592a6a453009c0298074a43f15840269284a3d3009c03a51ad877a43728d5c41700ea3a2287ac293071202840d44f7da1ea3df487885ed21b9468e1438186a343012c90a51998ade487a8bbc28922ed403e20b8e8900ea431c20b8e8907520e7c80751918a9a0dd27fec56f004e3ff28bbc54b03193df67be9163882e0514744514f8a9a4a42883c56d21f7009c8e64f7d9efa439a80dc3dd0b45406613982bca02f3dd420b813f1d11404e09f8f74a01f04fc85590e7248e3dd27fec2311fe301d48eb81b09fdf15b48e64feb876243727f4c13b1f853a860388ea09fcb105c09d8e889fa3036c83c4fcf874a4372371c6bf0dc6025a7e5c05d256d3e1601881fd23711dfe03082a325291d5e3b7877e882f1d5c20b8f7d8cb243ea755ceab20f13d0e01c839d031a45dc8ff47578eae43c277ac03f01013bc618c912e9dd702842084417882e407c87390c71e8643c41d380d71dd6073c8218ef101ba08a483c4eeb9dea105c80f803f1daa3bac0d383191ef93bae87390c71e8643c41d385671dd6105c80f803f0ac2157c85590f7006648743a491bf036a0b047e14f7d9dea037489790e7218e3d0c87883a71dd6105c80f803f20f23dfc8218f7d1de13dfe03580809efb089451a4f43a18e439c7a183a121b93d0e7788417203e076c2aa8eeb218e037406b90791daa020c7e890f51e7315dc2cb4ef5882e407c01f80dd20f243742fc90f103b63bce2aa81a49dd7431c775807f00f20e5c20b901f007e037483c8e171c260f2c750904304523bc60688f1a9dd7037483c83c71d5643c220bd0dd1dd63bc420b90f1008247f2778c0dd20f20f1c2fc90f09dd742ac01c854d21ce037483c80d101ae3c6c86e8ed5075a07f41fa8083229d3b6601c854d1db23b7614387510d9a063276cc44106ed3aae2fc90dc9d4315ec2aa874f038e069c39b81a49d370ba410d4e938ac2069269cc20d03491e26273926c8eaf437420bc5f9082d1d4e01c87530319105e06e90788823104424e84168e9b15d4032822704451c562a091911a7d1bbe8b483db09321062365c23f0afe457a059c0e5016647da244c23f234111561a082bc836b018c92d40af8c1a14e2054c0af09123b74054813d1de102a605780a907923bcc0e481b50d961152244c0af036a02a40e484890dde3bc40a18fdb1db11bbe1e48ef308ab01ac77a40af836a1e240eb806b01ae15ec0e3822101520f1c1e483970392115402f80af0e2a1bbc753808307ea00cc77546ef80d6075c2bd81c70442035c38a8e9b00be020c01980ad1fca1bbc2288757071d1c5602f8f7d0e2a49f41c740af88aa017c0e481b50f12075c03580d70af6071c11080a9078e0f241cb900b083a460c0578ea72026020c2b89280815f017c3a68d3923ee056405792930dde00cc3ab923d1d5534e669c81431d2534e602f8083006602b47c286ef08821d5c91e8f428e9b017c75092511fe111560da878901520f1c7f481d700d6035c751803303920fd4041858508aa15ec0e38221072e10748c1823d1fb247a47fd859b0e9a3dfc02d8f85087e3ff43298ffe8e9b153c0eb806b01ae3a8c1e38fe91a7234dc2c284550af6071c3a7833f07920e5c0e4900b055e0bec03e874d1fd6039432e81010cfe1cdc2e3474d80660fd479c844106e61d347ff86e70cfe025c0fc85c69efb3fb42288f7c9f0b020c1fa91aa9def0cdc1af4ea989ee1ccc3c6478983923f2c0548397036a01ac77b8f85078a1e247ef8fef00be441c2bf901d00fe035c0e38ea90442020c01983f5015a3f3c1ba85490caa40623c4c05f0bf2035c3c44fd38ab23f3620583889f0b3f2c77b805f036a01ac05483971f9a403c7ef807f01ae3aa40418fd1202e15fc0e3874f044202b43778757071e48f4228901b056e3e127e8c05f231a08ac93f4fcd9dee02a47e5805f039206d403583970ace0e443ab86ef083a15fc03f80d7038e088405680830bf23a7a7e5c1b500d6074c8d1841c9f9309cc14a4f338b02071a77bc0dd2332072274dc13d1d351c567be8ea100b61c52776c1f70a713b9e25184ab083d02c61898296815f02c400280ae9d3b1da41c84759895212cc20d471f8ace1504913451589de05a222acff907923fda0dac1b5039202a406e8ee90a2a3bc41e484548a2b06d477381c9015203747768ee9072e17e47798ef90c9a49bc77b44558bf23bca0dac0dd015207240da8fc908aa3f441e48fd288ab072406e81b51f923f3402f80a9072e11547bc8451071e1d543ab86e50dde14541e380d71f963a7491480830066025c12880ac8a2b07240da80dd1fa63f2222ac39700d2035c22a83c71fa5115674e805f1f9648a4019928d02b247dc79984410eb20dcc28a922c836b3f3402f80a9072e1a643ae871f0aea46b411281b50eae1bbc05881111f9a017c05483970d321d7438f8575235a08943ab86ef015a020c8b18454a4bf035c74f51ad9f9a03740548397235a3dec92f83c71fae035c34c875502ee017c1b192691d3e020c019810d0d89497e05483971f9a1a643ae871f0eae1bbc2ba805f01ba497c11280b1036a458c08892bca4bf037405483971f9a1a643ae871f1fbe017c8d69273257946b634c875502ee017c1b1806901ae49a474f8159010647dc0958f3501c2497a8b1d16301613f368d68fcc9fa717e47e951e98a8a) (ReplayFast.packedGroup 6 0x1fc638530589661284209530385c60bd410d817d1a8632a40fe84b309420dbc20a930310c5380617182f504364bfc65484b309420da420a8da91c024c146a14e019ace371c2ba83691b5200cc29281a5260e38040ed8c71073e4732983c5f91bc94bfe259814b094205340bf802306d2149420a92ff195236a46e38033260e350c0d281cf03a231c470083b72613159c8e6530786d236a4982c1fd10ce4c0e1fa8de4a603016403a52ff894212cc1b4841525fe12842598369082a07fc4339301192a0fcc64e530186d24c0297fc52506d24bfc100886726030fe41fb8d9ca5ff052c64581a5039e311409f810319054bf60ff8c8aa5f7044c0ae52f9812a055a97bc36d08c5167e337859f09694bd60c0817f04814bce25f8f88a5e304740918022a5df135c33384bf0e6506a614981a8a5db07d412352eb86d20dac20646198c22186429c52e989aa135c5fe44a58956129423252e782c24b9637f84f6a5c71f4c8868335258205842e880a508454aae27392ab08454b868498e79073e42c296fc3b1075e3a1a96ed09b1cda0ef485450f18cca43c23dfc4c10c0a19ec3df92db886211cc22452d38602093c96941a98abe06a21f4c49507d2111a96cc5e304894b5e1a382498c5a13a4351424584920ba412252d58c5a4022969c1ed040d4b460db82bea1e343c433c52cf836e4b3672a8242a59715540d452c9a2021a42963c339048507162c081c4a58b0c5c8a5528d84a207b42d88095040d1f2e94687caa5871754960c33509be1a4a95fc3e301114af62ad81a49fd703bc7f552b7898a19e27e8c1ed1fa1459e0529166a5631cc439082048347156c0d152ad8c5e1a8a951c1ed04a2081a3c1c4c50f054a4e35a92918c2a1a12946c76f08914a061f180b7011149fe0d5861d057d49f60de91f8a48f0ca4348521d8616181433b47778eee11728d5c09d2355486e0f7825d0182178c1a38246a363064414a51ad8baa1a4a8d5c0990045460e133819103bd458e1398298a1ef103c87ac559250943c639a87cea1cf446433c50dd863a1ad4863c4cd0d091cee39d83faa15715fc0e250798fa61a4a821c1bd0172090280fc6fd0ee1405e10a855b034d404e18884c90b4a19e2807c191052d3fae30182989fd301bc0114e498a4639227f2c0c108053f3e2d78747240208127e1c3350d223e3e88581609f1303dc0aa4f8785de085a7bec2e9042d100624984009eeb18843484ed58af607123bbc7770fb91cee39d87ce9d43157c0d14e89842a07cc2e24e5d80964992724c52f0b89390e085861d0579384e0db824080c315540d1405580aa018403280631c85018602a8e5d00c2392202ac05500ae01647c7479b8a9a3e1220bc555007e069210fc03922ee450c90e41639d421e6c20b8e8902c60094015802d203e42ac2aa928482c7058c86384171d1243741d28e1300e9058e10f8ea1218e105c74490dd074a384c3cd81630dba1b6c8a49171237e1a641c890430a1607540e89079203e3e1401591772372063476a90f703f20a1c0438f75008648548558f1b86ea0f9c05141b18aea06c2750c79b0b2a058a70ad1d31f09384e20b8e131d111e6e20b8e890f36384e02c90c68f37431c8788567082e3a241d58e13004a00b485580291eea009c76a8391082e3a2487883ab0ace1d6c3d1879b203e1584878922f1d41384e20b8e8921e20eac2b3921b23551b2e03786ca846b150c01586dd0db645c43a28785031a484418381ed04691e6e20b8e8921e2431c1d585670f350b6e01591d3245908d62b4805724224a54138832b046a1cac16d479b80564732389c4e50d45058e20b8e8902c63f3c8634163a18e105c74481631eea00a47be821f045a410c244c575239908be2228f8682c73df4117821f045a410c24480e50aea105c7448057043e058c94b915b089a0a847c444899efa087c116904325763f0a117c21f00da3f92116c06f091108a62b491b0843f08b420b8e891e36014c11490ab005a01d436e9171202e08bc024901f0a9a087a117c4171d12405c09d91af1f8508b611490ab082e3fac7444229a02e384c82184171d123c6c0298e150e26458c873924721e208a480f802b201e150c015856900a61b7436d91710e8a1e140c6879b24224a541388307045a08bc7e8c7310e42081a114ce132086405c02587131daa3c6c2b09285218e0e5c1148fd09d4343d487b47139d4243c480b804b0e26485487b853f082e3a2478d802700a64a142b0901f1fd21b74807d1ad00e93fa620b8e89004e3aae8b8821f843e0632389ce132086105c7448ea121e215a478d839724521b6c3a28053252a483c3d18e13208615a480b804b05463f0c2c380e50a8614fc80f871321ed3a8620b8e89004e405c7099043248e439c86385750752473270bc73d069d384e20b8e891fd2105c744918320f2384c80f802b1d5643c478d8053201e1b748b88145027e439c7ba9247215648fc2a68f851da91d4e2a687529c27105c7448eab21e2385c70981d11fca3a840249012a4e7071c39b874ea4d301242af8293034d496e02383829d57460c755523d8aba0e22916c5431f09460e7be922d21e2460c0388fe59fca3f0a916cf1b082e3a2491691ad082e3a24029923d203e49460158074a47b3df411b857f082e3a240e681c700e23fa2916c4171d123c6c02986db237e)))) (q (q (ReplayFast.packedGroup 6 0x247a66ec041007e00f46ba8d2f1db233726c0c3b91af931662b28586846b33dc6c282351b02362462c83bd1af936260208d75075e35f26c0ccf71b0a08d46ca802519223604020803f007a35d46978cdd1afa3b7469f4d8199ee361411a8025192231646c08d8900e936562a085431aea01346974d8f833608526c4c6dd22e245246c48d751a7e35f26c4c04d009634bc8d98cdc9b0301646bc4235846a3602621c14b020508d60028cf7029a052c6c480230a4e14cc17182f502fa08546c78235072e4a1211acd7d1b0a17b40be8d2f02fe354464880311886365462c805700ea037c05282349b2b05f40bf83c503c220b26c7c4b3094237926c4cd7d19ee36146488005096612841b485250a6235d42078d791a7e0ebc2b391490f4217146ca867d245e363a67bcc91000a12cc0a584a1029a33dc6c4802306d235d46be840f07ea36a46ca86591b0136a61b48d750a62153c6ca85c50cfa363c21f893899d3195c6744d899b12360417182f502fa08542998cf7000a153c25984a11b52379620785c89b530f0c9424d89992205f4697803105c60bd410a853319ee00142a78d89072e17248de83c71af2316402c81330db601d26c4c17d05c60bd410a85330a9e172494291bc9a1b0a94456413382fe35440328575029605243a291bf036a0e4c686844d02660a848c54d678a5217326a1c14518b133de6a18cf718b205146c04cf799ee35d46a18d81007a33742208c911afa46f41fa807b14f933de6a18cf699d319643424c75854a2902002cd6718ea36246488ce91aea33dc0268d2f0406010462c802503161c3438886e7241e36a46c28d7d07ee0ef404b800500e936a61e184b30942104c88f4d438cb2365267bc04b19ba01046a18c5899d331d46488d891ace33a41018cf71a5d350e0a08d8099d331d46b38ce919ef00fc0248c59027e3372674cc75192236241fc85451ace00946748c591a5e0fe42a2818b0e2245cc1ba83b11af933a66978025007a337407b818f0e2245cc07c837898eb31d46b38ce918e200fc17182f504364c446d48ca925fa00f467b8de5094212cc20a83f51bd933a663a8d67262236a40128ca9262a350c0248ce8a62b1e6c3889173262a453c6f2531587623792988c041009631c4674c13f19ed32c6041809698eb0b8c17a821b1ace31d465885f718c932c665884b30942010420a8ce9008200f467082011b8e37b2674c4a10966010420a803d04020fe498385f719d14c1e07c8aea9bdb00f401f82e305e20a549834cb1804a12cc2508c45008200fc01e8415192a4bf46458ded194a32c46e3865719063254650844115d532c66418c8b192a0b8c1788cb09bdb1e1438891732512327263acc75193231d46b38ded074a32726f6c02500b201d436e914922e24c4464585471bd94c46012814b029a1ecc64a85451b8e0dd26f6d2fd2372322a65dc0f919c931d663a85f70bea378263ac2011ace009417182f5043612cc25082f118ea06140ba85471f0a1c2465d841326220d8c02c8e15073e0e946ce8ded00960a74674828d156a023c07886bea62332ec01293110a8e3e1438686e704023854002809707ee36ea988c2e304020bd410d9311262719646eb53119b9e061417182f11b7e0ed46cc804b053a33941468443156d32ee2a38f850e1a1b9c10080251976025c0028e150cae4c069808dbb077636fa980c3a50752377265dc547004a0fdc6e38cbb072e385402c8dba99770f9c88f4c758402359c17182f5043612cc0a584a1029a31d465d93110f6601240cb841526264c541fc9300a62b2ad407b8ce10b2a195c56f83b519d94c4e25084b3082a0b8c3448dc7156a2bc4575860501fe33fa988c07303bd4c3e1ba92e78e9601d265dccfb1ace0b8c17a821b0966052c250814d0f660124030841504020b8c178930e98eb080463a8d6705c60bd410d84b302961284178814d25ce32ec3d9804900c21054987c2991446194c1fc8db6997708b465d52e783a233ee2fb81c8997732ec0418201004a33ec36e86e5012e0fe4973530d81a2091a658ccb1053a11141468ab6a61704fc67252e79a66012c09f8cd498eb359c98585eb18e937a626c92e699f7009425984a9094212bc67d807500b2486267dc13f19aa012c699839f1a6d31d66a38547195a062c38891731bd201040258c75027e33ea6f4ccad004a36b41fc837506f237a463a803d01f233ea6f4c3b11bd14c2e6b382e305ea086c259814b094205343d98049082a17ac6d68cad19f60fe41008a23032e4c1e07b8ab4a60715ec0e35301827e338297fc4b30952106297ed2ff25fa32a297fc1fd0402350a6b3c2e305ea086c25984a11ace362464892ff082634bc1018e0107ee35f297fcc911b120b8c17a821b0966052c250814d02fa1ecc8f98023082a35d41fc8545006635e497f891f06ea01fc3a88c590dc24c0297fc39d073e36140ed8c58a3e7052c0a693029acf359c17182f504364bfc25984a10826052c0a69307040238046e383f706d21ecc6ae8dbb004607242ba80650a4e062c1c28709072e47ca983c5f719394c168eb8074a60706940be8525004538060a5814d10c6219c0114dc79b8e0fdc1f98c949b8f32741fc8d9c9acf0b8c17a821b25fe052c0a68d671c02008c9818da91b8e15d4654817d1a8607f441080310a4e4c141c28397239a) (ReplayFast.packedGroup 6 0x1226046875900de00a4679848900da321c2b4808d00a201d436d87452422310c11391cd1af1310e046806d0276348a244c08d00a236146528d631c0a009c8eb4029811a1d640378cf30052370c6528d630173009c244402999e60234028800d01721c749078075004e00a46218c82817333cc05c8567239a009c67b8c9081731d6405c8005011a01b40378d591a22481c6e9857d1a3e375a05cc0b90119321e0138c869a3f166c34b4cf399e60eac1d28de099e7370c1de8dba8ef31de433c4cbb808a32ea63cc04d18f133a632082c2999315ec9474cbb8ab6084c0d24cad80ce1d62654c0d7011931e610792bc98e300f40814c6d8a9a00e48e991b881a701bc20d4005896612a420d8005019e32a2002c0d318e231b4664808b000a01b463c400581aa0012069cc6d1992022c0694c9d89be0582069c06701a6001264cc04923e5325626483110cf1322e1d2910698f304ec68f4c49811a31b405d8c4898db02943ac4c6187de1d82622c62d08c11e6e01c854d188a1e6a62ec5691f95315651083711449314629285c8988b450c1ba4ae1845a106a3dfc63505791ece07d87be86e71aa4342408d811a12cc25482db81a2106a11ac0d1048104ce1448a1a811b02346328dbb00b22b840998c9d05b631b425984a90832106c11a84891aba322c98a81c8846b02346dd8c6502660b6c636800505ea052c171814d26020e7c11a8d9d0f660852046c00502660b6c63684b305ea052c17184a9029a02341f3837315c2106420d9255042a1ecc6d48c8b188a0fd46cc84891aa9311664c8489191d2b860a5814d1bca1ecc76e4373811a0f9c09982db18da001425982f502960b8c254814d188a0fd462e87b3042a0dca046c00502660b6c636854f0966052c25484a1029a02346228c6115c231443d9840f18ba00cc1cc92ff0b36171420d8c7f0cfa31e42a483750e9246fc34c8c55191707441164c698182037a570c2e305ea061410a808d0266001416d8c6d02962b8462592ff24aa476c8de4ae1896612a420c82e305ea061410a8c45026607f400282db18da153c0a5814d0b3615dc92a85c7237a4c4c1b48ae107860df4634802310d2110c63f867d18f12b860ef8596846b153c570408d800a04cc16d8c6d0a9e0bd40a582e3029a02341d283b1260236643d98215046a372c570c59b19d2171a11ac4b30952174420c408d82660b6c636808d193201640a5814d046a322c3d98edd192a144603a86dd229249841ba423580b200142a7813305ea0b8c0c2802b042a01d436e86db229246fc8c88c950be232b42cd85c726261a64647408d82660b6c636800509660bd417184a1004e08d40c29311042a02342078d9924aa441c6d6408d811a04cc11a82e305ea061410a8ae11c02012c983851119c92b861b482e305ea061410a8133000a0b6c636854f02960534570802302fe14cc2e38511004e35646eb80570cfa38542a58dce95c30b8c17a8185042a04cc025837d15c232ec288c02700b24c5211ac13305b631b400284b305ea0b8c25484a1095e08d410a921900b2009c2a7910700ea351c36d859b24aa46fc98c4235811a009c09982db18da12cc0a584a1029a1ecc20785111b3233cc0e88d5900ae01d436e86db22921d141ba91e50a9208d2679c14d029605f45118835004601240cd8ce501ee291a288c02700b2472c02c814d02961ecc013813305b631b403a86dd229233cc0e8851099e7037c25984a90d320e44285841906ea08b46aa45118d320e449598d54811b4c5c36d91bf0dba04cc0fe81f9004e001416d8c6d0a9e33cc04691070a22351c2cd92552633171c8de93130d3234aa989c36905c6128417884af26264762288c1f90966052c25484a1029a1ecc2078373a4aa1062046d14903fa07e40a5814d1a6e1ecc6cc836106ea14442a48dcf03523394046837299e704cc16d8cf318d94c5e09981fd03f20b6c63691e919e7016402b8d591a6e07448f98049261531b6259814b094205346528c6d1bc2370c01383a506c6016498b931903fa34f40be87b3081e0f3c6d2891b123e0234011804919e60dcc36e807486e7452436280f306e54c666528c6d1bc2370c98b83a50966052c250814d263234f40be87b3081e0f3c56f891f004601240cd8cf301ee2de298cc059074a009c98a531780b20e94013814b029a0fd46d287b31a7a4c569308e14a6230ec49884c878276321a7e1c4df1f85475e03a91d723314c4e30686010c9a1a12988c79b2286453a97ec13f19e53b76013802d192937b68da809699d30b8c2508ce89bcb00ac0138c8a835301240d44da99b520e7c1da8dc3262636fa6d4cd991b4a0ea46d086591b6d0b6e16d8da918ca0e8c6304da985b60ef41d58dba9b1336241db83bd1b39362663283af18b90b6e09982db19ef17e464e42db826633dc0a5814d004e0b6c3d985f91b76367402c8d518a8201d490787a323fd0b6e0998cf71aa2161425984a9094212bc90c82db0bde015c0298dcb1ab233040f4822c9b034c246cc4d51804e4c2267bccf70265350e02c839299ef17e46324cdd8b36476211acdd31bae191c6e74133846a350c67b8d85046a360466e817d02fe34bc6a885430ad2161c3cf81331af1337667b8d85046a360466e846d02960534011836907960da46ba8cf71b0a08d46c08c91096612846be840f07ea)) (q (ReplayFast.packedGroup 6 0x40c14a536181de0a52660c4ed0c563304352535f89ba0cd46c0811926514d763e786d51b294d6e3488d990fad4d667df813b1d054d5e139862f05754d5632981e4a6a74ccc034812ea6a300ec10a534f8fba1c1499d534d833a348a9a5c06b1e654d26035874ea217442c7c351ef83d2078403591eea68f442c960468f8c3a174434753458c5e34ca9a1c4db1f0d4d061a2911ca67f18d461d512388e6448a99ec635024a0af299dc4df23514ce626283f70cf14cde9258462a65b09cc98d87370cda4cb28d6d11b201a03bc8d65335859229723d2c4f106921e92999c27501ca0a52998c3050ced4cbe32086a6a65b09cc39b833f0cde441a098c6a90c5e04c434245a387c2175c2d1529ba24a04223d2c7a5253646f21ffc37107fd021e17382ef010d4cae6d09329a216057a721cda11c86057a993c18505354c9639f834ea647060c9085167a582459c64e53218b4a3bc28acc5e322b14c7e1738294a63b19bc0f982faa6370c640ce93198c2e0a5a98bc5d1014a1e22154c2a904654c563179278a62716bc0f68204a6234af488d530b83220782983c4c90cf1497613787308193032492e5301829609d488e40c789920c4497e81548187031c06152ffa07e0a8c7dc52fda26a4032969d2d325f71c9437c52f980e2071a95ed12b069d4ade192832713750a3e18c82ef051e08523d2c1cb0f4a01bc64852b3890a119a94dc6cb0f4a01c40b45297868649e627686a2a4c70bbc17082f51dd9498617782e1052d030e0618022a4ab2f3c08989dca49b09dc3005237852e0a6402481a490e721bc4398538a46b16bc577521d84ee183c8c95159868e46f40f780cb1af24564805824aa42309d401151ad8c060a7231fc63f23593bb68988eed05f5481e193832313b947e608b845ca3e701bc3a751e384ee0bea8ebcffd0539474e17d913103e614e28e6c36b0831472e0cd8218a37b13c41a486a6a36f177c29c51ad8c7214e28d1c62f2011467e6ca8b90a3230d0417d4d39808a34e28c4c11909ba057a8a7c5ad256d441e29c8feb037e0aea807c2731e353ff6177821c9fd718a4319853888ab09cc22a4fe9832207a27e9c4e7083d3f3e1888fce8f7b0e64912448f8cce1ef21bbc39d06ed0fa624783e89e8715347a1471587461c527e6c05d1ff93e261d192368e3f0e7438f4f87866646b26b5c3db1ad51ece18587b29eeb137497d4f4586123e2278dc319201d3b7601a91a29d2701b494b4e138062453a702c05d24690f661b283d89c030c346d24da189be36826c0c32f1b013796271926c9bc3138c6b14d2f863634ba67bc31119ed18ae276862a9ba7132c9574dcf8072464268fc57d1a3d33260ea8cc8836301940d84dcb898248726e1c3b5249908be01b822e9b7f01a48fb4d7989de35e2643c55d190d36ee0268e92882f076c20b4db1809a46226d6c335221a1f4c26f8da102be187408584649b5312ec21484f89b4b131c97c4da1866a1a426ccc31109921bd488881551fd640326cac4c11b1303e418881549b0b06dc8fc4d8189b63dd26bec4e506861a8a6bcc345019605a26bac4d709ed35ae94d840e810f09d40434ca389aa12fc27b4ca19946328425a47b9824a1ee26b1c4cb0a1135768cf815e85531f4c34782a90e61356626e811302bd355626c866709f21ef43c585d1221a100c05281609a8f0f6c26785c3082534f627b918f0d2134de19f8e129a6713c41a486a29a5f185434140878486091c0438fe89a470c647c382969a230c640c88f87201d33de26481568c571774315869e99e7055c37e87d10cf1339602590f499c3170c8bc4cc18bae14e2656c6d902c13296315926299230d2493c4409880a102425a4c8f8aae33721bbc5670a8247fc01687a10f3e45248df837708e6350a3a9d1710ea5321e02583888a23052c0a685109907320c6df8dbb075a3662641cc831b420e846ce4c8387360e646ee4c4981421712012cc87004a320c6244c87995a32a2014c06500511f0603287c09887035c0ef44af807215348dc402599060092178c01923c500960468025000a4bfc00b80190a9e166c2bb8539188612a417582f1095e189435186530c01310e25984a918861792641c4b3095231b6067841a9887032420d4785819e0232111c0c1048100a62ba8222804b01cc0028029004a0e5c3d68d89004a00a400283970f5a36941d88de08a2305f40228022804b009401487851b4a00b4002814d1b8601646218d3d0426011405183e70a21310e02c8c4300864bf2621c7851b4a1534016814d00ea31b436e81f922923c6a3c2c005091315640238fcc804b00a497f84890f0a0094016802b0bf200140a68c430146084c7a28d328f0b1e149848dba8f0b320c3c286dd00ea016402980cf19811e1600284b309521284257814d229245c46438d81236e0f9c05181f904261e149849218990f3f4c0024c83800a166c04e809f008a010c0238c830dba01d402c930a990700148b88c8319c234cc2a1818d0b920a342ab8db0990745c48a4854106ee4c246728d3701f60632244c005029a35e402c848900ea1b74907914922e21e8c6418c87014636548ff4c8787ce102c6be91b71ae9320e00281f904261e146974489829a1222621c40b1b391226012802d005635d4697840b0426028a014c08d0eb201bc0148cf30912323c6ac91071ad5) (q (ReplayFast.packedGroup 6 0x1f7437a942d8e0a46a4a165469858e2772a2dd46509be519ca2d8bd50d8e2d5aa33c4df15522b2c9a7d34f1f0d516e3948f8704a21c8c3eb4729858e2c92363c5d509be09c4197866704a21b1c0f687d70e021ca2a0ed11b226a1d1a8aac26b1dee0cdc16f82fd05c20c5c18a816b22aa4f9e0db8222a2ab45545cf89cd173a2aec58a84df099216bc7c3933fa26619e28aad33f283a5194a2d8b051c8645549f3545b84a22d64721945aa83b2d5c1288b02a67f4e64a32933f18821e74582533f9c861bcc3e2933f283a2c0a99fd33f0e8e2d5a99fc4df066a17547c387d70fb61f7439186c70e561c1416c8d59267d51964d38a150f3b13249ed87468e531ca434a879d0465513e19986670de61bd4a278730a4ab09c436347b38b5e1eca507ca0f24a944e62a79138a0cf06dc72a8d36a04b419c1529024a8c70b1c4e654618306007c00b812b0585517e2df86130d053a8675081a30d0151761438fe6a8b71f143a353f9867e4fe233ac30703f60a241408674a89700f4a2554598c6a04aaa2bc317066e5082a2ac23120551e76156815e835f04946bc417782ee1e740d7492585962492a29c3050cf1189e313843308c15026a048b72a8a303ec96d544f8fae1ca4a26c6950c3a0b62363c1ed060e1b1aa25c015020d4e9e28f855b274d44f6242913c8cc3075c330532b867e06dc19a84df1b0a4cac15d541fa272166ca0f472383da0c3c33287230d8e0a049895235a46a30ac2d88b02a46b16b491a4ce1863a3382a24c31d0c1a1a12a23c31d05f50a36146911aa88b08542cd94438ab61712a20c48b02a94a6e1a4866b029244c494d914aa87f18bc353529b8b724a6aa1ec5a5043150ee27685390c7e17743535439867a1ac41af53f784b60ce418a93f6a86f09ec15d543584b206dc19f9136a867509c5f94437886e1802a18c34501964bd2a17d10d0fa6459aa16c309283a2f52346c5d10d1950ae12c81ef019634da9e3c4db278d50a6185914ea84f4fa489a8dcaa84b136c5cb5423a7c21f5aa03c17d02fe078216cc2d904de501aa10c6b706bd507e28f85e4a83b03dc88d5419a21a1f4c64e92c1014a5062a0dcca5265f133c99754198ba2092a8a2c33922894cbe2de86130d0145e61a1932e815f133c8bc86850b6e16f405754178b22079a951c6a92689369695192fb1b494e4e9c98b25065e2d62a0ac34f221e4622a09c59503cd4b3619f81b704be504c38287dd1b424b0430e85d12599504e12f833509be32740af80a502165036a068d36a8230d0c317940f8d621a8a79fc3370d6218bc79f531586864c52a06c2ef1b09502e1a1862f0d6249e2a04c2c705962eaa9f0c31127c1501e15d81ab0465501635891528e73174430e868c8ceb1ce43e88674a7f708542ad93faa80706f412042af855e0902a00c27905f54ffe0f7912f27fb085c0228555034d4fee01f81a6a7f344343e98e4305de459a9fbc1ef0f4e1f5c3809166a7eb4e1c5c853f38aaa08629f8c5e90cf14fbe2d28410a7db180c32e53eb89923d128f9c57b23e50a36146900ca7d30c2426180ff02a91e9e18884c90dea44443d35167866a459a9f3c6f31e89462619691888f4f33dc3d38678a7cb29341638a5ca77f0d149df53e38dea05529f0c6f52222446c145900ca7bf0ce41af53dd84b60d7a9edc7cf0daa3d12305c4df02bd181e022804305291436305850d0c0d46de18082048bb317648db53d98a8606329ebc31b246e1a2230cc31b002618649eac29900920a5a9e9c4df066a057a64ec33519391efe08587bea66b4cd453553d189e2032c9e7c3db0bc6107a99bc4e7266d283e08b8111141d4f362e880a504894f2e2ab85c6a57f07d495f527d837a49f40368244a403480433a4f8fa5820cd426f8f8ea793156c2e353c78c421a529e2d3910d25441e13986170c1e441a8e8c66f23a14f0e2ed85e10a714f0629485c685571f4c9bc8667065a44343e98c9d0556029439881eb048d0486090811b00454efe0658d79276e4ef60388240a7770a5c9dcc049235d0aae19784df1b420aac0af51e38cda478a9dbc247048215fc3a74373863618541b953b5886a12d2880d10127670c041a7533d86824cf29d8c93f1286008a9d7c9bb16b24cec5924e4389be0cd488687d31c854ab61a192aca75b0a542af8298a7570d0415d519184e646426aec4dd08e635729d4c4c50b5a19ea91bc2970ab648da9d3c1e103d201ac8af53a581d2040a9d1c7dd0e0a3562103d2fb040d0aa6199872705514e86194834ea4bb0cac92e539fa70e2bda993c0ef264d4e762758168a73718bc15e53998cce19946205397869e44ac9c35395a2320d3a9c9c32b06662f5a9c8c6d50fb94e3e1988333142d4e360f78259042d4df62eb937ca70f130c9c3538b89864e26181938781f205529b0c18526c14a6e3348d33200a13c42be929a9efb3df41af538587121ea40238214a6a30c640cd9350a707004c9c0c02102054dfe2bf85e48d4b13b435286a30bae18fa9bec5dd0c314dee26f833504e60aec9b6932b8c3a042c99553798ba24b029bbc31122354dd62bd81e8a6e710cc313860f249935762188d5ca6e3178c1255329866a137c99492c0a6df0e74737536d84e60ae28d6c31123594dae886933a99e70c442648cf2a5fb4bf467b53698fa636029b3c4e708314d961778214a6c7) (ReplayFast.packedGroup 6 0x2c4a5a8de121913df618a8f7ca193193432886490b1e15542a785530b2202c4a5a853b21da43242d794ad145202841348218a1db0f9c85290ed299a42943028445202a0f9c01c818d0e2245cc6e78f71299e3a0c01e92310101533e1cf90bea99b4054876803922ee450e8a18378a96b05bca5a85ad21d216b4864d0f9204242b410f839b219152d65388a8108fe43a480a90ed0b5e0a245118a4704d2348a8fcd0e9087e42b2058c6490a9e19342c885530aaa163c32880b102de533453c8a9508fe53345418a79084e072486690cf212216c41448371095e14368ef850c816316442c786490a9e1934a6685550ca253440588a8a8567054c8a384f48163533454a84b914f2533c215861d01622a6419e862f0492297c54884d5086213d43c5877323f102c630e8d3d296a40548768335065e28f4144899314be293c6bc82b30161534632686511bc1533e23c8a8aa99b0c5c34154cb82220cb497246b98d721a129f7c78d0dea444467b8c9501164fba927d377249e057aa64cf45249e3562a63c2552765021e13b93c3010d531618282550b5e439c9d954c38d6e4b12a60c5fb0f231b4c3c8462b8d5218aaa5fc3470d4152f62c483caa97716dc80d51eb8cce07b48f58f868f97372c30287caa9730c240aa54b780de4c0aa5ac3331a79521e25c84bd1515517e1819486a5e70c74a2f52bf86124bca21bc0c5257d09f613e843685eb0bd401285a505c6086a1c3c065070d355619a8d54a1e30c1487854b389ce106a971c4df25c502ce03680b2a4a7162c9294779897a1de29a6c551269941e626b907909ed521641988211052521442454b186520c941918b28a95f13bc05f926ca95b11fc23d8a72a9570a5ca54d1a10529529e1868156a7234e4487f54a585ba0af2a43c30d290d528e8be89be9583380456054a189ae136426a8a12a93f44d43c1549d864e3562a4dc07123ed526637a8cf701160c6410d82ef1b3144266cc8cf705de4422a4bc4e708c551e664392608dff1bfc27c51d7a3ae0e0aa3bd4771cd251e473f5495861a0552a49c31b0d1149fe93f87dca0f341e43c5549189ae491aa47c2e705ba0a5aa46c4d706524692a3dc17d28f5522e194848ea913129c2588418a90f0c4456d548586522f3a8c8c1492321520e081829aa903195414c547f9b321e32a3ec30302ad51dea3b909d073e42eaa3dc181042d51e61ce8e70a8ef0eac1db9084a8eb12ec25c8be6a8e712ec25c8b42a8e30c149d0546f8b4a0092a36c1ff03fa3b2aa35c3b5043d51a609d8f94a8cf40041c091750aba0a6aa32c13b1f65518e2a88555052d516e23d8b52a89f11ec23a8bf0a85b0ca48cb541d88f611d4618541b88f630e28ebc04d23ad4fd625d84b91271467e24c919e9a7b135c69e53e586624b929cfc17d02fe079236cc17d273d057626c86d902b94f1e04f8022a78b0cc45194d678a3e359a9d7c327069d474e18c91d2a74f1bd40ab539f82fe077a9ccc6f51c014e5685790cb075639da6e3cdc700094e4e2ac83808c730d0c31c94368dff1bfc0af52e589b24b940af526b8cd609cc93551d78632011c02591d6a70b0bbc170829ca69f01b4037936ca60f12f499852fb897a12ec5f65211a262484417d527f8ece13e28cfc49d0831465e182939526613ad675a82031fb9459e1988de8a2ab13640ae512b897a12ec25c8c20a237398409f8f4e88b3135422c4f978fa644340f7825d067e459a5e7ce0122564eca315c62b09da2f3c2db91969ebf137c88687d30e4e057c34a8233021649fa6d2c329064e285a5e7c0af28360b743514271812a16c46d241a384e2068c9f24723866235620d1d315034609c49f241a3866e1c8c5cf81a3179e0c5c1af4bcf979e0c5477b4bcf973a2aec3a387cf0daa467a0d1c16b139a137c19a826904c62aec58a81a30baa4f120d1c30d27e906866dd81a303421042391c33702d609c45e7835f28ae0c543914bcf866e09341348263152e26445148a3b1512137c18485d503da513c9f44723861228a454a80f7283906fe0df85e104890a7e98992fb223509c6138915309da0cf48b086a30bae09ac0b5835f062e0c5439188c9118a273458a8b9d15760cc47af82510b5e2d94088829f194a3e5c394c591274d1c8e19e835f062a0c5c956824922aa1ca419882c717aa2b2c5e782510e461c046ac5155a8c6277289ec3110dea444467b9307011650f27afd0071dee2e5c18b83151ab22e7455d86fba39e1c02363cf872266453a138c26b22aa05ac138831706be0ba419083390d8e2e7c4e68b65162a137c99d85d50e021c1437a87dd278e1a545cb861d227a2e440828b7f01f24e1c261830d02a62aec04582a519c2517c10d8b89270a16e41b88f5f26fe3d1a363d46b062e0d7c19c816b28d2137c3638ce10df63e1c3eb86f5058e2f042638f448df74ebc5a38701061203dc26393e28d8f519c9a786c7275e1c0437a86faa69f2c9407b8251020a3d5a37dc6fb0d8e4fa45a746fb86124e7a138c16b04e22e7c4e68b9d16ca4cec38086f5233d09c60b5934f05ba0bf4170831504e2030412385d128d6519496084df285e1f74379942c84e34e649c9945b18822d645eb8b0501ee09c40f686fb22354d3e1af8339269e51ae1638bd6a69f51ac5ea8a1516ae137c9a7546ba8d2137ca358f87275e4f84380546b8fae))))) (q (q (q (ReplayFast.packedGroup 6 0x10fc7114387870e36d43268db8870f355c92b871d0eb60ad46d186591b710a4e02a82db18de162ca758c5f052631f43268c808527318c62b82a51fea318c1cc8c6680ab0b6c149805518ae317c63185410ad20b6c032839d0f8631f41c3922f18f6191c6404387873a0194912405585260b6c2c281e700aa016438f83ab0ace0e1c1d5805924490e1e91585831b55015602a813f19cd01569dc805485271e4c91187c10526015466180e51bfa0e541c3853f081705146fd43878756535c3d18145241e0e1c914806d19890e5616d858503ce0e54a7586690a7a14fc6598e11041a102c6b343958f26488c3e08dfd07560e54a6b42938ac219b4334861b0526330e0a2813f19e11f063c99223075601643e08cc31ade19546b94cc3a9d6158c91d47c1a4461e4ca758055248215f432594eb0ac61f041d592bb027e34023e0c3ab29d6158c0728e1b1bd637bc3e0853f198601b41c34e1b875606cc3cf922f0bda386a920c79324460eaca75856324824a5471092bb872a48ba94ac6551c4949061d59240a4471e4c16d858503ce315c91192950caa320294ad4eb05b631ec29f921f00ca0e5c3e18c6718fa17b42be8c76a4470b6ca758c6b074e49bc63e857d24451e4e16d879318c5488e9118c768f270b6c2c2879303cd37f60a28d60989f05146fe4793a9d6160c6ad8dc900ae14f42f38dcd0afa3754a7887c2805319bc33585e5044200a2364c3f906e9015636481d900aa1e4c0d680550d921e4c94a85830aca015c8f287450f3e04ec690922b0756344a2c1c66f0cd2160a3c9c1d905b6315c6278c6329da1e4a911c66f0cd2179c6398583841e4f220d6c13b1a39015636481d905e60bb415c82db0b0653ac02a94e5035a349e1d583b71b3506b616d94ed18c5015602a8d27244631bc62b8c5f054606b2911c13b1a4f19b43358d1d1a4e344c68794e70c8a11341c9922329b9160e16d858318ae4a5609d8d0a8b070b6c2c1857d18fa04ec69345838ac60b6c02a86c903b20bcc17682b90b064a541518c4f1a3a344c1d5922529ed4a562b181d905b64a5438e875b25761134a7e8d130276318aa7ec2db07260e5ca7683ab29f7487ca7254ed872e0b6c637839d243e317a95dc563252a1d143cf851f03b20b6c337866929da53dc95d82590b8e04ec6378c770bce31caa76c56305b63714a76922f1bb6191c6e854ed98c60efca768dc0a577158c94a87450f3e076416d92bb29ef313c68e83ab245e34a43238d24a57753dc1cb92baa9ef53eca7b813b18ed53de33585d517a653dc5dd54fb963a2c8ca7bc45129ee193c6fb83ab18d553de70683ab19011b2616d81e70b161b2297bcdb9073e3202364c17d05e60bb415c82db03ce155497b866f0cda129c25694eb0a7211aca7b86570cb21654a7d94fd29fe376ca80839f1a1e36cc22b86c8aa03313c152845711c153fe63e8dd5073e36d2a7ecc571ab60e7c6ab54f7a9ee1654a7dc4a7095a11ac17982ed057219ac46c8927126a53e63108d710546349aa7bd4f718d637041cf8da2a9ef53dc62f83a91b3553de1cd83b518c54bde337866d094e19ac2bc86450a72194497b54f5a9ea37041dc8dbca9eb0e9c1d18ddea9e753cc1d183af1b3553ce6de839d1b3d53c61cb921ea9df53bc1ce83a71b4553be6e083b31b3553b63278dda85b712c425382daa9d719bc336817d06d2158429c54e98bea48bc70854e78ace15a46ad54e59b8a369c1cf8c6ea9c715d47028799095d1ae618b86b8a9c307fc8dc4ea783fe3a9aa6fc4290b5a1de2a6ec541073a47faa6dc43f0a921822a6cc44f0ae2188aa6bc5690b0d0abe17782aea9ab175424754d1864e13648d254cf861e16bc3bc52938636133494954ad8f924032a07c0f926ee451c23747c7867a503a388c06925311ba632686511d1e0e5c05886510c9a1f1ca56450b806207f465887190dd2142c3888f848e33381465886e70e3152b6a5694cf217e0e9486954cf87520eec85c54ad9d0639f41d08e749d1f3a3ca5651df827a3942747ce8f0742477aa56d08f217e0eb48ef527f841a36ea8f0c05700e943e62ba91e0816343e405885530c9a477c1d683a1211d477e84d839b217143e62a786510c9a43e486990e90bee41ba87cc0dd0a193a3e93f90a48a1b154c328864d0a1a429432686510a1a3a0c32686510162533c286c0b10aa6153c2aa853b0c92193487c814523be3a3c72c8039087e0a242869176a3bf19342a981451cd9450e8ef818ca1f343e474583b5215943e60a285af0b5a39647478e6d087e12bc01c9142831f00e40c740b1816216442a9854f0b1e1924328864d14f24bcc9978a73144229c42d890f8a8474f8c3eb40b1816216442a785550b1e1924a568a452846163c2c880b114c60b1452a54238b1e16443178a7b0b1e164431a8a750c92163c2aa854f0b2202c4a568a630c3a291426d9423248d4e8e19a93a31b4152b653194ad05925342a69d1111929534630e8a550c6a18bc53a92c914f54c461829310a99b4af487f54b5a96a18d43178c14a96b2ed43168bba88df11bc65154ad849a09546918a20a5930ca426d92c928e149fe1cc90d2a4631bd49bb51f989ae49fc923518f89b213e48c78da08947128c28450f9a3f243e28b9c313291e0d7a876c0d70821432603581c6816316442a9854f0aaa163c32486510c9a) (ReplayFast.packedGroup 6 0x349c0148d56806f330c29e80550cde19b40be81cd006e155403183f30b0629c2031c0370aaa07340318cc30a7a01540be82290cae050c6ef42298cde19b43348def19fa11142c185ad151500de0e680631986015433480370abe08a42f98def088a2a2c2d68a7c8453378c70483f3088a29f201bc1cd0a8a018c01b8cc306c614f402a866f0cda19a4335817d0452378c1f98a83106a20c454283750b4e14e43a485e90ac61d1470386c123b215f46b28e0b0c3e462a114c1cd0be607342a2853d00aa08a469c8c9f0d9245243d094dc845307342fa8d7e839b330c3378669039a510c6f3420d8caa37d20e6c063198614f402a866f0cda05f40e6820d0abe08a42208a7310721e8a114c66f0cd217146fc420d80c60734661853d00aa32cc114844514e60f341e58c47191507360318cc3107a073465982290a9211146238e0319160832659c05507ea313607c8a7c839b018c41e853d0e2a53740e68228907b195432b8e0d0e2a386402a8cbb19691ef68ec9488845301547088cbb1965083629e80550f7a32ec6398059005a4b9c92440638452330c29e8063107a319c02c802d041a327c6268d511bc5313602a92691bde14f4337866d02fa15546268de707f2160c67e4c4d8aaa19bc33485c48b0720d42c1420d80aa49a46f7853d1976379c1068d7f189a33f467583cc99fb29cc21f8ddf19d719646fa4c4d8bea378a106ccc30a7a01543348d39041a15541e78a7914e216d4510483d80c608a46268d7f107a036464f483d80c6330c1148c471bce01549348def0a9214f41fc86c914e2452441e87a1079253746f14c4d99860934623805524d2012429e82f705ca31346f18ef301ae086a626cde71bde15242b394e90f42452436480d7193d1b2601986c8988f19bc334944280c701541149269198619bc3348c4d07e60fd40318555188e1714645c5550a7a0154337866d02fa38446558d391b16322c29c857b0aee35a43a68e0e991720bc41c83c9087e37e2623c04900aa155429e866f0cda05f43de8cbb18e600b47f78e0f0aee4e0429c47bd8aaa19bc33485c51955018e1fa83f31916018c6758ca7188e01643de94dc99d7015465d8c73027648fc690406380aa1c440314c8b87ea01241e791af00c7035c64480630e3e329a626ccc300aa29f441e8cc300aa19a4541853d14e212142438a7f281e2a0241ec055198620d429e8a710cde19b40be83cb0aaa160a114ccc319d620f41148cf1189a19546824c4d99d614f402a866f0cda0b9433482f302fa340414c8d67034e004c01f80450a7231341e78c85191615dc67e483d80aa0b9433482f30ab6157c9d68cf91a020fcc53e8a830c0a291a114c53d00aa0b9433482f302fa11b4114855f0aaa4eb468083cb1acd08a6236866f0cda129c256822908c2340c227883d14ea1e8ea5e8538845308a42288d7119a615d48058cda845311b4337866d094e12b46c684632016336c6da90f919ea1d6c3d182289b6b19bc33685790a7220e4324843f1a01363641e8a750a7215e41e54d718cda19ac226845119a6402c66d806507223fd43ad82a10f461914114857919e9359e53c8a730c0a29126adc61d094e0bb417984ad1a3a11ac15e8457054e296a693c66f0cd608dc9bf4cc586ba1af22c1c5890a7114f61cb8583198a400429e8d27074a0e7c6cf4d2798ce0e6462f453d8b060e5c662900118c614f46cd4cc5872e487c661c0550962127c2078cbb08191f0e3e18c631b7a0eec6e047c38f86319c1d08c6a8f870e941d48dde8f83349c631839d18bd1ebe8e48c67075636f22c1c58300ce1eae25384b108351cbe6e28da70732378a2c1c39700aa3bd22b8c3b9074237122b4c5690ae237041cc8dde8ae30eb41cd8dbc8ad3366c6cf83a11b450ad602a84b1093e31e493f8412845f1eac3d786c10dce002404b41a98762378a02ac055035236f20e6d13b045d01560d48055039a0ad42a0c5f91af50ad60d4805503a237120d4c2db03520ad4633438788be196a15ac05503a20b6c0d48c6f039a17e462d41a980aa074416d83870a8201540e681d1070e361c337866d056a0da42b091d90352381a15ac05503a20e1c02c8da7005a15a436d91bf056a01641c885710b06382a15ac059070e01540e88da7005a15a436d91bf0dba45246fb8dc3056a382470586471c1915a602a81d10ad10e1e02a81cd0cde19b41c383690ac247643978d7f0f2717bc6f5472f8bf217b46c6438780b21c7c1c38db3027e04ec671916d1a1d196e336866b0b020adc32243878756159c02c923a859b17e4633429398ce0ee463541a98be2378a02ac055070e371402a83871aca0a4c3c98e0b24ae1c7490780570352369c016856883530e1c02a829305b6079c6b287931c16495c38e875b056a37dc90780570352083465380270ad106a670592570e361cbc15286690cd636c413f82cd027e0d3467a81a90cb6141c35e4793828a37dc2c1c64f1c1915a616d80750a830e5ca7d4395827e33d21c3c58b02fa15540ec82930cde19b4a758539070e366c01683950a7b0ec46de4395872a19346ed43959ab6015c6ea930524ad0e1e25382ed0cd60bcc2568387073e0e5415d853d0b2a24d446c82a50c4235cc493865908c114f66b88d9305ee0bb42ca802904863874113888c872b0e1c1cf864d0c9219442ca89231bfe)) (q (ReplayFast.packedGroup 6 0xf6604286b909920f6427d84f90882134c26a84d708da0db44a98c4512c10f6621e83d906d24fba21ec085087a1e34222c6f5222233dc1fc8c94887b1ae426484fb09f211b426b84d509b2134c3c983f186da2034622881e87b31ae426483f109f2134c1ec43f1810a1e34222893887b30db427d84f908da135426b893d188a253a042c6b9109a001418884c906d20db484d9083010a248c84883cb0c9a4264227920512c9021635c8369210636746cf884d000a1324338866514e213e43c5878d221a1f4c37a911126ee33dc8068c950116169420884d1224a13b4273843d09de114c3b083f1010a16641ec8803129e1d5464e918d2581114e2188453100e36844b0443d927a254c1f8843d0ec129c61b684d309b2135426b8793101a207c2428c4489270c4426494df229e16b4249873a909b0da484d8d9f1b3a23e239cc50721351ae6002831109921ce435c884d124711b4242848712ca248c4ac4935866205ac409479386d613bc3c9492b86d6134c26e87931025248e218938701f2236637b876f088d213639c846d099221343cd88d8909b1ce423684c9109a23663c68485111921361b486f52222236235cc0050e7213241b4883d109a1ae44ac89230f1a1bd48888cf7192a022c2d284111271248e236836b09ee134c26c8793100d1ae635c8938909b20f4002873908da0c4426485310a56149429a8369088a1e344268485111a250c4919386911b223427b484d890e1ce639c8369079a249c42686b989961ae2426c6710a6214942e280210026040c1888369109a1bf43e88c95229e17dc49c80f91256110406e8f4e925703747a5484d99ee022c6ca8939107a2132493c3110ce214c429280210032004c1b4801d124e17149d8883d229e16b43e7909f0daa050c9bb49278a6214ac292853506d225646ca89238dfa1f4464a87470b4a3bac439484d89c60da46e3892307ee42b46d5884c92470da475e8c97109923e6280884d8a0a449239cc369109a1ce43c686f522221e6c46cccf7192a022c2d284111b2a24e2426c4d306da223423084d706d20f3403f862d1099223626a84d909a60dac3c9880c8e73132427b873910c311d43ffc47b12a51ce626484f706da1ce43ff86b909321184316847b12c11ffe1b68429129e1e8e2748c448f370c4437a9111267233da39cc68b0e7214c4295836b085224e49b384e70b9e03042f247398e720c4437a911129591ce63eb836b06da481439c9366800b1e8c495800509920db43ff879b09f2134c26a84d7124e311449a47ff8ffe0c441b486f5222233dc64a808b26721694208891e8fff1e8c495800506d60db4380878d124611bc49384e7292e106c08580a5017e45543ff483d87ea0fcc67947bda26a3252222c6f522224ddc222900c8f470014491836d02de05b447c87ff1b2a1bcc886949d124e0b242708dad296a1182360c60301de031a002c7bd08da1b0448f87a3062219c429885250b8a16b4a6f914f000a24ac3e287cf0daa3804430883d126a140c418483d8fa64d0c6c0888d11b23e5c0b687fe906319ac27291248f7b11b4360891f0f460c44493848329be24aa3d1c36b09a61ef44938483125613643d147bd89a60dac26e87a38ffe1e4e05f841a8d831e4c360479b8f1a1bd49bb80f912451e4e26986b9099624ac26c87ff0e9b02fc2e746c189920da435c84cb12564fbc27b46b986d60da4975840f0c3f16942e6c08b19e5110621f8441018d169e1b483bb0752420a1bcc44506f1151606e80d71d8e07240fe905e8a83166c2ce82468a7f147c29485c88a7b152c01c914329b50f0e07c8a48859b1b6441442b5861e16bc25e8678845307f401883f7031646d465840b987ea1e6a031d14b099a05c202ac4cd0d7100a6336866f0a7a00a41b4856129d6015405c8ddf0f520ad46bf80631bc608a48ec87928453357c6de926f0bde37c42be8dea80c7018c014420d8c62118205cc20d00aa02e46f1420d80520f0c90f40b980aa08346f7853f0171083602a820c8173015401494eb0ac6158429e8dbd2386319c02c922680ab0b6c02a80b9005253ac1148dc51af615dc2f88dcc8453015405c854080ab02e4114802900aa31e46e440b980521514337802906d219b42b087bd005253ac05c8c5b059a17c4637857718ed02e6114853d00aa17342fc85f10c3e383c6b68cbb0172169a30fc02929d614f402a85771c06359465d80b9194d1736114802929d6158c02a853d1b1632ec87d8c928b4f324c3a68cae80c7018ca754545856a1ea2114c055005236ec3d484b1093e16940508412839b015c9874029839a01cc2a28cc3005214f402a8d9b04520f3c2d38dc91976496464d45a78052366c1148545039a01cc1e78cc30a7a01541f98a70845307340148d9b00e61514661853d0cde19b40be85550b4e37241f985e91b9a15dc29c891f1bb619641e641cd805207346bd8545198617dc6238dc8839b17340148545198619bc25884a70cd607346e485e9045237322e6c02918c603742a280290a8237122d3ccc3188d160e06b8c968abf015c7f84545805236f21bac0c1083508ee25884a715c108a62bb85e50476106a0e6c66f0cd2156c10785cc806f017c9534029806e330c33786690052510c6d54029806e367c01485f31b4d018e2bb9488805300dc6cf853d0bd217dc6d78d770aee) (q (ReplayFast.packedGroup 6 0xd7c356879a950b0ce4131894306bd29f606e835e94e30c4c8b149658c2a0c6c14c495984e60d0c9cd49438d6e1e6a49cc36b06d2170c05091409263426c1fc8ecc925709cc493c3370571248e0c8829a923f451c27d48f98852247a433c0f912b121861999078909b0ca469e479990c213da1f8c4d309ae136426a83f08a930d0c9ab42b381f20aca0d3c1db034d0de627183790a6214ac1b58369083600cc06085e50d5e142406883cd0a911e1e26394c88ea3133427286ab0a11169e12d913e8a93133400289308a7b16b42d78866888b416c7ec82031d610f0619c91c686f311141bc83970a5614941b487990a7a15241d087510b2e194c0eb864d212e40bc84c85fd00ca0f022a4c53d0f3211141bc83970a5614941b487512106169c2cb865303b6075c326908b0f0e40b48468289054a10ac464854911d114f62228379072e0064009839b075a14f4040479b800a25ca2a3c54729c11e661b48e8e8ea30da43a890870772420a3a8c3a70742424a285c4e10a1111161b483790f3611143a881d70a1640c40ed878703ba1e6449c90a48a170da4222879b06f21d440ed878703ae0e6401c903b00ca3a3c374865321a2433c28591e4888b0de41b490850f36111481a81d7109922de06b8ebe888b0da484288b71fee1e6c1bc90af075e42ec0ee905701ae11141fa8ebe916f0da4842879b06f2076c426d0bb075e42ba3cdc379072e006400980808f33417c1cc904c8f0f0da48cd81c88ebf07f476847518ea242441ce90ca8ea30e8c1cc909c8e37044408b880c8ad313a425a437986f215a238cc2610182419a37fc2671a2115a61b485691cd239c41cc8e768ad30da42b483a5076242122b4c36921220e7c857436d89b20cb437f403389c64732002c0050066169c1b5836d0ad2213428384ff0a060e646eb8ddb096915a61b4856919061c622b4c3690ad11c661b488f91d1d169e1b5836906da169c74785050a0215a464184b48b4f0da428384ff0a0636e46db91248a171e648bb4033800a1e6c019846d0a1614f421589268a93523c8bf453d86f20da484183b32162076c0e4836921060ecc858846d1d1e194c37490b5216e0a242fe853c8a1700141bc836908da3a3c1d0839b074e424c0eb902f00ca194c3749097213217f41e0d1e5054a1c6c3c094d886f3169c1b4892280671e6c002867107820de41d8883d07320ebc2a4892b075e0e64298852501ae034445b850b03b6073c7878ec1218a40dc019871903f208042e390c08e331c642b9864f2185142e1cc83af116e034406b875f0072153428581d70ea1142e1cc83af0ebe22dc2858786916f037482e865920b11e1e81c8659206d1d7e3c38ff88a170e6428547519e1e3b0404181fd1bda3e12285c0dd01a2035c0f086591e22142c7624549878200141bc83af073220f41d8879b06d239c485d81db03ae07748cd903520ae111606b80d11d7e142c786437987821e6c0028379088a42bc1cf839d1cee432c0ed81d703ba072481d905f01a21514a718f12888b00141b4844501ae14d49708549073e196473e45498cb242e229ac3b726dd111600280210032004c1b4801d12b20dc49d884110b4a11069ae8c9486f30da427d878d0dea4444222937719ee403464a802f011615242d2841106f21d44366818b03924fac45b8191056a219a1e0c3691286426c8419091000a0f0406b844087830da44a1909b2106424400283c10883399c1d5865921250f061b4894301ba412c039800512ca425422086f90ebe0f02220c3691286259484a80dd20963ae410084110f360c4426493871e8a1104298852b0a4a14d4439845311910f062fa83c092cb0c442d28c950f9e1b543b384fb270e25624a1c00506d2250c4b29087077a399406e85f9209125964a18369210a196484749438f3600141b483a50746250c73690a901ae075c0ee80d11d7a40cc8298f090aea3f2a4a1c00507460e941b489431cd60344215802100320dac1b487932966204c095896502263e8a4a1c0050f3619644a14953819e10724a1c3a3074a0da47478e69213a076c0eb81dd233640c4826893980ca0da432986e92142428c2a591e50e2e45c47c2883581ae3aea3cdc005072e00640098081000a0da43cd88351247248c73283a11ccd248e1d6839b1cdd20d61b488351cee399c73e8e6f073a248a41ac83507320ebc738892b9cea1964739483586d239b47348e6507461964735479b800a0da4422879b0f1a169c27d83b1074a0ef484790850cb2421a2d3c3b50b4d1e6e1b486f522221e6c67b8c950116169420888348f3700141b4879b088a169c84d908307564244491c65925c11ef63de9376907309cc18c91b08d73527c7004493862a0994a1c4441892624e21f6c78d0dea36521ecc25322f90216264873b1929001635c808507b220e44ac8441000a25640108013020603e47b3400587b220e44ac80f907b220e44ac80850d72001426486650042004c1b493770de61bf424287d112ca040c64a843112563db42d287610cb20fb41e790ed128520e635c8839109b141c27f85031be637d489248398d72248c41c8ddf1bba21348694839800a0da41e6807f010a110441c49238042004c08186b91246141449ec1431ed9248e28290d2909b140489247558e02166618984d184e63662229c2670322086221ec0d10799) (ReplayFast.packedGroup 6 0x3e40a9489383de34dc19f82fb1b0a009403685a50a22085a40fc005067e07bc13987372602053417a860700464d3ca01457985de0b8414a450d8af214342cb4819800a026c9e343c381ee0f0a3ccd44f0f31201e002855b19b91446002851101191fb600792088c73001431c85d887f31fb41fc8ec707e63aea1fcc3f707f242423f6d0cd1da20fd484f479b817a05c23cccbf308e62fe23c9c47b15f510f607790fe86d707bc01042b184e6390a0aed2170f1900ce05e8345003307bc12e8246800b00640198004826b03e4a4a4021868a455a002c793000a05c2009c63525a1001621e889319861e6c0b580210f3213e43c587d3002604d4002880710323e1c6aa88a2826b10f44498cc30f3605ac010879909f21e2c3e98013003219a409a881f1f0e3f943f64135887a224c661879b02d600843cc84f90f161f4c886801906d604d444c83311f0e057c0b08113014a3f4c4b64135887a224c661879b02d600843cc84f90f1a1bd43c5910d00260c5400c8339080607bc2b68d55014a05740b091a9257e042c16788f311a6055480c82b1026a03446324899a21a0dac455833525c6356427388989127330c64b40219986008221eccc30f3610a400c841d018202941b5841909da134c0b58013121e24e421e894f11f2224a487c90f100e228c47cd10b193920be19b90189007135c7c346ef866653521f8c33d07e11a86781945520fd15b619c825b226d157e35691608a630c349c3452b8d6e34ba292c3351ab1103619991ea86d30c5ca1041dd867a1a8200ec0c10489004e009801906d21bbc00c89528027330c3cd801d002610ac47c4013803a14ac292882f0b2e0da42068531212a157c0e480390a9a42cc41781dd03ae075473d9063073e016470a80131d950776206853106d242542af81c90a9a006486d90b3105e40f4032856d03ba418c8cc871722e23e144018eca8adb157c13581de8abf0064206853121b642cc2b68369212a20bc0ec81d1082e418c81e8e7b044e0e7c016855e8a6314c4628482f8a6214942e4840d003a006486d90d5105e17bc831482fa1660da484a839d04d620ba206c5a5003210348cf94c29007033420e47e9840607f4831443d8852200a00ec019083a02941b5841909de13b42699367087a11b4661879b097e13dc3c5878d221a1bd465d8c9d100638043f44013819e004c00e80a301bd10f600c841d06d210f2367c6cf0cf133f601481c903fe35fa4b9c2f712e533ae1d183bd1cc9330e00c80329977207c7ba896c996b130421880fb0f9532ce014821487d310c407c83e90ec132be74883f51e49327e84d90b9073e39f264dc3131ded25f60ff8eac92930cbc247487f923e4afa159c47b056521e699f92c08f0b03543c2453d864e531a206c53d10f216c44a44019881a0064010483184a60c941a7437984ca3fa200cc40d06f213941b5841b0032033c281883101aa0232406c0a122d51a06a6084fa881b1a0429585310bca20341bc846d0ba214941b5836901821f5420d840f081a134c27384e3011602843cd85c7192e25f440f896d10fe0c340ab86f3221a46240b880db28ae23ca64bc4bf0f3525f683c84f7059e4e9c3c646818a5614c42f2836b0d020dd6271837492e700a410b46818d021e6c4b9852b0a621794406837908da1744487880712c30cd483c4919a13642e41ce90d8911b4b7c96e46818a6214ac44684e30f36139c26984990bca20341bc85d10d02238635b81708ff703bc04581528d0311b4298852511c2246418e85c9097e1a0432587fa923311b4342864b27ea1fea470c5310a4a0ce418b92c527ba17223fdc4f70f1644343e987fb129e238421490b88ff741e496087fa91c324644a7881f12da13f4214845721c1230618d9290911b14ac29885e506d60dd23e0c7c129c91fee19487fa910b0c34100815684e30c341384807800a25f23ccc4d709b2207a010c0210f350fc618b86ad06bd0de61bc879b0ba214c429580210bca0de43cd880d07e200841b580c10836139c25f87990f161e3488687d30dea223440f8807110a1a4a446d2c112da25846ac8885859e4e1a406c36b09de032c20d47ff84b60f023fbc4cf0b8d00863c980208f8f04fc79547998f32223426a87fe8e3f0c148a7471b897e13d2010c02125411176189835e8043006429580210d620cf4124812b2816454c8af84ed0f8e0da422e880d0fee11d438d8807270603e47928f2b1e4e3c8432880650e3e3cb222ec6b122a6502c22e832d1109117626c84ed0f8e1874358833d04920dac64b8703221a1b443c5841b1936230423a811308ba123427b48c191c20b1c4604c9b862603541af4c97a35235644704c8b897e0c0ca684c838d524c52451c005114531e61d58e6698ef0d340b84c6788ea044c9724c47a7321e32570d147270d2a1637a938692ef0d241244973897a12ec4a448858662221227ac4f51287451c95f493586625322487c005103123a627688c98bca107244fd31f06bd11269f4901f0891219e30e90188f374e0c3cd800512e6243c16482cb11d22324409c27312c91e6e3cd89730d6e204c0d1479b8ce21e6a422cc9522664b02409c313150a2b844bb884504d60c4c43380210026227c49a89431dee0d7c474816b05ce204c26f8111249e25cc0818964988b07b41288fce95c321141358313067a)))) (q (q (ReplayFast.packedGroup 6 0x374205cc13301ba02e20c7c2a71a15061e0c385af0b5a2ad20c3cb8b0b622af205cc0b900ce04cc01482e50cd20bcc22f8c530cb231ac0c3850d0ca631f414b8c7b051206b42bd8cc90b2e31cc2a98c5f087e063c5c941ad98fa0bb417981ad18ad061e0ea81870ca631ea0c3cc570052314c337866d05ca0bb4179860305120a5c0c3864d18f9061e002861d054a0aec456818688bf02e4033865900521afc05c813300ce117c0ea87c30dc21934627864d08160bcc17682bb00520b9414b81451ac20a241528b5e8dc302e4329806688bf196428686530dc21f0c373802905e60b9414b845f1bf51b9e25684a708c200a417982e5052e291453a82891c42113c6e846e180521afe0a28d3a826702e403382db0cb204ca2b2c2891b6504ce33680670d7e194c014866f05ee0b9437387090aa6153c10b86e1005219a409985651a76352c69a83b51acd15962b281ff1bf236aca358e108acb288450d82891b660ed46fd41338052314c2b2813318f51c26336866f0dce3ce4a4446e7800a1b640c346e19b0636446bf84691aee316c21f83bb16f51afe01482e505e61a66329829688d300a469882891b210e5601483951a960a2c66b4395851247120e0c029038234c464982031b150e1e03581d7253106a62bd81d72691061e2c5846881c300a46a682871a0502e6033802905ca0bcc1ca81a90dc2078405c80e1052a035c67a80291a82361c17b82e50cd219ac653821503fa3b7455e8abf0e1e050c09b80f909921ec46fb8d1d0a0e0e1c55d8e0b09ae13dc3c69111201a152c7c040e1817206a401486e103c201aca038d87000a00f40148d4102ea0bdc25880d101ae331c0448ca71bc608a40418023006207f470180e101ca061c68e87090e1a016c37386bf19620d841f38e5d1b4d02e60d48d870e8a369c34c80291a82035c65380b91bc51b860d480291a821b846d3872f0e9629141438cf5007a512c040474b8dc2369c39781a900520b941798297052a00f4040806b0e951b8601482e505e61d14a5586e08e8b00a46a08289050e38248d08cf48e5f0dbc34c41ad857631d20d4c0291a820b941798c6f03d206b414b8e09051229140d486e19b0e00a46a08457143607fc0fe86e0835b00a46a08c6f005607a46c38dc50e8a01643a5872f1b4e153409f8e1519ea329c0d68e0b247e356a0d6d00b03591d2e6b288a30c8e382a3a2cc6f1b8a0ea432a8df6835306a46d3439581ba31bc1ca81ac8e5f468467a8655028637da1cacc6f0e5e00a417282f30e8a0e548d0829722f51d1607283948e5f31bc6e280591b4e1f0409f8cf50e5e48fc653472f805235046f1871d9c261d2c8f447178b5e277a370cca70f5a380a366c05724a10a4e14983bd077e377a34cd4f30e5d19866c38d7f074635ea2b8c24d0aa207fc2b88df88acb00a462981ff18e5154667e8de6838300a42a881c11a8915460ff81fd1955115e01482f705ca08543d689728543035c10a41c1840232320dcc041058106c63ae86e123c1063e2fe854b29b61ed436685af031d019e0338c81038238340d88ddb0052353c2a1802b075647fc0a287a11bfe45c415041b18052353c0e08e0d0a8606e40d88067190238942b28ddb075647fc09d813f0f3e34a468291bf01ca4ae46a141c180ce32040e081451bfd07060e086511c49070600281b9036200a46a78067190200ac33782f3095a195c71191770e121d1492b8d7302fe15ec929874e8373376c00281b902fe019c0148d4f0cde0bdc33682e505e60704706857b0a7219842a885530a9e518c0ea8e2325ee38646cb8217051207fc55942a18e3a06320e0c0291a9e150c0338c81075600ac8ff813f0f423aac68241b9854200a46a78067190200ac17682f31ae6070415d41b18052353c0338c81005606c41508457037235cc0e0cddb23161c5c8b89177028a388c6ff86490e3a4f6470641b9836200a46a78067190200ac337866d037207046ed82f10cc238341d593088cc300a46a7806705ca0bcc2a8855328c6388c97b845f8512291222bc2ed05e60aec03882bc8363019c64081b100e219820d8cddb1ae615d422b8e250052353c0338c81005619b433581451bfe192c71191770e121d140d8877f1a5201b422f8ccd0c8a08c42be8e1e88af35cc02880291a9e019c640802b054a479438b917122ee388c6ed84571fe9198609d8d2888af444c97b406785ee129c17682f3095a03746cb866100ce01ac0348ccd048235cc6ed8d290572089415188d31c4a11ac22b8b228cc300a417282ed05e6198434c87bb0eb6194432b82bb052e075c94c83c31a091eee0148d4f0512195c711475b8d32198401482e505e6195c71182970eb64a643dd8d05250636e23adc0050ca2389433782f3095a075c9298d0d1ae51c760148d4f0512192c71146999c1a03746cb85f91be9198634c8d73000a05fc6ff80291a9e03746cb82e505da0d7c33782f70cda129c2568ddb0e3a1d6c33084610b02402c15b853903ae198c2ab855d1c1a386410b8db903fe3d0c56182c515a119866ff8ddb0e3a1d6c32d8e25089e198453a475b9bfe04f4694471d800a05fc337866d074e0e6c7068db90af6154c29c469981ba365c6ff88ab0e3a1d6c6ed8699074237d2469c02914622c7437491ee9157376c2ba8e0501a23332451c2ed05e6187415d91ba9133) (ReplayFast.packedGroup 6 0x1497841b5800a46aa059c005016506b60029252834f00148f3418f800a47620c6c0050d0d042600281088313001429c4023800a008a099c313113d0386274862d0d3d03661178608817300fc0d34067854a063a01cc0291a9a0a247104001800204cc05c80d10f5d000609980b900720004236858500ce00a417b82ed05e6193c32a82bb01c2078412080d9031200a417982e5052e063452082cb14a5062617b82ed048200a417982e5052e11b4334866b1a5a354c6b78cbf0512141c5218a4f14a228bc5268329045612f483c40d985ee0bb412080290b0a078417982e5052e0aec35d8189035a34b46b78289149a10ac06c41ad80520bcc1728297031b00a41528d931a9a38846658289044a28ba0c4c02905e60b9414b86690cd6290452f8a6114ba11a418585f501a504ce01c80b90b0a00a40998ea503c904ce0008067026619ac53d866914f20004236806700520b9417984bd09ae13dc3c691110caa0a5c20a41338a0e29da069c4bd09ae1b3a01cc1330172161401482db03d200e406992f90afe5222069c1330172161401482db03d200e425884a705da0bcc06980348267019c00080e18cd219ac06140d98cd219ac5178a4f14a2293419984bd29a900e601c82372911030e2838cc480a313043e54039807208eca4440398172161401482f705da07a498681b70d961eaa01bc041070500d679982bd038500060028039006e0a4c0dc817f01721614014866f096219b4253849f095a000490c8567006a036407085810a721e5429d839523fe012c3cf91bf036a0e4c684805100be072c15b80e5197a030c8ad40e18052197c8d0814319ad03660dc8039000212b42588029094e127c90c8035017200dc149858505ca0bcc06c861d08c22df4a54865e81b300140dc8039000212b42588029094e127c90c803501720a4c0bf866f0cda35342c085390a760e3201ac029089a113c2288d4d0cb63422000c005017206e401b829302fe00a4337866d05ca129c33582f3095a150c000855d234214e414a85630b02161c23087a122e203645228b8316fa06340dd803516be188468140d9800a02e42a181b9052619b4337817f006e00042ae85392342160401c80e101b2113c1c640d9850e339a000c005017206e401b817f0b0a19bc33680010ab214e42c0865e800302e42a181b900720a4c2c280d91b9238442b391ff05121e843cf9171237e197c0c681b5000234841c9844d0cb5036601482f305ca0a5c05c8543007200dc14980d902660e542b391ff00961e7c8df81b5051247c469240d980520bcc17282970172150c0dc829301b20624559917112e61e8469391ff0bce373206cc2930cd216bc5c04039806e0a4c0dc80b9005212c417284a7093e0bcc2568d3b0a8637048ff87a122e246cc67891a1052e37ec0d69177148a0624015803118d632840e987ad1b0607fc6fc4037852602e401b8da3005234ec01c85430cda19a46e08f4323fe09fc0d687a12292186c2ab8df92512377a01bc293037202e4033843f0a8600dc6cd856723fe1e843cf9171237e46cc0da814519c6343c62f871103a635dc9168582806f150c10f803701b20ddc6e8840b0072150c3368669229245c40c6827f0c36155c6e492891b7903662a1866d094e19a42568c6318f63d0c8ff827f0f4245248b88dcf095e186c2ab864718e6118463e85b5089e304a01bc21f0a8600dc6e880d908171e8462c86471ba9036676c8ce708be04f468940379db2087c2a1866d0cd2159c7a191ff04fe1e843cf9149237e06d401b850d1a02115c30d80d90aae102a286c45f1a29115e33686691a02321430d86c90aae33e201bc54323fe1e843cf91bf0e2a00dc22b8c89190a117e072803d0ea5115e0668cb9247e32da21fc0290962129c24f84ad1a6a48640e4837718a610fc2fc8d30887f00a495285ed1a9110565228dcb14e5102e67c85f519bd0a4ea7a80b8837302e40dc82930172161401481b903ca0b9433482f3082a0a5c6b3840b18f5105605c8585005206e40f2866b14f60bcc17680670c8e0aec52a832f0c06105421f82c914c510fe3358a7b0cd229e405c806705ca1aec53b84bd087e0ad43398a210b4a25ca21fc4d70f8a1f3c3e987670d2617b427c441580ce0d7412680b90b0a00a40dc81e50cd629ec3348a7905ca0bcc5318415148a0a5c3018a73098250b220ac24d0172161401481b903ca19ac53d866914f20bb417982c514aa0aec31a861d259229d211ac7cf0daa4afa0dcc0b90b0a019c01482f705ca0bb417980dd03c206e420a845708be10fc5108647052e29142348251046a28d222fc2ed05e606e415c80290b0a078425384ad08be118c179804105da0ae4336866b0c8a147c942445f8b0a197c25684a708ca115c2c280290cde0b9433482f323424f2c14a845f0cc215442b8912088bf19ac50e8a2d144e286c31080e0882b019c05c80dd037200a42c281e1082a191ca77843f8cd629ec17682f30572295425384ad08ca53e453a441585da0bcc05c80dd03720ae4014858503c20b943348297082a29546b38d6f0546349220ad4ef017106e6014858503c20b941798711052a06e420a839529de291220ac711093e06e401482f305ca0a5417b84b10cda19a430d8557042e0b0401d81c1082a286c5128a2314420dc407f8ce2835b0a246fd41338512)) (q (ReplayFast.packedGroup 6 0x220419b8339058e220a27ac5d10d4208ac1138efa80cf00e419b833d067621ec42987e710ae21a49f4936b0de500e638e83d709ea0b94334866b0a66149c1af85c70072501c39788471092210426b85af299e362c2fc8e02807300040bf80110306194c3268595057620944138395007247c4033471d89ea0b943ad44f58302060c27a831705f6128401285a5298513d638e87c109ea224a44fc6930bd213e2449c8750626214ca1388688e5f05fc0be872e89eb1c7427a87c08f8716bc2d889448f83060400b818319520bea27ac35b0e3a13d406b817d0f8225f475b87c182fa080c1008fe68e3b1f0436c871c8f830d7c0c0818306b6195417d44f5804a13d4898467b817a090227ac71d06260bf4299852706b6501c3e0860307ae16542e387c3280e165427a84c927b619ea40dc4c90f974f6c64a47c1a80e14cc29383d70b2a171c3e087c3918a22cc21590de89eb25bc496816b085613d440a47c18022007c0be81010f7703dc7b982891e811c7642384c9062620940b5816f0fc621047a284d90de644348d4871d104d1ed60c08183062a51eca3782fa8f630cec18b91308f5f05fc00b801f030604ac9d5812e8f3f05fc0c192428e3b05fc00b801f03060cdc38e879e8f5b1cfc29cc6f5222214e23d5c323064a220a3cfc17f0306249a361c3270652206a32fc17f03060d0409286350585182e2ca865e87af0f5c07c87aa8adb03dc45c43d782de05b41eb879f11710f5e1eb817f0c161abc2b688af0fde232c467832709be493c3a2810b022622b436188be8adb509c2b6460b803e004408087ad115e1fbc9c586f3221a527445f860b0e8a22b2305c3270c151eb61eb87ad0c0a15b23d6c5270a6e0f5c30d8f7687af18fc24184870f561ebc00b852700224a1429b801f0872041c266866902fa13fc0b7816d025603e43d680d701ba0344054808d096a0f5c26187b1117e22bc3f784312716137408986f319a21d823d8c4c327d21bdc16582890ede4b6c48247af916605bc16588f48f5b1eb43d78f6307623d623d7c39f074a3d6a3d6ce371c6a0e6471c47ab917205bc3cfc2cb120118fe35a863e8f2b10bc22347858d6a37823bfc8ad05460c5c3a2460b82fe15c436188cf0216182a3aeca850e010a8e00f875b002e0a8c094816b0e8b0b1c16488ae8547007c008875b020219540bf818103061d1415182fb06420b1c16488af06720cec19e88810fde233c08884df26763c8438282a506a21f7479182270d290a8e66d82a319a51d16163875b0efd19560088017003e05243ad81010e8a04a432a875d0fde0444667877f81f222e23aec01f002e05243a2812902fe05f43ae82871a0e0a8c695475d99b20a8c6674655803e005c0a48745025200443ad810105d605f445680f719aa333c1658289027a04ec46a8cff19da312c32a8a7c8e8b0bac0a4817f002e007c0c187448eb7004400f818302fa4d8a3a9c2591125122e39e848b24251d2e32090088e8b0ae438ed459057515b646582cb12210a3e19f824a848f06dc8bf406f80da1f52022c14b029a008c3c292f4800b001425484b318da0bd2002c71d067207bc1899131223a01bc022800483971364a6f40c5818a392c09f8f28818b04dc09d8e38808b0ce4189828f00de084c14d81ef23c6155c067824703960902002d105033a0114002406f8e3a1cdc19c911d03de0c4c8948215033601bc22880c5276d01be18981ef042a0ce438e8ef10ab6478c8988393080601bc2b6428f83de1c7418983390e8a0a3c17a82fa8e8b0ce438e80432602040a397c1e110411c7619c831306be05bc38e82f300520a5c33782f70cd2195432986470e5e25cc62482148e5f0bcc014829501de0a5c33782f70cd24f2c39781c10c0e48fc06b80cf020640640f48015276d1cbe30186690e5e031c581847b15f11cbe6c18df70bea37e238ec2f300524c6238ac273103e19b4014897303860a5a388c4e70b9d13d626c84bf08fe13d2387c66509821cca24ac4c701f222641b886f90dee1d943b783fd092a111a386c325049e2f3a384c6f527151b9e0fb94ba8dc34cdc20e810b0ba24ca231ec47509ed042608486a28c6f18f431b81888d9f11d465146cb8bc61072364c08b22511afe25f8d7488cb138c232849b0a111a9618290e7069d1a1e316860d0bce1912339c1ef00320974120912f100e0852330c0ef2461196e88684fc8c8b13a434f463f899a1b7a224c4c301fe1122315c1131ab9179e2ee85d7031117661d8871c8423082410882fa836315d40d88d42854f0a9c15190288b0f3e6c1528f8a8b0b1a1424c84a10d4644c40e941cda4964812016c02d076207322c1c5af0e8e1f343e787250daa46dc99393768b030c74a2492f3229616e40c441098afa452c2cd81088ae318bc6be45638aee4a3a2a8c4b909ed150e26f84ac8a771bcc3e2853999ee3254045850d8b4a374a256c335221a1f4c64e8693014a17446f2445f89da0f842eb841e810f15743444005800a021a22bc00523a511460029322889f0014908443f800a18aa090c00502411056002943a815f0014057440b800a441a1c9c00527850e3600285d886ef00149be42ed800a330216dc0050d49032600280c885270014776423b800a498a117c00526590796002863e83a7001465241cb800a33720e1c005191d06ee0028fea8373) (q (ReplayFast.packedGroup 6 0xbea1e0c24d062a214a166c745030205f412682cd28f6441418e856d054e1d4c48842cd85221d140c0817d049a0b341e082dd042a035c129824d0db2208a1e0c24d0b4a00940c0818307821e463349446878309344298319059615b2166c3c1049a035c166472f8f2236a21e0c5a50e8a06040be824d042a0c7418c8911103622ba148c2910e8a05fc0c0817d049a1cbc18a885d07811cbe0be943110ea2444397886f0dfa23f43e880a1287a325243ac3d702e121be188872f0dfa1f448a74753a84e2402397c4c9030205f467b8f450116449c45742918e8a0934434834d03061b6403f80010e5e0a443a9831d054d21a6165872f1049217606782148e8b1d144104857993a08ac96048538a66149c0c0817d042a3124a3d4031806237b48dc48158a9a00b23dac7b500711b0e0c0817d0d851fbe19c825b0f691ec618194cc8f5f0ca419288a687af4a4c1eb428f82fe0604147475b829219a43d846c38b8608721a5c2dd030205f41a5927a8cbf20a43f188410d8620ca1a5c5330a5a08e406a865f04ba099c1a9824d06960d0c3ad88288eff0c0c26381548eb70c840be88230fc6212426f8f870fbe1b5c1a7947105fe211c412867d291d1a6e2ea9328869714cc293834b0d36107c1ed86a90b891b0e2148c8a8cbf099c1a98321049a0d240b686bd0cfa20a44208303299a03bc0e081648b07005c35e456d854e22ba15cc6f50f1a1b3a153c2a705720b2c46542b9859622e40b290ff281e1bd445f878d0592087c45684d90cbe1fba153c01712de2314a138954802f005c241801707ae1d6c18c82a70b060c0c15c877f069d0ae61268135108d0a9e1eb875b06320b7413f801702fa0a9c12486c310f60ae412681350ad91b0e00b83d70eb60b7418c8815054f0d341eb817d0d5e0a9c15c87af06461b0c32f88ee902b1ae41eb84e102fa092440a82b9049a04d46b18832902b358c4294583864e0ca4191881512f2160c475485392961ae443d47af82fa0ae43d747c38d5e0922330c823064a53122b6c82510420c643e141c1830605f49224017802e1abc27292ad02da19841eb875b063213242b6834d298a07023cfc64b0535112621884488eff1cfc37a938b12b5198600b86af002e15c416488ea802f0f5c3ad8319002e19844b3887509b60b2442388eb0efe187419481350d2209348804661802e0f5c3ad831902fa0ae4126813502da0b243f1879f104d0a9e0bf8181049a088c15342b9899250b4a3886030e7e198414d401787ae1d6c16e817f002e007c0c182c9057223ba3d7c4c9298a1ebc3e1c18302fa1f0614b86c105291e7e26f832909920c0c0bf818326f61e7c16e861d26b51e7e0bf818302fa1e7a3d7c31910f51e7e15f82bb02160b740af82950e0203bc9f142b9857205b409541fb8e7a1cfc39886f503f6529a3bfc17f0f5e0afa3a2c24d02691cbe18c875a8e3b194ca0346e98dea4afa350c17f03060d0c15d465d89b246a20b3c14902cd192664e93cd2581161e05f87b88b070d040bf8183024a33a22b6c32706461fca2a8c4d70d250bf69428410850f199c0f685d50551087e23d855082cf19ac1a4913082cb03e42b641358db2501c01c817f030205f409a865302ca0a9c0688241068a0a1a0b2d4070b2a04d432c86530c9a1b6401c817f0302005c00f80d102ce160c094821f02da0594151824105fa40942c3842b11ea445ca6680f91241161e01c82c91215160ea0381350c9a194c36c80d102ce1ebc01c817f030605f415d865f050f523c1eb8170843f005c00f817d0252215c46b816d11ca10ac23f854482cf00e40bf8181030605f415f806711aa215c1488297291e0c6c12088eb110607b42c14135a80e165436c803902fe06040be80d1026a059c15382411a6e523c1484167a80e1b642ca813501a200e4299852702fe060c10f85c70b92133c34288c105ba0f5c14882b902e2059c2e7421fa80e1b642ca81350072004400f817d043e0a1ca4182918e8a1a82143d4070ca21b6406885330a5a05fc0c182bb0f3e0d0c464421fa80e1b642ca813501a2035c01c865d043e1ba442e421fa80e16542938011250a14cc296818102fa104410f87c31a5e18fc1438171268a34dc464421fa0ee3f84828906320da0eb410f413581a2035c01c85330a4e05fc0088181030605f432b8649026a1d6c30a829105ba171c94282410576104415381c10f863d447f0905120c641b41d68ed8838321641648856826b180c00b808d007205fc0c183d702e234cca1882a7026a19a40e082dd05760a1e3bf87450b0d0706299852d2862179400f8011020206040c1817d05f60d0415188ad110623bc2ea8286826b14cc29694310bca00e415385270b8e0c7c0e08851026a21ea0e0c017011a06040c181c10e8a0bec1a086a1915a161e16588d4867721643f3887510de218c18281ca854f0a9c4288255110d0a9e128825310b1019e15385868073019c01c82dd0eb504d639785d520fe194c83e406780720cec03387ef06760cdc16387f280cf019c01c833d119e0cdc16388ee80cf00e403383390d41019e38e86f500720cdc3e083d70dea019c46293e912a9019e37a866700720c84033813524aa22e209ac4b902691f0645693e911b91c7626f8039064205fc3eb87010e3a0582143cfe3050e3d4a38ec0a506421a4c1aa84f48d43) (ReplayFast.packedGroup 6 0x19a4670826d06a20d5c1719130838312fc41180dd0e7a1cfc3e986f5100621240e0884719c209b44108357061a1b640aa813f18fd070688886f50e8e4ddc146900d104203bc41286030381060e0b3824d04ba098c8a98821105221241808329069e1cf40fd8183108107ee0b685430fc5060e131882904ba2084180824d02ce454c4248329069e1cfc8888747108e133c37a8667097e43fc0fd8285118220920b3c35d01b6059c10e84cf07b64abc0c1882904c208e410e8167099e0a3c957418382ce087426792af03060a3e17580d5094d060e0c18261043a059c26792af07b608e606a86690cfe44c425481490a6614b420f85e50d5605c20c1c21d02ce133c957867f063e19a4126852d0a4e05fc0c08537030609b441080c110ea0c044248329069e1cf411c8293283205243f14239818221d4424832902ce087418f8821060209341a7873d0fa614cc2968239068a0cfc1478789104e4d7c41d431f81421a8210ec167049a0c7c19d825d04ce20a44118325043a1694423882909921a9210ec0a1030205f4437821c86770c7c19d8261018221d42c1882886770c7c13681670a4e14cc2e380dd01b6149c0088411250a16549cf431f82ce0934299852704c609ac134835906a6208442388230b8e12842d7830f03da4abc64a808b2405059e1ae834b01ba09340be833b0cbe16d400b83030d7a21640b3826d063e19543d788730f560a6c07794cc8cbf099c434882886770d2c126833b04ce226a19dc34b067616d400b86bd10b221ca2dac24d1052220c13085b486770d2c12684f3097e1af419d88590caa197c46d88fd128a0c8ca62465f8976197c18187eb085253445e787e686971aa41a54859818221d2428c2c9104d1ebe0bf817d26a90d2e1a588ad115e05b4126887310a21ebc44388fd04e221623d7c3030f5e0d3a428c73d0fa62144459894b1006223a428c87b10062142459d3990e7d22be1268261290922b635a81708cbf2164138888686970d2c0c0817d063a49ea1a5c24d0a66149c0c081830b8a1724134834b04ba099c3c888231052052419283030cbe1f8c355834f10921cf4455c7d32585129e299852d083a173c11c84a709da138c79d9130913720a400b865e901305fc40447eb864a0c9c3f5488390b2025447e45b5910e216448888fd03da0c3c2da92030f0521ce299852d0a4e14dc4858873127e1c3444d480f898a1a92404d045207e3abc10183f710c51fce0e48ead07ee4082147c3db1bca0a3c7e9880f0fe62024310949090eb05fc0c0834726e121be18c82a68943127c25091308f7f0c64935472d897a1a9238ac6b7062e02ba34fc4cf0d11071685581c50d3d15960cd84508017016c041800a8ab3180c97e44af807e3dfa245c5770aaa07642cb427b864e531c24594c484af052c0da82f4831f0cfc12e92f503de09040de818f00321c5413d85d1114e34dc12b82f505f60c542ac816d0f72159439684af09921efc5218a4d14960ca423a90788f7f13241658f4514d60ae4534472d94a22a5c549867385724afa257c4af14d915968ac8559867e097497a81ef048206f413d818f04ae0bd417d831500321c544538d370ab2261c521921b14da29bc19a84df099203dca64924f0f7e29a22acc33f04ba4bd40f7824100321c544538d370ab212bc90d825d067e4bd40f78241003206f413d85d10aca4ca472186f3026e4dda2b2c33f04ba4bd40f7824100321c5469b82cb14a1156619f825d25ea07bc12080190e2a09740f78d370596260a234c6f3026e055212bc33f04ba4bd40f78241037a09ec0c781b502960bec18a80a10116006438a88a71a6e095c23484af8596293a234c25719e616b41e4c2cb148d095e5368a65038716b4679418f867e097497a82e50cda19cc00c81ef0482220c0e185a50e2a229c69b818f04ad0bfe0908d7884af022c2538469072a0f240b48cf31325063e172833f0cda19cc045825d110619bc00c81ef0482063c2ac81c30b4a19ac97a8715037a09ec2e888a71a6e095c23482ff072a03bc1e482bd0c3a12bc6798a98895f0c9c26f86950fae1bd40a8446999e6293a12bc25d0cd607e4110825714a2293c9fb8a4284af0e54234856501ae0f2412b872d22e212bc437813b10e909ee19f82df04f209ec0da8672914f0cfc0f78241037a19a418e88a7036a052ca0048a7863a19a419f81ef05ea4604339471586321c52451c3030d652206274862d0d520d1c35147e98fd23aca108c029042115962b288809133130c44c485382924d0229ac3af0a690abe17382ae8ea70cfc42946c384a21d4a350c31d0d85195631786a085c70b8c32a4893866e45fa1e4c04323e10e1e1e4838684770ba411d45718d5e15c205cc5550171220e1728972910300a469a487580523422437c02918a519d61998f5e85b3080c33a429f86220a7a169c2d305b10aa633382a8851b0c24146440b867e102a42ed39323ad214e13093e6882b0d0c20a4619802218623a9c30f26251d162a7934c85ef0c7494d42db86860b6a11dc2f7047513d627486370d45042635681090abd0f0619e86b104910b3619393c4854705fca3042918e8a14cc296817f0302060c0be824d05220b3418a947b042a169401286d907821e442f2833706aa0a8c067824d09ea3c7c112904685470c5415188828db306040c1866b067a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5bc0f2816d0ff10fce264836106ce03e446c8d948423097410841e583ca1ad40f284cd06a7121c36f41e583ca0fcc20a8353081625ac4a88d950dea1cfc8a9889702de0f64483440b8cca0d9c1b284dd0226102c4af84c90ec212a4379832d0ae212ba205c4dd06ce0d94239870f08150fce0f283530cca0d9c1b284df07e6044c4a884c10ec21bcc6ca43f389be0cd420a848706a619941f984a883cb105424383530cca1384284849b096e525c08581e5066a137c25441e5890e10540f284e10a121f54052849b292e042c902835312be365431a86f311e24434196815a83cb138428487d50936481424e93670bae1a7406881e5079a154c1e944af9b2a237a254c36706ca125c383815e86a71054243835312d21384284849b093a132c4ae894701f205bc48983270efe1bcc3e99367240a1e8c2e8861d12f6137c34a4353882a121c36f84dd096e2574239835106a61dd220ac4150d5e25ec26f84a912d21aec489949d0e061b441a8847312b912a620a86af12f6121c26f8335094f1b8405281611f861c1430e87dd26f212869069366882b1aec357841509be13744b58487122e257c07c82c9018e23c4425843f8c0618d430544158d5e19941b3836509920c443b087330de61f1438093771e8a19dc8d48603082a04dc9e9815f064e245a20ac0ef026e4f4c4688a7111e1102e3ba835087e712dc36f43d78b4a169a1e3c3270a32144c3eb87011b4249d40af43b789be0e121c9c5ad19290e362d68084870b19941b38365092e1cd487886d70fba51c42f5869286ef1394357850886b30d9c1b181198232116c3bd870723110d5e07c844686a713741a8877b0e0e0bfc16b8d5886a30d9c1b1811308b50d2e18991dc82630c6c30a813084870cfc0db824305de4caa19dcc371882509c5cf431fa21a1f4c42b42ff86ca0d9c39942ed867e4b3a171c3110ef10b6e2db802280a311ec6e580510f9e12443b3821e855b133434442a7a8da1fa2151c041078e47f214fc2591a6d0a4e2c58191220a1d1469181f30c1e008a12fc33f04be4b3a148c4d709b22832147d2bd02ad0a366ca828588f6247a084c33d062e133c084426d828638ca12bc7430ece1cf43e9832909ae12f444f872c847305b44fd41dd8d620772117c5ad101d08762719220842f03dc07c8b7a839f073c257401180221c52108c011114d07ee00882568213004408441e5802213d20e9c01105fd070600885e68377004431b41b9802216020dac0110d0d06ce008881e835b004440c41a5802218e20c6c011087d048600881208317004420a40af802202ba0c4c0110815060e0088392830300441c6417f80220dda0bec01105d905ce00882da819300440644167802208ba0b2c01103c904d600881d2816700440dd40ad802206e2041c0110369017600880b280af00440d6402780220632011c0110311007e0088022802f08440d2401180ae009c00b81350022060400f817d00ba020c894821502020c742b680ad004e05f4a2e8f56815b005c0c08027026a020c894805d02fa085418e856d0022007c08080570e3a05941538f55122218144804083804e020c00b405d802e009c0bf817d18860172041c17f02fa310a02bc027002e04d40fc8290807318b48de4017807220a402b8027015a211c00b8841290e50c441183250106198441040ad807220a402b81810cd20b2c412831b2322214201cc17d004e00e418a8181042e169402b875b108e173402e4057804e02b43348057105200e43da87ef063e0c8419e882302de20cc4248841097610a4a6a405782ce1f8c02b884909be0c0c193802702fe0d3c39e910d0fa6192434985d51045015e05683030fc60c9c013817f02ce0d3c39e910d07ae1aa402b88412056209c27e82ad23124204316883a82cf095414840578686015a056c0ad1052005c0b840ad908e009c0c0817d0072017418a808b042e16946794083860a009c0be81f905220d3c89e873e80bb009c0c0817d251600e202bd0070c5e4d14151402d812a4b4c70040278a66149c0b380dd01b60354013826b04ce0984056802d01061722016c24d02fe05f4208805702e623f4431888f06020c941a7873d0e4e00b4822805d204100b60f685ab0bd208cc0c182031cb200b47f941839d5a38bc40a8ebc82e710440be87f3101201741fb83f31d79017678e8e8b1dae42b402e85d8815b149c0088389004e035413085330a5a23a42e740838fee45a2018c0830061015e76681c91e2a426c86f80830a9a080c4988030804f03740b3852d0a4e00440138057070a165c41692dd111a43641db8e7c80af059c06d802700ae20cc06a80dd049a05fc1cb80ad108210a481f8ecd1e2a39f4366805d01063f3436e86db22e24a740c580ab0bf6136439740ad804e20cc126816d02de1f8c4148327179e21a441040579066149c008817d03923ab41fa83891fe5009e06a80db01ba059c296852702fe05f40c181c91faa396477c8ead00ae06cc4238027072e0ef42cb901c804f020c01383e70fc209340b980750dba1b6c41b86e50d8a4a7404b80f3053e02b20d9c17d02fe3f540e48ead00ae009c1eb8841085601d436d81b31ffd060e06d8183038221040b7882904da1a8400b41c18306208c06d8167049a14cc29381c103f6211c8be882906a20d5c13484a10b8e4aba0fdc18302ce) (ReplayFast.packedGroup 6 0xbfe234802d09b2049425f836706ca25ec3328311092e1cd417f86fd0f9e1e3480687c912bd001e003817088d311a401684d902b2049425f8007095a0f1c27b82d10f1a1bd40b883c1270e257a296c159000e31da275c31d19c20e049c9855d0d0512b60ac800702e210fe092843f005911a6016840b005a12fc1e382d718ce04941b1896b0d5237621c6c46d08d1049601684bf06ce0d9433384d71d5211ec1c686fd1e8a12b42758335065e201420588bb11be0494293c635105d13ae1b38365005a135c25f86671d52102c01684bf06ce0d94977866709ae3aa4236852c895b00b426b84bf06ce0d943338ea9082a00b426b84bf06ce0d943338ea9071a1bf4254c14321fd0d8607c8360871b00b425f836706ca199c26b849686b31a1424d87a286a31bdc3b78360851700b423d8526805b001c4ab802d121a149c239896305160b2c16488c7095e239a145c00702e200b60038957000e130c01689750cce0a2c379816b1022137c19a83511b2a12a44388971022209a4a2b88e68517001c0168975071a14ea016c007051625c435484ad000e00b44b184eb102213744ab847306b113ae003828b12e21aa46998625069206340be915312824bcc44e827110e100b6003802d05161aa44b8417f88664932016c62d09d2001c351864505ce0b7419e8347121a22740bf8007051625c4342849b099e18044a08683000e0a2c4b885a5005a21c42df81c082ff001c31684e90d460cf4486900711ce19141458971058a05fc463428b800e13ac486828b0b0625049e8856c8b070a2c0038583113a456435c88708b07001c275890d0992160619285ad04a61a92145c007102213ac486828b09ba258c96a856d913a0f6439f86f526ee001c07c89568517001c275890d09920d941b386650ec21bcc9bb83270f8a1cf418893310cf20d3c301828b0b4a093444288c710e2344442144eb89921994003836706ca0f044b1816b102213743998701000e0f044b186b1262a13aa29dc16b102114de1ed93668a671cf43e984428a5b1f5c22144eba312239a1c6c36706ca199c1c644ada62a239a250c4eb015a05a2234c4a51fa5110e34986910ba21874250443f88f611d44af83c112a1105623d8902881711d423d895086c30d841b384b9088d0ff6320846a87f709cc08582bc801310a400443c786ce0d9426c8ea8876f13b408442f782d6205a0f2c0070852204204bc0bf1921001e0b783b7012e001c48381e511ee11c41b08367098603e4223876b0ee2443437e83c7122e365429881551226216c16784cd0d560bdc6ac87f8878f0d9c1b2866709b61d821dbc00702de240a1abc6ab22a5025e241809686a30d9c1b284c3234e14c204bc00702de025c48b8903000e079447b836106ce03e423e84c3088e1dc437e8d950ea2244a04bc00703ca05bc47b809711fe109c0b78007012e23fc333836106ce0d940b687f9098e137c3be87610eca1bcc1fd83fd1c023d142d2808b10b622c4229882a812f001c0f2816f11ee0d841b3816d0ff2137c25689030ed6130c23e8356810b150c29d400782da02140038377012d001e00384cb082a10fa042c46d09060214296409786a2079404b4351800e0edc21f83b7078e0d42042c0850a4e25421e3c5430e7a0b2c29e83c70ada4a4c35a8ce110a90d461a883b782da001c0f28415076e102a20ac1e50996105448e43b7878e0794236844309c2142435a83b6888711b400381e508860f1c3c2896908ee24ba1e3c4df0cce0d9c1b284c90ec20f1c379938a8233137408c4443923a11dc49d443f8a4e24da205c40b1009105623e8936878f0c141b283670cce1cd43e7867706521ccc38085190a1e356416583c70f6e1822205c47d0ff90e3626f8760870b1d5c223435182da14b2004c36106ca1052003c00902b20f9c003846d0a4e02142418950810b13741a8919d293900260f28085001205b429b8816810b109c0b687fc80130d841b2838c800f021400381e500120e141dbc92f12ba11f42b6438589be07943a880979266257c23e8526801300243a8895d09ea0c0c193853d069e21dc129921b1141002604b897b0cce002204bc0090cce257c27a81e51266109c18183270a7a0d3c43e824d04a622a404b910d02c2029410888f1058a4a4c4684097898e0d841b286f30ec6055c9f483fb01164c844684009898e0c0c193836706ca1d8423484a8800f0c9c0428009000e000c1b38365128e0c0c1c283b70ea2253433387350ec21ccc3ee87430de61c047c3853d02ae058494f8096876f137c3a8894c870b130c49b408583ca0e14264832703ca02142d6840b076e2532205c40b064e53140f280850b5a2194182836104a60f648cb873f0c061bd48888155126e372c22186af116a2174852440b864e53140f280850b5a10fa042c327298a0d9c1b290f10d4a137c129840b010a253421fc89124362192042c36106ca109c042440b911624cc90d885e870b0d841b287fd1002109c1c641e583ca05b429983850c7e205a1c2c40b03ca16040b6881d065214cc264838509b6202c40280f90592031c3fa843f0fc9160620581e502da15c416487f48adb149c4ae4537a5260b2c3f8453383ca102c236852d8a4e201220ac305098a1052293c36106ce13f626180f911b24e2a27ac7090e7d12be139933c882b16b439d914e8817)) (q (ReplayFast.packedGroup 6 0x2fc3dc82c9165104560478687097e02fc3dc86ef064a0b241298bcd01f21ec2087c7af291502ae25d82b2811f1a1c0478b2d166e12ec26b84f90f1a1bd43f88b2d09762cdc26b84f90f1a1bd47a28b0b0c2a2cbc44c808b0fee28ca047c08f0d0e12fc3e482710155023e343808f097e043c3e0887e821f1bbc5bb408f8d0e02fc3dc94750fe60cac3e084fb0f1a1bd43fe851505ce1fe408a810f011e02ae3778bee811f51d405f84f3091e056448a8bf701f2226404780930a5a1bb40558f151db60d2c8ba8be506e23c1a3fcc4fb0f1a1bd418e87f90116054c7d98fb901de52023fec11d0246020c3fcc6150dde29bc3fbc2670e5d123e3d7848e8feb2fdc07c814700e629bc13380de8fe71bbc5d747f19c022a7a3f7ce011e8a2ac23f5c31905e11a8e1818f450d45093e192824f27651fa69c58afa8fcf4e2c7a28b108fcb0c0c17b47e397ea03e40a38073230629b23f0d45f1c024e1c56a44a18692027404c80cf09410ace04a82b28f931bbc56e47c188f61bbc5fb47b781f22dba3dac76709f6188e23d8c228b0716b45834463a6e6185c011434b890a139c23192b31922188c24d86470d7a347ca4942f1a222160a0d3c31504e60d2c98e81a7024e0bc23d7c5d108390bc617890188f5700fc01e857926a11e5618894de8b07404c2c147858baa21823c0c5d512c11c563ac84e7083a1f5492587148efb166c2bb85e48ef701b48ae4569828638e21f1c66b0ad102b628a811d09420f8c05647798a9e4fca1f2c3e501111dd627491788ee32814a658bc48ed71ea4a3c47639b322a6234bc1910af244a2321c1f101110ff627387d5083a492c23583fd0c861c521f0c4e7083a106c90683e10afa1a5a3b0d3fd0435083624d849904191d6e12d81ef062a405c2d3426da236051413647579cc204f47224745a0ca17d486a85ef21b517d62f585f521ad1cee0a5916e8e6b3a2410c472f83224984894471d9e9e04dc7ca40b187a60f3405883888e2b167c2f2470f932a1bbc4c047098436156c10a47078a7616ea231c46b0c9e118a185c29116a22d0c1858b108dcb0efc1d98e668dc712fc27d878d0dea1b8c3778b2f1b2a2cd2371cbf71b2a300a36ec4290ddd0fb61f6821e8db718549dd896487970f2c02083d28db3482c8d746cd833a0702362c5d91a5d1aee07c8c228d474e1c5ca46a193ce4fa44e1469d81ee26b2348d21f04311a365ee93e916d51a1e35489768d072f945bb847f10fd19fe4ea82c51389198602092648cbf052c9da441987b610646b581c08cab154c1c4463b89b232b22e0d24b08d50ff627483fc8587049c08f801e845b08b413982c28b7717042dd802285e3190c31d82f084b307bc12c82148c93103c67284128c8b16341e546419eda04dc7dc46398c8e0a6231bd2e10a6a31e484140ad824602b40d380888b1316242c780228c4b11fc23d8c0e81f70b241658b6880a303ec02846239dce525a305c47b17cd182630e868d0489041e00a800d020d180619e817c851f0c0c1474135826a52fa2f3c21f183917662df85b9004516d630a900e8b57148c8ca42a98baa07b415487c48b071bd4884456d8a6230c22aec2c9159106561a2814903de0c648f18195004514ee33691808a3b0ca41938a12801717f431187810a39000e001800a82ef000c0bb451d80061472296c0030d89146e1938325137114666e990f522d5125623e84948a2f0f6c93884b506de1e52289c32d0222143e07c924e895b132c24bc48706ed11a6357915288b30fec27d443f8596292a20ac2c9164504be9808737025d001612d800486170c2ca6f440b9e8a2d8a1fdc47b18650fce23d8a06878f042c30e882f16250d9e9fc878a86cb20bca4d889282fb13b40be43638d524bcc0bec6a30c4a05f21b0c319032209cc3e043518652094c8818f8685ff1cfc1ec425784a6095c1ec42f784a60c948d242d786220b8ca4685eb2915029e139947e80b7016c05386f52222000c18884c926ee055c8a780e3005e1b8a158c313051709cc6cc800883cb185435b9172824b09cc995410984ae51c206ccc471b5100b616e8e4280131c043eb8da127a61874085882e800f0cdc15840038212049400189170516257a001c007021200b400181e50c5a25dc8de86a901b20b5c48183d9001222549e8893685af0a2c001800703ca25dc31691bd0d5203641888109005a10549c380f906a107960038349021200b425f836706c60b5c205878b0f1a1dcc37a876d1e8a079445d890312a20b2426a845911be116c30e83fa81b3042448983030bc620c445040038e861d9c39f86f5000e042416b89770d520bdc1888003270e240a001c02d097e001c3a1876705ae25dc35482f70e7e1bd467b9111201a146c28c80030a26143c28b828b1e8a00243a380d885ef0424489828b12b90b5e084802d0816328c4a8828b120d001e0038109887e05ac17f802d097e0d9c1b2810905ee199475484d505ae0f0440542ff82120bdc09283f312bd042617f843f02120bfc356843f005a12fc1b3836306ca3764754410985ae00b408484fb0f1a1db40f2816b100907961b0802c8213134c08482d702d6079440042ff85ae04940b5881c85ef0bdc16bc02d097e136423482ff095a0f1c27b866505ae1e2c3c692e5221a1bd4085852d1226044c7a291a912d223344768641105d) (q (ReplayFast.packedGroup 6 0x5840af84f7014a069a086c4290219043e3b28400821b043c106810d007205ac4de831108c5043e01c83c1041a043c086816b090a12ec18584f909ae2864146829086171e2c3c687d322221f2426b833308850836087810d097600e426c84f90f161e34886911109d60f04242820d04d20c2c64e93d3014a042c99b430b96b61e0c556420d89d612ec26c84f90f1a44443c5910d021a083418591a907262c9a185c03907820564086833708f61cd418581590c751cd619b815905be0c547218740841b00e41e084eb0976136427c878d222204342e083370976136427c878d0f16056410683130c7709cc7218b5b05e21d022e0c4bb07261fca275c4bb09b213e43c5910d021e0cc431d815f014a042c2429336834f042c0d342b388f628320d3c46d266d043e01c810f0566069c1598039021a043c27d816b0f1a44441c989bc8567043c27584bb09b213e43c691110072043408783c105660e4c5ad42b38976043408785c10fe612ec26c82b309f1170625d84d909f21e2c3e98da10c3a44349e9810b00720434087882f041b12ec26c84f90f1a44441c987e0834f05ac23f89b2821f00e41e0810f09761bbc312410f8072043427d878d034e043c88883c102d61f220d3c1a700720f04086820d062613ec3c691110dea12ec0878e010fe232543f182690b05083625d810f299608320d3c4fb0f1a1bd401c83c1021a0cdc0b581a70b821fe422e82690f69069e01c810d02d613ec3c686f5078200042e087f906ba18d419b9019023e049c139831302d60f043da931b03f6020c39a819b034d1fe627d878d222212ec37787f7943250a44e845c18c6a12ec9f2810b066218ec05285c08fe7532c59347f1a9962f623f1c4bb0dea0bc4a6583ca8fc321fc58b47c9872628623e0c07102511ed63ac87a28e5b15fc97c46ed8726264a371c87f139d0d662d685b1135106c608580a50ba24aaa086c1b106b212ec08686250dba13ae23f847b16750436214803903620d640b5810d0e5a05ac25d84eb04d21b8ca6589fb141a21fc24a89d10116185439789948dc70c5c35b8ef717762f3443f849516d2022c30a872f14c113ae0b584fb0f1a1bd43c5910d09761e8c26c8331299618ec0af80a502160f2c31a85c0821b0434087c4bb0ddd04360b5810f04d20432087c10f09f61e2c88686b7062e3bdc376810d09d60dc484d410f821e26ca086c4fb0f1a1bd43c5910d0eb24f4c64e810d1c021b8c42780930005043e59d8889021d1c5643f89d087973804567420d90fe2da20d8c1b100721adc2428359041a0f2c08284291eda03440a08e7c836300e41ac84850d6e42fc1cb844d041a0f2c08280cf01a23dc47698e8307a600bc0d885950e291e8e70089aa8eb312ec26b86ef01b2265a3a0c9bf155a136406c472d937e22940878b528e2b52dc82046ed936e4cec59046e391322a922d9cb29299626fa1acc3c1007101b609b815c80734a8403685b3007202fc3718359007216cc03680bf0dc612141e546e38f721b8c21582c917611b8e92586868da70b241658b60802f156c00b45b387ce16ca2fac5f70be90d8e27683628d0f12143d1458588e632d214fc1ef053d091e19f824685d71aa42c242d98cca0b62022c2eb008906ce18c81b286b30d6426b842b16720c0c1a8435986b22d2c12986bb0f61189e0528ee71b59182e19283271369175e1658b8287c30b2c1648b5e8797107438a857d03990e361928329064e26fa1acc32506522d2a0dac4d90fae1c043c68da125824f4c64e84f70c3a174408580a5071901b601c806d0b6610ac5ed406d807206d41ac806d25f610a459689e517de0cc430585fa80db139c24286270c5a1e8c959920d039a10d49b3806d0bae16241e580b7003d0d66242803907c20d644bb461381ee493a2e0c4e70b8117ee6f49079014a1eba0dac1b507c200e22d9c4290071083669788c1041a47ec8cf43e188522cb45f784d710061f743b3821f17cd0d6605f83e0836b00e4354824905ba10ac2148bdb036a12141ac45a99c022b720dac6130369002e2d485b3001517762d6945287fb1d641fe452d81c6000a250c47b13f9118e8a787cf0ece13ec23d89b6869711ec505432b8b5a1cb201cc039254104562d682e2821f136425d84f90f1a1bd43c5910d11324e1c04982cf0c76057c0868002811f3d144e14039822a02fc3dc8039011e043c146832a821f0b245934039822a00e41a58463017e12f4087828d15f61c34611446389420d2e01c80bf022a023c23180bf0f7225dc1a5824f05922b3201cc115007214b425f86ef064a094c1ec872d0e8616b43da452d8072128604784bf022a02fc3dc86ef05922f6201cc08f022a02fc01c846392ee0f641a5c7430ece0d2c27d4039817e0d2425080ad007217442eb85dd05960c0c1928253069e1ec43a080ef01f21b4c5c985fb0632118c0cd848f853a16947fe4115811e045459a828d165d02ae5f68c0317ea2b6c26b80aa822b045404792fb0f821b8a08ac0bf011e25dc2478115069613ec3c686f50fc1045605f8c9102161ee43d2811512ed123e5f6828d17cd045608a834b056613ea1a5c46d07c10ace3c69111072504565fa847b09f621fc3c78b750de21f8a047c1150d0e023c05f87b906960aca081c275013a040a1a5c4d7097e13e43c686f527160cae1648b208567) (ReplayFast.packedGroup 6 0x1ed21b3c4bb294202ac23a84f70f1a1bd41348367137e319c167938716a50d9e25d94a108ea13dc3c69111034e515c3e440aba942284c6d480d90f161e34580910d222209a48d4839317a6515c61f4019897600e427984d706ce05c40a4801908ea13dc3c5878d0fa61bd48888d8101562b047a284290dde0e4c5ae8b1b175a0d1405e81ef04ba1454334869283a718640e940ab8976135c23a84f70f1a444437a81491e8a188c05e84290726196c05587ef0d0719a418d8273232207d434181d28cb708440b3c16716e9188e25d84d708ea13dc3c686f51e8a38041a09111029210a4377839316162cd454f831904e61e4405f851503e21a0c090401989ae12ec2148da90dde03643c68b3115ae44441a280bd072600645fd85d1042225245d4436789ae12ec0b5836708ea0be427b878b0f1a1f4c8888d810cb610a437783930c4626ba32dc4bb09ae11d427b878d22220be41c986230976135c23a84f70f1a444417c839308521bbc3ac89bd078f09a4a2b436782d6135c25d83670cb611ec2148da90dde03643c5878d221a44445a683930c4635548d48ac886cf05ac26b84bb078e36a406c878d06ce269437a800508550f1e26b84bb085236a4377878b0f1a26e488686f5231e4f4c7a283c68d274ef4097453397422d6c0028b0686db12ec299811108520db232dc4bb0cb619c434984290dde188c4dc4693897613dc3c587d3066a532c6f492c1014a174421486ef01b22c8c2018ac88cb712ec27b878d222214cca6584fa8a671e545e844fb87262842215cf45139501e603c80de85f30cd463341a78662319a091c2f1187d04760b382f90365043e21584fa807300e43f880bd0f721a4c08781a70a6604744408800823b02f43dc811d02460c8c96a8bc4824712fc96a8c2f298a2bca08ec345017a4e74091811d0f7207bc12e8083276e44a496a87f88a671a4c3f88039068a02f49ce8123023a1ee408784d706520b2c32d8805043e1afc575846d0a66531a32dc25d0ff901b625f84d9064e196c27b806d25c91a4e01c810f034e1ba44408bef0dc227941a280bd0f724e7408e81230d260432370c88117de12fc060810d04222e94a65846d0dc11ba60d3810f0072202c5f684d70dd11a4e12e869290174b545f748099e8a2db2402c78d0dea4e2c1648bbc821b2fbc5698be709ae0432400c2c917891ff60f78083276e44a41648b608dd30fb45f34693974a0cbc26b81ef0032020c9db85d122521a4c5b686e90fad1fe65f78bc5058a2e323f8c1a725411b2e35b88c0834f05ac0d3430b848e288a0d3c039021e0f040d38a0507821364131830b043e308a185c4d90f161e3488686f523524afc5e28b8d28ae0c4c1398d99185d069e087803904c612fc0d386cb13ae0cbc23185d106151b2e26b945714060fb44fe41a78072030425f81a70ba2118a0d3d329034e25822d4c9a10a6227f2212d2bf16c10f867a289c685ab16c412a82d4839717745b3410f821e072c01c83cb817a1b2a142c39316e904560cb81e8821f10a401c81cb021e045405e87b9050a02f43dc84bb09ae13e43c686f5271638041648ac6822b0d1405e939d024604743dc84bb03de097400c8083276e174489483e1017a1ee40f7825d068a4e7408e812301064edc89480fa821f10a401c81cb079605ac25d811515ba16a42d880d9012a043c37c41158072072c1e5816b0976135c27c878d0dea04540558e0108491a0e30a93d4884b12ec0b580bd0f72135c27c878d0dea2b044a485d1084a098450f442582d61fbc18d8345017a4e7401082ef08490f2e1a280bd273a048c08e816b0f7207bc12e801901064edc2e8912908521ee425d87f10fe61a0a142c2c907960a145e647f7a7162b1a212c6db0fdd0f86a45842501be01fc1f047f380fe037a3f8c4d7129213e44a18b5c85ab0c045e782d5040d1fa619494c68e6b0cfc8ee46c584c206dc03f94128397072c950465b89521bcc09e865a8c7738043f48adc88c7030420e42e39e8a380455e41cb8782072c01c826306720b8c31d8a190d6e515c22e84628c77098c171862389ae098c19c84bb0c761adca2b845d1b521e3436286f50c451b1625d878d0dea3d1439a89c08c771b146d480050f1a1ba44e742e387820b8c26c8339097618ec35b945708ba13ac6d4463b897603646d48b070f1a001437a8f4517410b8e19c836909b20ce4171910d285e46a417781ef1c8618ea171c4d905c51f8e3c5878d221a1bd48d483ca8e6b10a44a485d11fc900762e8801c8d8b03644d4463b81b22b321b3c26306cd188e7a28e011331072e0e5803885c71e2c6d441cb878219c435c81cb0c4626ac26b842906b20b8a311c1cb078219c4002879509ae1fdc11a89d083970c440e545fb82220cb430944eb8f161e3488686f523523d145b444a186221b1a235c8c10932126c9b9831704d21b1422e863105ce1b6c235446393a20b1c4f042079c02025410343fd81aa515a106cf451569043610f91470a6100e61069473021a00e410683fd07822d2a1fec10d007205ac10689b5066a17ec23d8b42841b12fc106803902d604341fe83c114090ff61068039021a0f043118039078208340b5810d22ce4f943b880a502160ff2106c4bf066600e40b5810d041a1754185c4a120f1083640187dd0e0a1d9c10642919e8a2c3a106c4d90662)))) (q (q (ReplayFast.packedGroup 6 0xc643d2842b03220a12175c3190cd61aa430a8d2f25e616e4175442b89760bb426a847509ee1e34888840b872629b2176c4eb17f50a169a981de839709a4005833d06320d7c358800a8337066c5088429051a281a047c12f001600e417684bb039610ac26a847503de0d1c12e84f70f1a1bd4888840b2996023c0a480bd1922090414280711dde1e42215c4bb0396135423a843d09ee1e2c3c687730dea44442058117050a1aa4699861d22460b1c5b7440ba57e2d720e5c4bb16e22ea400c86f30dfa44343e8865d13d20d241b181ca85db116417643f1897636a43c5878d221a1bd420591a908550bb6097800b04d20fc401c800b05da0db40b584bb08ea135427b878d222210a41c986e286db12ec23a84d509ee1e3488881a70b810bb6176833d06c50bb60cd816b046b272c11a84fa833713641b6412f801619ac279812f04e6066c002885302e1066e176812f001600e42b5800b026212ec23a84d509ee1e34888878b04e60c640cd81650eda1bd41688bf5045b444437a91ac833712ec1c985b482cb06443358319232207c41a1827302924c740ce819b02ca04848de822d192116d659a81a713d915ae275813117f513ae214828d17e104be0978459a436002a097c00b097604bc26a847509ee1e3437a911105da10f49518284887b135423a84f70f1a1bd495f843c85db032c005412f801600e4176812e887b270c0d38b0a850b4afc14242d188624e1c44c80f905a10bb625d816b16e2006437e87d12546072ea148bfa825f04bc6d484d309b250444f4412f89761e3437a801901970c5413486b11ded00667a28b708017002c00c8039019604bc25d84d508ea13dc3c686f5069a18ea097cb011c021bd43c6842908b1032e25d80cb01f604bc26a847509ee1e3437a8303270e072c176832317990bb618184f70f1a1bd435982c9049a18542758a6083970c0c27b878d0632072c19194b117b209743d341cb89ee1e3435982c9049a072c5ec412f85922f4a065c0cb025e12ec26a847505d9108e18c81ef1966214a176c27305da13dc3c686f508790bb627b878d0dea0c6487f80ef052a06443b1412f80da284c0978367187d04be214828d1865032e25d80cb09aa11d427b878d0dea1a8a065c2cb173500861a280cb1af213bc097400b80320bb40108423001514ce2ee8aaa884712ec23a8d750f2e1b5c42686210652108ca6384bb1aea1e3437a87f689530bbc1708298884712ec23a8d750f2e1b5c19494c7097611d46ba878d0dea15ac25d8475109a187426b83030852537c304871914550bb6010801900720bb421187430ece135c10f873f0dea380457a44238652531c2ae42ed8016006401c84230a6612a426b86f505d914ce25d884d1aea18743c686f50a66091c7008a26887b43fc077881286d72a9c35c8b5483672bfc1f68af48043002c00c8039087a06cc1b584bb08ea21343108d750f1a1bd419490790ba20be432d85b503de0974010898506061b240ab45b58b6a28c232dc4bb0d7d16d6133861509d50dae25d842929161bbc2e8841504ba0dac03682c913b506ce21e800b003200e425d81b308ea35d43c686f50ad7204c077877e836719a40d9842389ae200c21187dc836716d451c825d036628e221ec019007210f419484d7097615ac23a82f9109a35d483c86210f2e174436b86770cb610a437789df06d62c9a33bc24d04ce51c452f456b89ae196c1648bd0887b002c00c80390ad612ec23a8d750f2e1b5c1948677087a0934181834e887b12ec23a8d750f1a444437a832920f2174417c827306321afc36e8191087a0a5236ec6ed06d628f235fc4750f091a763e988028cef135c32d456b89ae15ac32dc30529bd15ae25d84290dde2d5454884b183de1d4a211c7671b510bb63c68da88397444418286790b4a5262005c0190072002c16581cb097611d4426862108460c0c25d832920f21744426861d09ae1acc126825509762abc50d84290dde0bb454d44238606135c25d847506521acc126884d0c4241e42e88d750f1a1bd417c877f08460dac36e87e6884712ec4e0898308521bbca1a869c83970b2c19484d7097610a43778da929162c4c3c587970ba2030488686d7298e2ae410881ef04ba2d8c01091a91395002e00c84bb0072002c23a884d1aea1874310878d22220b2c0e5842308521bbc58b8719149d108e25d8d750f1a44442ee400b8852135c25d91f909f2522c2b5878d22220b2c45e8b99060a0b2433c800b0ced092e8c8859d22ca4982097c1ef0496108c03884b1025d0b4622382d118c1188e1fb8e2a8c3318843bb46098dde2aaa2d9c52b0c2a48da299ce01154d03669b4878a815709840db860920cd006625d803909e6006405592e917fa05c43678475085203643c6878f0e362b7437a91110de22ddc1c98c0306ce2ebc08b86150a66035406d87f48a6729bc275c1910e5e1fec14d43678cd20c640a4834104e6464498e81f10c2a4c6c9ea80b302424062055c039097605aca5080ab08ea13dc3c686f506ce14cc27580050fc61e8a275c78d0dea3d1427589d08a6705ac25d94a1015611d427b878d22221bd42d981a708521c543d187c904d207940c8870e86cf12eca5080ab08ea13dc3c686f51e8a3804888836704420e4c299826328ad0d9e25d94a1015611d427b878d0dea10a41b38741034e) (ReplayFast.packedGroup 6 0x23c3c5910d1316197452b410d81b2002c01c819b02d6043433986d316d9066e0cd80d9007204b4010800b0d5208341168105030e3cc20cdc4bf033603640058285011e1e3437a816b10120b2421242858072002c06c819b177e0b24195422d822e044c4eb420d977e0b1c5c3419b81b2002c01c84bf033611d4047878d0dea0f84a6584248337309c5df89ff050a2e1a086c36d17d1036601080d9254604320c3c0f701f22e12086c0d9021a04c4010410d801600e425f810d030e023c3c5878d221a1bd47a2820c830f2fa403689fe821b502c01040d9897e00e4005802101b2043404787970dae0d8c0c3822d17da2a0c317819b048e0faa116c78d222208b4148878d22221e5c36b874707b218bc1858aa285230ad4569422d84e6059418c822c830f0d8c25f80390016008406c810d011e1e3437a8f450f2e1b5c8888b6d1716514c0c383d9052250ac523436381b24a82106cb6d293a0f82086c4bf184e2fa403689ff021a2e1c31791bd03362bb4a6283250bc62d120cdc2730292066c3df81f32636183c0c5410d85962fa206cc16b097e00e400580d9021a09cc189808f0f1a1bd40058d991406319c16793871841043625f803900160364047878d22221bd41f08c67034e0b3c1488f4502ae2e2c04582b50cf20f5c10640d9984e03640b589fe81b313641b140218016008401c8c2901b22fbc25f86cf06061e3437a86bb02a9036601c800b004230a406c8475097e05ac3b840d98042002c01c80d9021a281461484bf0d9e1e3437a8f45171a308c298836715e5043661484bf0d9e319c3c682cf0dea4e1c61140d98072002c0108c29185e12f4047878d0dea444480693771e8a180c0778a7117190086205810d001600e40ae80d904ae2e9423a82570652052426b800b007212fc18186b320f21b4c1a882550ba22c7c0108ac484af11d426b832f0c420fc42468d3c82bb10ac5f4410d885211d42058257001605741a08385063609cc1b3810d097e1b6c433884c870b002c25f8475011e1e2c3c687d30dea2024426861d10060f2438c829082bb0e1440980ef097e0be4047815d13c90e1625f82f9070a2792214c40b04ae135c005803917d20c0c03682cb06a227fc5c386831689102e0b5800b0072102c21480d9801611d426b80d9091a12e421e83f113ad10f69af8bbc81b30be404780d913ad10a626b89ff177e46a4886878b0bcd102e12b800b081612fc17c808f0f161e343e986f510060f844da80050b51102e0058039097e27fca2b8c1d04c611ec3c08b4484af44ac01c800b0816095c047878b0fa636043c691110dea11d421e84bb08b210a45d244bb97da4e2c6104459a2221bd40a48803056a10a44048b2d15a609cc39b8319005208b221ec16b0815095e613816b17d20ca41658257021253145c38b45049a2bb408e842b85922efa214c3290212514c2f59078881712fc005840b05f2023c501878b0f1a1f4c37a91111b020f843a389d71342105618c84d08817135c005803906c6309a200c4d70de61bd437e87d30f1a1f4496093f109f10fc66c081170c310fae578824f16910fa69fc8b44870b0b2c4e3436d85962e1a1b5c7d90da2448a1b1c3ed18390cae0b58be885ef072c44c83f507d60e120e5c6f303961bda176d15316690bae8c285490e5a2562171c26308b90b4619e826908b90a3608b811313a50a1626c85fa846b188431541cb8ede0fa20e2c60528a1023e26a863c803309544bf400b838a023c00c800b097600e418186a922a64c540e584d50d9e1e3437a8e0105922a7421482f6839715743868414838b023c00c8303001600e40e584d508ea1b3c3c686f5222238041648235038a468ca6f8acc846b12ec19282530d65072e0e5836b23460b242ae86b917a1072e192870d04a60cac57f41c5897614ca047c0190016023c1a684f306c60d240b8408f8032002c25d8039046a0a1426a847509ee1e2c3c6910d0dea1db4888949d011e0a340e291590395071623a84d509760712146c4bb09aa10a43f241c585a22d42047c4bb09ee023c21491a303890a1690d8b55064a094c3d880f9186108d600c8305046a1354a6f42358072002c00c921b046a10a41468b4c846b12ec2c041cb83de51f404586ed04ba44a20e2c30305ee1f820cdc1490f7e0594930412f86324642047c78d0dea3d141648b668033023c01c8019025e12ec26a847509ee1e3437a8e010976135423a84f70f1a1db437a878b05a22b52097c4bb15ae072c700401982d6002c00c808f025e066c3568475067a10a422e83731a5e093424c85a50d0217442af419b8016172c19e86b108ba098c0cd83590852437a0cdd31506d904be00c800b025e1ab419e8039026211741b9812d04d6098c24c8429038a4bfc52d412f801600e4a05819a812f030413081b725b1006604784bb0072025c0b5812f0976006456b81cb8df21bd404a87650f1a10a46d485b10801025e279809702e104be26a847509ee1e3437a87ee812f023c0058039012e12ec23a84d509ee1e343b686f50f1638041688f45156d025e04b86ad09da454ca0883f109b2269413889b8812f12ec11a84d91b521e3437a911107260b8a047c12f011e072c00584bb00724a841a482eb05da135423a84f70f1a444404b828504ce102a142c349029219ac14281ef017a1a4a142c34905d6)) (q (ReplayFast.packedGroup 6 0xbc2003c4d916b60b64886865d000e2c9a1f0c31b137e135c0cd846b137a0fb44db431b833611ac189833d07821ac41af848d06360b4413582eb07c212ee25e84d9299613dc54e91cf0f190c6e0cd846b091a0f042358b5506361e2c886865d28162c9a246c3130d620cf41af83c1137a26e425e808f0f1a444415a8269132d11e61e392a088df258498b8de885b31e2c16c446b899e1b2a22cc13f02763cc2225ce51026e38fa21dc61703810f5e1eb800a87ff2b8410f43f1987214c458343ef8ba252ba1f0c47508f62d32087c479021d0f5e278874c878f11540054367a81e2bea1aec4bf20f215440a19390868712fc451431b88de2d42185c5d10a6d0b6610f8b5082630c1c1988130850b0d741428b73004250cc5ff428585960a141338a4c850b0b2c142826114990a161658abb162a0c94010824b17390a0e193917d0e7a1cfc886816100b6057a140c32704971324a62413183da16bc332824b05020b64098424b8cca4ac4141920104090916802864d237908d611a86e5061508d61d683b9077639aa103ce79272a0e9c737410384ce172a010c02103d6040a0b4c0e523b5040e103816b020600840b4820706ce4cd2108c09d2395040e01081690322099c30a92610205081e010817104d2081c0b488e1042211ac168845d064229744c88a97151208d4547421184d20c740c8835f22e63df417486112252176406b93752305040e894892302063c6a103c021078e05c20b4c3d7040e09145b9821102d109161038925042300843cd8210846703040c18244840f081ca048925040f081c125823316662dcc5f589eb01ee131ca5c86f30fa6161c9a18bf88467092c1038233059627341818587284a0d42125c15902e1081e1038c831801081e641820684670b2c58a41d38686048609081d2840f0b2c5cf41f784a608ca0f5c0a11a8d079605a92ec83a702fc28a41bf861a4a32098c2511fa100860988021037e05ac56c41bf804205ac010866907de04c41258c01037e2eac197802103ca02f45f585b11c02025437986f90fa61d946c08bf917e60ffc5f0848508c61a3c0e641bf8042079405e8131050a0f84334831b232207d40fb81eb04e60c342d88207049a06fc0e94285804205ac14243ef899e0d02142c1310042079414283e189322faa142cb7302d202f495187b918022fe470084db0de61f4c0558a6a83cb04c40108b3304e211545f5402182620a141f08ad9134e2c1418b83f10d6e2bdc2258acb26761c0438286f50fba2264010826327bd00860988ad908962b2c088852b0d6e2304267853f15de2bdc07c8615160a137c19a8667062e2aa48fd85d5145209ac010869503ca0b9c30e87a90db60fbc7d3843b1f8d112e19b845887e304c41eb8ad887c305c41f082630672112c1f843e187c205c44dd83f10d6e2304267827114010f860b883f107c2098c19c844b8d6e11721f0c3f1050a12340b886b71182133c25d83e126761c0437a844a89772d641388c2c87c30f845e0435d86ba068a246c171066e0fc422cc273062e00842d9444b8a62380460f43f182e20f5e35b81a2850b04c41428ad9067a0084514428584960edc125833d0d5a454c0108a3b04e22a02125c13104962ccc142818117d50a1609883f084970634098827117d505a61638baa8263092c22c813102d2092c5778499026205a41258aef099e269c142844b16090a16125848c8263092c22c824b155205a45778131160a11541818285134d04c6165813115750d1e26783468497092c267834718ed092e1eb824a893302f421e43d798ee05a41eb8455817e10f627785ce87af09549518c2d06524ecc39f86f52716307a1a3c669068313bc0a483db017e492c25a418189da04d606093ce815f0d1c354932f026a02bc16f834103021b9c01143418d5218348c941358a52177c09a424b82d20b245e0416985aa0b2c55d83d708b2185418d83e70cd209cc8c8881304960d0425793d50ed61a246978afd235e2bdc24c816908aa11cc067864f07f10f5e16a834d091a2c141658abb134e0f5c164843d024a2b2a246cc77254611661648aca8897112c1658aba889709cc30a812527ad0fbe263876d0e660fbc223844b08da4fb2147c4c7051d10f616a8a2887af0f5c181835109be09c44d343d787ae2aa2215c1f30b4510a61a1943e884b070435343ff884e0ffa205c3110c0a4fa489a93a887e32b641388b330bc6118a0bfc1bb02fd0fae0f8928087c32b2c1388b2482f7025456c417982f205ec39843d784e20b5459943858622136c36343738baa21e21b6c12d1f390da60c891290e5e1b042bc431f86521bcc37a831f26490d8e12e912e865712041e6430ba126432c1da8e7885230c0c142c4df06a1083635784830c5a11920aec6af25ad036626d8350804309ac1b4400b850a066c086820d0042002c0ae84d501b2045c35483731a6612dc30e808f0f161dcc89182c917cd03660ae819b01b2002c5d283030d9e1e3437a938717790a160cd92a0841b057425f819b0016083414282c917d90a16047878d22221bd4086800b059233dc64a808b0b4a0a442298a64841b002c06c819b02ba12fc047878d22221bd40868bc3174a4c1c87f860301de0a6c52b81910e8e2b120aec19b01b2002c01c815c8337043406c8021001600e419e86b102d6117425f826b14fe) (q (ReplayFast.packedGroup 6 0xe409180b70a2a06d437a8f4509d62e4a05bc00b099e19a425f803907b614540da83dd09ce1c4437a865f014a02dc7a281ad003e0f848b4847b08fe0df45bd4515897e14542758b8e8a2b4afc45586f281ff00e409183b709da14545d08c3908f603fa28ac00b099e19a41db83db07ba139c388865f014a02dc0d6801f07c245a41be862489db0edc5cd8c3301a603fa275c47b0f0912e6089869a892300e41db89d1059627ba028ca1900a228321ebcb5b00a22d4a1dbc3d7076d0fae14083ea85730c9c15c43b7a5420edc0c0800a84b707bc12d83150b4e0bd438343b789220edc0054491807212441e38007097e0f0425c84eb139613641f68b8e89d7069ca0789c88973273c0d38b98892305ac1e086b109224afc379910d284e19cc98a8a070cba2f1a248c673257e1bcc88686b1078205ac98a8a110cba2f4223cc069025511ae06880a886830d040b8444385be5292214c00d22bd106607b87b6821317c408443638142170c18e836287f70fb45ca43f387da27221f8c4f108510fae129828287bf32742e8934683ef0c940fb417f8a4605fa0e2c4c10389090e193824285e3027417843dd81761c4213fc007162900e613f803886e702641f542d7897e0b5a1b3c4ed08310d2e15381c881ff0c2425c80ff05b10b8e1718eb504023a9a171d0110ebe41b216cc4d909d613da168d3f90f890ae619289bc85671cf429e42758b5e30ba12bd10d0921090e19a8331166d08de96085d10485038e3c5910d27a61e3437a84bf061a110ca53809101c607d68868667066a05e400141b398064d7c5d6402d805a13420cfc58315e5000e9e980031939029e2a482370851002613f8039001213cc00280a681a711d41fd40a788f205c2004c0090015026e1ee8588801311e4279800902e1023e3178246801309fc01c800906721ac4171400983ea026c053800909b212fc0d982f906ce2c1a004c0a7013613640fa8009097e034c15a87cf0ece087c0478c3281a730fc15c83f08013029c04d81f509b209fc01c8339097e098c069800927f244443c582b5283a13da069c335097e319c0cf82b5061e16bc3e280d3055611ec5e3419fa83a0dca0c1c4bd06220d2a053c27f09f600e204dc31303ea11e425f82570306026c4d289a9014e023a04dd4a1097e026c0cf8a1884af11e40fa84bf0306528413a809b134a266c12b89aa81370ad43e78767013509d61688a10833f09d416c830f0b5e034c23a83f2830711e40fa82b309ae060c4d483ed1345060e26b818308f207d40cf80ef04ea4ddc16c42758dea1bf43c687d1043e0ad4505419f8c2e09fc01c8313275a0a6c13a819f01921c420c1d37304fe00e40c18536856711e40fa84bf056628620fac00b08d611e495040b5a21e14f204dc21f011e281a044c1f5016a0f7c04d808889f7030438844f984e61cd4014829689df00a4999435d86520d72275d3e30f1908d611a947688f311e400544d5877a12ee1d290ba891b47440c444598cae0a6a08ac07b0229112e22c844a88f309fc24c803888df035c87b8205813e0812221c30d097e0552207c58d0b26008a18dc31322890bc612e81ef0632363a102c041081d06c63e38e4c807300e40038123001611e41e38007007211ac10281b085a3277c12b8a18836311d40d8831b0f0a503c5064205801611ac0d8808f0f1a1bd488882d105b2503c10242d9941614c44d4426f8cd613b49544205856a268a091c4bf034d00e600383c708f200e413782d904d2081426c8313097e0b4409183fb10061f5c178941c824713dc3c281230f190b660f5800a84df0f1c00384790072081426c800b08d606cc18982d9097e507418681ed066219943a387c50f9a1f3c39887250daa09bc361936102a90b6625f84d909ee1e3437a9111056a15b2102c00b08d6284410289a5062609a417887d71006284c168c6b105a10816189846b14220c4433281ed04a21d1c2d787c50f9a1f3c39286d5040a4ddc0c280ef1f920a5492e89da85171c940df4039851611e4003846f091a0cc401c83c108da13641898711014a0584380870522221f7415a844305b21e4a246c46f097a00e41e0833107c24b94052810b0f12174443084bd09b2532c29383ed179911be1e0803908de0cc426c848d0fba1c14248c161014a1c42246c46b2586506a237c03909ce0f8405285ce87c30cc425f8de886e7136425f84f70f1a1bd4a658bcb0a622b321a5c40102a90a2e23c8007078e0f0401c846b069606c4159878510061f5c88882b506260b6414542b380720acc5068d9501f20fb437b86fd09221dbc3e88447056a32541b789ab0b4a3baa1a5c1b106960c6e3c28a18851711ec4d141b1897a12e4505419b8b5e0c3c1b9410d81420862003c19b000e0f1c4d6810d162611d40d88b17097a0be4a658b1928162c220d8c007078e26b423a819b0d6e2c4425c82f929962c6498a8b08821b001c086819b078e26b41e08b19066a06c458b84bd051611ba0d8c3c7000e26b40cd83c116320cd40868011162218c425c847b12c24b940d88de8851711ec588419b800e0f1c4d6806d1615001e1e38479033611ac18d83e1091a11d423d8b4d08f6066c235800716a611ec0cd831309760a2c59044bb82220c2e1859328891b001c25e84d909ee12342cc878c891b136425e84f70f1a0c4c25d82d984d2) (ReplayFast.packedGroup 6 0x305a176c00718010b8e0038a1685b3001c61642d7800e3102167c00716b10a260038b048443001c60c41cb800e24a20d9c00716fd059e0038b3c8257001c57240d389be129a05dcf5b1ed20e747b140b183de5114897409f800e2ffc04f80b109062fea058c00717fe0a24003811309ba027c23680b117c62ffc28380bb0e021c0c3b686f10da2034c5fa8431098603e4223839f028d034e236845b08622fd205dc5250e460b5a04fc12b013e2fec0588bf501a602ea095c007013e2fec5ff816d022627b205dc00717fe138c04f8bfb02da27b407c8167025648cc05d8cef07b60b3c5f6412b800e027c5ff816d016203e40b389ed09c62fec0958d171a323cac68d82cf17da132c1ed8649096a03a40d6412b800e03e44f68bff09c62fec8fb812b19e233b467780ed059e400c5f640bb8176106a0b3cfb303663d9a04fc0b117c6059c5fa847d013e2fb41b884272121027e003809f17fe059c8b5409f800e2ffc5fa80f901622f8c23e84c302da27b404580d711321bcc37b876f0442132c04f81cb085e4e942238f67076238ea0e5c00717fe13846d681ca84432fd40458bed084e12520b3cbf5000e2ffc27080b117c611f407c921f0442000416c82e319da3d9c74c8f3d05da3d3c0b381fd272643d4202840915b6081421985bb0a6e38ec2bb84d485db001c5ff80f901622f8c23e84e10442000416c82e31ece037406a8e3b077a29b47b7826104ce447c1bb8dd3283e1e22171d1750096146216cc0d724b6011c20392850cbe154c8ed8f6f1ece0ef471d416785c6086456d40b1800e2ffc0b38481016205b44f682d905da04449438bac85db001c5ff816702da27b41858c03099612041bb42d9800e2ffc0b384810162132c0b689ed02160c2c0e5c377180502c6003816717fe12040b689ed0396525c90286870216187431a8c0327a6482c26f83350e0a02c43ee80d10f5e1a520e5c00702ce2ffc24d84ab2496125c9b380a507be300a0b3c00717fe121c0038bff05122fd40038bff17f6059c0e58496859f03e426184730862137417b41cb800e2fec239811317fe132c2828bed1f7e03e4261847309ba056409687ed1afa46bc30e8f6719de18ac0e582cf02a906ce91991f682cf001c60182d913da0bb43ee8bff09c60cd46ac87010dea4b042e885d5166a0304936841f17da12cc2638e01036653240b38ada85db1c1429242d9800e05b45ff42d785da300a110c00717fe132c3d4836f17da0e5c1c1925b223e4e4c02082d715b602547678e2b077a088216bc21904ce29b215ac54f0dd50a260b689ec84af0e0c92d80411c510886848925b1d8d087e26686b50a11070e336866f004506d626f84a0834f16542c784870d5e1b7c24d817d067a12dc3a88571095a06d40e181a714a5070e343858f02fa0cf41908595059229a40e18d58836b163c357817d067a0d2424387510b2a264c0da898683871c0437a81c314da4e2454541c38e021bd41648d8914cd06e61648a56836b16543388571095a0b240d3ca5714b2297c1c9913527150146266805083070b7474d41398aaa076c2cb4123800e2b2c3108afc8213001c57e8aa926862c1207fc0a11ba503ee04581c281eb1c5c4cd40e389825312069cbe308e22fd2036c4e30969014635a81b8802316bc2d68aea801716bc2d68ad2801307bc18c84230aca0852003c009002205ac00384d700a20c441ff80110016034ca5785d106ba2dba003c01102d6034c028800700220edc5bb806d173606bc07d406d876e503c5ca4051802205ac02880110016034c0368b7507de0d72036c011068e002a028c0110016034c1db83471741004606980ff09ae038c00883f3139d0046071806d01ea002c00380c100a2004207ac0d3000e002c1b18999061a272c367878d0dea4e1c4e440e381fe01b400380e327ee135c1f68311097e034c00382210306100407a80f119ee07d43e282b5156d038e09c84bf01fe0be426b800b01a6001c1108b9906c62ae4071821f171d03fe06983b713a213641fd80d3076e03fc23d8b9481ff0edc069800700162e841b18abf061a12fc16c80f9172901b606980ff09ae048c03689c305ae04241ae412381a603fc26b800b000e01b44e189cf06520d8c1ae89990ba2030412a8789068611d44e5406d897e002c069800700da0be427d8b7081ff0edc5bb806d13a1034e07f812301a604e600584fb000d034e95f8475284e0c2425f83b709e6034c16584010f3205ac5034123824603fc005800709f65072091c0070246002c267866909e60d02091c339062e098ca10410f8142169a07fc00b000e12fc95f86f50f1a13dc27d800b076e1264a5040b787b6499a028c5e10f1100e614481c8800f0f1c1db80b70072001c4df84d7257e1bd43c6821f136d00e602880b7007212fc07f84eb139103fe95f869d0de5014605b8039076e274402880b7076e283400584cf0cd20f6c05b8039076e274433992bf0922284c37a83dd09ce197c3c687110022043c1fe863113f604a495940b781fe02dc00384bf061219cc95f80f70dea0b6423d81b5169903fe05b8007076e0f5c05b83b7000e002c0f58aad060e12fc07b945b05b102de01c80b701fe12f417c8515036a1bd49bb85d50f0a04e499440ff816e00e400584d907da12f40d38331076e13b45ca92bf04ae1bca05bc0ff097e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c65f3861113ce2dbc3c38bf08127138c241821e80c718dc21e816d04ce018c0788093293a1c0437a81cd0efe4a4c1e141cda5260f22078c4cd25261ad4078843e81270b2c949898280c718dc126825d04ce036c21e816d00c60c0c0e68093069e1cfc37a938b1515024e26482cb045e291c0499310839b0c9430b41b5890618b40e640f189c2120c284409381de0c648cb86a50c06123a031c637087a05b4133825d04d209340fc8063012628dc07889e511f61ad404f805b0d5e2fba02dc5d525864ca47c7805b0fad03c61928303069e1cfc37a938b13fa0c94181834f0e7e1bd49c5873d0fa64b0c3578c22812710f4031816d04ba09340da820b0d5e0e34181828f069e024c39e873f0dea4e2c3bf80f1136e07d45a9420b836a10f4031816d04ba09a44d8820b166e090c01786b5013d00be26f8667005d082e21e86af00c506d621e80630a0e082c107863702da037406d826704d2093414882cd013e1abc4c381b514dd0b3615692690f520fe40a181451c6a38e41fa8e2685231ad4192822f0d5e264c1488a9880c7082c1078637087a05b4133825d04d20934031832b091618944c08a3d059a08ba312c32506064e5c192834f0e7e444438f8a8a8917182c5418c4d26210cae21e816d041609a410780630c6e0374133825d013e29944c38a33062218c453785710f521894195848301c2122c11a8a628c1f18ec1d18e7e80a7014c74e860e8c77081c25d83b9074239ca25dc3bd077612ea31bc43d0b7303548c3443d8b720354134843d02e116e6133825d04d20084126844107c20d741a08325099216b42dc4441896a12cc29385ad0881081e1039395077e0ea4858460f874a10b2160c7ed058114d630786370a6a33aa318c4df0d8d189631882c9130e299c5348625013d18c652c8a5f14b62614312c2cd0a1d1866116811113fd06e60dc8a648c2f0c9c4c04615864e4c42308cb2f0662279a307c6370c1e0ec41cc8e728c1f39ac1d290868bcf03bc3de41658cd605949c2812e8abb020c3bc43eb87d60ff4129858689a312d4129858088d316bc3de4415892a0b2c1fe43eb84a2095418542e184a20f7a047c16d029200041f58167011e04ac0b584a705c20b242aa42e18e6e0b2c0d9408f85c20fac0b384150aaa11a416581b3011e0c82234c02105ee0884194824a882b05ac20a43eb82d600841f58555082b0b2425343eb85ee0fac17084c9064a0f64a62873f082a04aa1f5c1b302d60dae16584a685c305ac2534125a7261a42017c5ad005d048e1ef8a2b2526286a084c571064e04241648ac91ab21c0437a8d95158d04260559293005a2c1c18181091556094c57f8571159a0c8c0b694151351042623480aa805b00b4055929315fe0c0c084816d13510426055929309b60d44555935f159a049451540ab80421012016c0ab02460c1417084db06a200b44cb897f04e63614123810b0c3a0dac4d1402d860a0ca40168109069d00b6139873d005a1cfa170c9a510d6137c1f58aa7024a289a091c55d02460b244cd81098226527499487010bd6534a055c0ab0211048e264832928e24b24352873f024618842d68539158904260b6844e81570b84084816d017a13dc26d80ab07bd0426345816d02110b8618283290fae1f7c26886d705c20f641a7824d0c1e05b405e8d370bcd183e0b685868c1b0cd4a64436b89b60dac92345f584c617d2304c339062609cc24682968c0b0f7c2d885af06821a7c1ae45f584d60f82048c74719e61ef43e2809101e207d228fc51f27810d662659270836306c40a281431c6109d60398c9f074a0ec4847419f833e16c413a429586b226842d78a0280530bcc0148294821f008408782f90b4a132400287cb098d179e3f583de8bbf099c050836883ef1cf439381f68bbb157c16484b28acb08d40f383208a5b0ff4227c2c9080d05e618c82fb089e159404e85ba82c316b43de402f86220e4c3de8cf30f8a00bc886817902be14b40b045d98bea1d142f885f921dd170e17c839309a917062d683168b770b7c9b245b98d4a0d72287c4dd0226143a003c007256d0a1600382848043001c010417b800e05ea19dc007067516d60038a0e8347001c0d145b3800e36922d4c0072469168e00393348b33001c9c74593800e481a2c7c00722a1163600388e28b13001c4364587800e2aa22c1c007137516060038b56885b001c2164579800e30aa2b6c007164915ae0038b648abf001c5e04555800e2eda2a8c007175514fe0038bd48a6f001c5eb4533800e302a295c007141114a60038bc88a4f001c5f94523800e2d3a28ac007186913ee0038c3689ef001c57e44f3800e3042276c007184913ae0038bf889cf001c61d44d9800e30f226bc00713ed13560038a00899f001c4ee44c7800e273225fc00713d512f60038908896b001c5ff44b3800e2faa253c00717c1128600388c2892b001c55d4491800e2e2223fc007172111ee0038b9688eb001c5b94471800e2e7220dc007173d101e0038aca880b001c5814401800e269a1ffc00715dd0ff60038ad887f7001c57b43f3800e20fa1f7c007151d0fb60038a4c87c3001c51d43df800e28a21ebc00713210f1e0038a5c876f001c535435d800e2a521a3c007152d0d0e0038a888683001c5404321800e29da18bc007168d0c2e0038b3285f3001c50a42f7800e) (ReplayFast.packedGroup 6 0x8ea0d0c021008a0d740b582f9259a18bc16b4195808a0ce4131831503de1ffc89b80cf0afa169c384825b0dd5032683885e920e5013e2668020808b098c02280e502d605bc01080c9098e013c7f28494809f11c402781952012106a064c16f004205ac13180451fca03220cac2d11929032612f835d27d61bcc37e87d10e8e10049fc81dd0511011602280e502de068a046c40126520a22027c5af08e10116131808d009e0d6c022406d89960f6c036404f867e410a022c16f004202340728045001e0324027817b032a06dc0d74195867e098c046822282f30d740ca83de811b08f472a404f84c6011400781ad011a032419f853b009e098c69b816f004203941ae83df0f3a0fb2027c045001e06b4064816f004205ac2e8826301ca034411f82bf021606840ef804f082204141bf81a50c3618143dd8178809f077c2d291f5009e179c1ae41a1834236c40f391390821032619f826303de07ec041853b225e085438488070465011613180e5008a0bbc13c801f0192022469b81b501061d6a0dac16f004205ec0d7c1b5004206ba0dac405284e0fea0d7c35d032b1ae41a0417b88e2125435c8490808b098c022816f004205ac2e8833f01ca0aec15e81b7047a042c8f882fb0cd605e41ca860301ee06520bcc4c72652106a072c005062605bc01081af01de0394449824702f208f40bd8603032905e60728893037a05ac0d78365105e098c1398313067e079416186070092023430440e582de00841318c9b02d6001407282b702f2101420082b10d620a220bdc1b7037a09cc14b8c9909f103960d7816f02d6098c64d827306260cfc9b680e5036a18d43238dbf1d260a5c12085a10c9e1934059856102f506d6131827302d606bc93e863523ed06be1898263193609cc31c831304e60a647e48263067e224c0de851109190656063835c82f70f442b2417982f209cc41783130c7203bc2344179905e05bc010816b05f205e435882d682f3187419a8da10fba18d43828d5909cd05969f48514825f1c740a1813d1e45021e1c09393010d048613a8c9f1cda0e6473a411b823604f40a28e4082373e0c09d8e5681f705b400440d988ea0b1c2a840bf86d606ca05ec0f908fd02b61658470814f0b2c164856a813316bc1548678806716f416d4009801205ac053803303ee0ff2004c0a709920264192816b001200cc1f5917d298a1cfc37a938b07f5026605380090066161c3a387cf0daa4e2c291403380661154053816b0012046c25984750b5a206a019c16b0042115422084550012029c01980a70012115407d83250132029c264806322fa1a9439f85a50dea0844a3e808b017e060c05640998132115400480a702d602f418280fb00660c9411782d901b213b207dc2530067170401940bd861612cc176838509d502660538099001202f4053800908aa026408d80fb0f4a018c0b585a305264c2a07dc099069219ac22a80630012029c07d811b042204bc0f88120823700cc2d681b481f7026400480a7017b1694019409988aa0024053816b004212cc2d680bd013203ec1f886eb0aae1ef407780f702ca11d207dc0630aa203ec104811b22520eda08dc2c708e903ee3d28063076e03ec12281e081f7018c1db80210e521baa04cc0bd02d6018c0048099013a084c0e987a501f609140f083b681f7084c22a802102d6018c15a80d703c60eda05ec16b017a029c22a80fa817b029c0b58455096616b43de80f708ea114c1db403389920c1433c87bd00661f4407786d707b20b242b6883907c100ce26483050cf21ef43e880f70dae0f6413f40098012029c0b58033093202f4165811b08fe35e41a2806303de19ec038837302920bc418c817909de007a08dc0f90f7a16b40c785dc80670024105816b02f6113c14481af005a1052004c16b0236154410583fd00660d1403181ef0cf615fc0538d7906e6176c9df8071058e11d40ca800901f703ec259411b82d6082c1fe834500c607bc33d80a7017a06bc0de84eb1af2046c1578083084611d42c285268417029c2d7817b041613243de94c5065203e427d420b814e05ac0fbc7470f9e1b546ca852682f7029c0b5817a836b0b2c248417b8042468c0c0921b0b5206d4259817b19e506d62ee82d50a59029e0b58021096a029c10580bd036a324480481f725b106d610580bd02d6008425a81b504aa10141ae829f03e906d60b58021096a0c0c16b83290369082e0b58021096a0c0c2c0832509a206d60da834e83ef0adc0fac2c90a7d029e0b58021096a029c29f832300c61014180824d069e05ac01081b50969029e01081f505ae13c40318405050a05ac25a83f10ba2152405381ab0b0207b40fb824e83eb00840b584b50652018c2028301049a07d41308581041614fc1438e16841700840fa82610b020a140b584b500c6101418084af01b2139a0fac02106b906d639f86f527161452031c06304d2099c0da8a66839b0c44318802e836b018c13481cd013e0c4431b843d02da365437e87d103ea09a412e826701aa10f40b6863700c6073404f83111b2a1bf43e8820b041e1bcc3e992c314d206d4537420fa29e2cb2105cd950dfa1f44379910d062207d428787232312090c2b88b1a83eb453c4f241cd80c618dc21e816d04ce09741349293012603c40e693e90de6443451989870e4629a20e6d2931485)) (q (ReplayFast.packedGroup 6 0x11400089e3094e01545f284e50e4604d459540138002011400984a680ab0004022805503c20cbc0418bdf0c42023c4f1862b17b9020e0008045094e020c0b689e2810701140008bdd09be01540f080830a262f8a041c0450002024c2534055808a000404789e3094e01545f186b525261a34379910d27a6042c2928bdf0c6a120c2324055811e011400089e3066a129c0e6808517b501160b78055011e135c02281e100420bdc358822109be144c2994055811e135c02281e1065a044401082f70396015411081af09be059c2fa8613067211740d94055811e135c02281e1065a008417b833d049213cc2878532808b008417b84c9011e135c0e5804502ce0cc40d7822100aa401c27994c91ab21d540d940558396023c26b802105ee01140b381af0d620882013c2c30949000602a802700010156000808f015e02fc02a871f0d7216b43e8808919e61ef436b8063011603bc1ec811f146a1a5c5864055817e132402a8001011e02bc0418b390c16246c4f8825322fa531435291970506042439f85a50c06137403193e10856301489e8b7902fe06740c58198817f02bc59f8253011e0ae4181834f0e7e1bd405f4055860601541928253069e1cfc37a80830a7202fe9c38c0c80ab000404780af010626cc59f8109023e2c342ef8a348003023c057800101062d041c6825300aa306c8be822f0e7e14e46044055810600040498054804f009c04140af815e065c04140af800202bc19380bf04aa4ecc39f86f50a62303a057c001015e08e404140af817e0f2c09389f905aa02bc4f841278106092c19181a103c102fe00080bf15d200042eb8063023a066205fc08306ae02fa08fc083058a055205fc0bf24362b9a05fc0bf243602260418109133d0006041808f023e0224000810904122b9a000c199000203040c740018606022426f835100020ca40418b39005e082459f40898002023c1948083011226cc129820903c5022608f808f133e00044f88083011208244fc408983de018c04785ad19e62624045875306d219fa000c11f011e020c26583db0002267c03180ff03d602844fc85390e7e0f644d9846f18d100061ed808309c6132c08f830300020ca426f8543010a0d4439e834f049a04ac06080891bca1744994810b024e0f7432f81ad003e0814634412b967e07ac550412782562884571940d024d04ae1b1818f1826049e9af81e0823f0ca4a63873f0dea1cf4181808f0106047c2a1938713e5047e16a83290496020c1048c06817f05b4041c0bf0442008417b8199011e135c193808309e6356488683210e7a025c10540838a66066405f82210eea023c26b832700420bdc00084c1059606cc4ac8549023e049c2bf94c50256018c0ca808305ea49ca05fc08f017d082e1ec8166817f008417b830509ae0b240f084df069a02fc139832126560d440b3401382da004c0b78bdc8027130c009820b02de278c595893501262f7a105d2930415004e9498013041705bc5b54013a7d21bcc886816f13c6298c1ab8be50a4a4f4c99d8bdf0216004c0f04209869a0b2c9498b7b16d60ca4949830327160b2437a81e10e7e1fa41a78ab304a6014458685e1148a2acca1a8b0c80ab3054110820918364a4c5c18c0f08e61124301805505962f92104c221041205bc5f24209982a082c5748063041227eca4e82cb0e021fac5c1420b844216bc64a87c5221a527411c420982da0882103c49b094507ee949810483cb06e41e181e503f6261408b898e83f7044c0888a5a83cb32bc79440bb83ca02ea0fbca51059629ba0f8c3b705960fb205ec0f7017907960f28f6507323d720f2c3a3075e3d620f1c9f9045e27c2013c1970ae207840139293058e2daa0ccc2c903c1065e16481558ae20782084c327060a0554084834e82ab0a0439f86f5222233dc38f8c950116143456f4109850228841298aa1049a05543eb82c903c2042411b874b15d1055614084c9060a1bd488893e102aa33dc38f8c95201a2acc077808b15be1694301829b032e066417e41dd8fd60bfa084c109034306844cf81dd0e7e0f644d984b113110776888871f0a7227c20d0c74722321fa42b889fa82130c9c12582cb02121c04a4e8ae316fa0d8453a4109864e0b2c125810915c606845be410989920c1437a8155026e03bc8888c95064e0b2c125949d221a1cf41a7824d0bd64ca408487eb03ba2912084cae902122aca0eec6f50ce220e40ee41e183c62e8c0f28bb903e227540f08bb513ea5274165827b0e022d7c5618a5500c6064489e41e183c62e8c0f889d5064e07945dc8555090607845dd837702ba132c58e8bb104a608ba0f8c16d0aa907962aa81e317464a4c1658b5e83c705bc2aa41e193aa0b2c5af8a5509be15549498bb9060a0ca45d984c1298a0d445618b1d063206449c6861f04b1077610b93771701074e2e08580837b0c4c7e441b58d6211720d7c4c90336016a0d2c305061e0ff20d0c0630fd50656031808306d105ae103863b0976183c73840e58c3208b45df407382de0116072816b00e60f5c0d080450c3a18bc31a819508f64e8c20d4195868e0fbc264860c80e705ac0d0802101ca06dc0ca8073098e1e742004073812e06dc19c82630342011407292cd083603dc9f586f30dee18a431986350d8a443437884d904423dd40898477014a051c1208073282e) (q (ReplayFast.packedGroup 6 0x29e05380d884271384886862719390846088815882d3294c1638a4282773ae4764820f1d8d033626391890ad502a690f91fd0852077a02fc44914cd017602f8e5300ba05147ee405f80be01747ee813d02863dec0b48f3480bf3f5c06681c90152034406b8ee91d3e0fd47ec805f04420842066c44d08d502a602e8fdd1fb2078c0e4405d9fb201747eb81c9044a015409d80a9044a3f7c10987a1229234fc0668e9e84270894a6e8fde827701741128055089a3f5c0e48fdf02763ba402f8f8924bd04ee113844d044a3f7c2b380cd1d3e34fc3a491bf0425017611382251fbe0f14729813b027e3dec79a804b0456121402e422b8392037c2f984891fc1089e1128fdf039207947ec42218ed20882112c6591fcd07d60b7800283df07bc0fa822b044a3e4a0facedf044e3b920f7cf8b1f3208c4770401784e60c6403182f503de0bc4778833f002e08520eece7907ee38b20dfc07b190e01420acc1f50a5608bc01f8a0b0a5605644d181bf141a15c44ec83230495056601f8a0b00c60564506921b03ba26da117c16f13cd07d6295816f03ea279a0dfc159007e07d20acca0b09920ca4a6289a3037e26dc0f78159049a263411789fd096216b44ec8cf3058a022c1b489c8845f028489481f5859627220acc305065214ac0ac834e837f0ca4295825307b2056611787ad13f903ce39e93ae81c742cc0d990948007002463b8002800f0c9c352400380c6000c1fe826b07bd000e001802100120a1400380e30af20be404f826304d617d40df8239048d038e0318003004216a411a84c1061e08f2003c0f3000e038c07d84be81c7001c00482c9099d001e0318235000603cc124800702b200840fa833101c5056601085a9013e12cc260830f047e19e2003c24902b203cc11a8021049e09842c0830b000e038a127c0f30b450926079806301560ff4193800307fe093411742478e421c943e987cd25861e0c16b423f85161f32079c06304d60f7c2fa823500c60084001826b0b520d74260830f0cf21f3439281bf0681000e00180f30042027c0318405046a4e2c37a835d0e7e0984127858081e7018c0108003080a08d42fa8009098603e417c94950de644343e987232586139c0ae82d6800708d40318009000608fc0794245a42a0a6a11fc5af08020cc42c4850f035e13dc0ae8288847b08f433c40f3862208d426086790f9e1b54079423d8f9e1b549c340fd87ae4b0c1a340f3a70e08d2001c009046a1304031824d0bea000c2c18009080216bc25f86a50b26468c2d94003862208d4126800309ea4eba001c23500c617d41fe87470f8a44342d787bd19e603cc07e830b097a060400182ec846b0084031834304d6002411a852684770024010851507f614ac27d84c9033508e635882ea846f31142c4828900b6100211ac51507f60a0429542338fa61c9ca268730845b47b41bb422382ba13da03ac39700e908861cb842c842f0e5c1c84213872e4702108c397071d00061da8000841f0ecc000420d87620002105c3af000108261dd8000840f11dc0004205875600020fdc3a9000107ae1d3800083d30e9400041e5874600020f1c3a1000107861cf800083970e7400041b3873600020d8c399000106861c5800083330efc0004197877a00020cac3b90001014e1d280528327018c2ae4125a4b60492086c063021905fe297817e80530b94014418f809e524a098c2510261062e0e1845683130b2c1648a4082fb0eb4000415d82ba18b424186af040e48120b5c2cb098d059e165827e82bb0f04070415588fa000208fce5522fe0aec16f8760817f1ac405f40c98996104a05dc5d90e8a03243a285ed0be641d2040c143028a48fc71c407b826a06c200ac07b00ee007a007c00f002a020204ec757028a51a2043c11f028a5192028c23507aa000201ac02100c602ec01a819300f601442c581e8806b02740f58021009e0c7401a80870d6a0d4a04ec02109c6437432b821e807f4a4c010403580aa0c7405d815503d6018c010809d02da0034271816f007e00f402087ab042a16ec17490dd0126087c32587ed006a0afc0f24155813a018c178912f03de4fec6344109884e000205dc02109c6087c01084870042138c027831d0176049c28486570d0902ee01084e3043e0084283800103d6042494981050176061c2138918829327bc5fe8b7717de090c3c341218242000209ac137027a04ec71d412b83f60082094c5770839049e35a8020821307ac08485bf0711047e73b813d1c95042618e802103d648f415640e9895610d4321801e81c300240b840bf83460cf422e40af9936068a047c0f701f22ada044c44501123a8c0ff8ec2811307f41008ffa8107062414d406f87a605ac0004055879e14d4000404586e20002009c4df0baa4b0c20682510fb61cac169400180020114253805517ca020c5ef87c305ba0b9c0ae8b2b0d5e25dc2b880e10c5a120c5ee801317c60c449c386fd0fa23784106837717b61b64037840b04e24ea40948b6b15a2180c13e86cd0539020e000804500aa2f94041801317c60e4c35c87c515a2023c886921b13c61c8c5954083808a00045ed8001008a129c265844d00262f8c264831100aa2f94272866b17ba03e423993870de61bdc886876f010607140a4834916d609bc28b86af243a05f41bb87130872156c074879e8107) (ReplayFast.packedGroup 6 0x185407c8af480974e1c02586f5152215c439f94711525004601c8063000e07d456b8bf10a621bcc886812513d200445fe933b1752014c1308a6880a7093459881ed0baa19d2008c0110006121c01c800703ea04944f48571175204b408882c716e200fc53485b902060522008c0390022001c0fa806315ae2fc429886fd0fa200e4031800703ea2b5c00187470c7e027a025c2c914b50046001801109ca1abc2b88d63000e00e403182c914b62b245df826104e22c8a008c1250072001c031800300222bd40ac863f050230c2008c007024a00e428e824d00170c0c9cb40078096000c00584ab01ba001c27084610c9a01ba005c00301aa4752003c04b000613846b1805f096e133406e812503ea018c12685cb000e027c02a8303052a4ebc39f86f52716055c57c80951841001e03185cb01ba04940fa824d0016001c00880530529004606e8054800f0494031824d02b20044003405f8096142c001400b8b96002c02ace8b028a43a2029c0f90c29014671e81e51c6d012e24180028073030c06e800300a2121c0318039007e012c2e580f502261134092805f025a1fb48d7838300aa194432b845903763bca028c0dd0136000c029804b028e00e401f80f5089a049403180bd007e172c089844d00a20514727409b8006014c01c803f0096051c07a8113089a049404d80518fda014432a806e8187012c0a38039007e03d42268063017b02f40cf949d005a443439e87e88137018c2e58fb301863ef2029c03901ea044c0a3804b040e018c01f85cb00a6026c061c19f0bd24ca204dc0f31d01014e03185cb1cee433409f819880a3121c1e6404b800600e40a3803f01ea044c092806301aa037406d804b00a2374c8fa8de480a3121c208914d00a216ac04d404b87ce11348b5921f00961fb48d782448097081c90f80c323fa012c06284591f5a393477181a100a5030e01f81c51f66030c7dc41c5807e07147dd80c31f8107160cb8e4d018639420a3c039007e018c0018227089a04940018571025a1abc07a811300c600e401f85cb028e02f47e2405f81ba393c7db805f032e07a488f8fae828f018c01c803f0b96113409280030ae204b407a8113038a037472781451f7a121c0a341c5a93a1c0437a938b059200445e54149817a051ea33805f9f4a03747db820d1c9d00e601c805f0006018c2dc85ca80bf000c06d8dd300be093407a800300c607d401c81d901e2044c2268125017a051c2b8812d020a1064797414784863564a69870081e707a485e40f1a93a0c14079405f84c2000c03181f501ea00e40ec805f03ea106408984dd0006493c9bb8335065a1bdc119876f038a2fdc2b88ba680bf527438082cb0dea365452440398292080c22680030d6a03d40fa841903ba11b4243803904c203c4218811309ba149438087030eda1bc4368814708b607842618446807311b40fa8003099a018c7508a67086207d420c811309ba149438186f10da2051c22d81e9148600e402f41dd8c7e000a078c12503ea0774078414981ea13742268203046604940fa823903ee09840ee814884730b1c0fa80030ae205a45d38261098624d458d423383ea018c0018ab116ee0c342b88b5d16de1d748d4420381ea0934a4e830301e5076604f949d221a0b24165873d16ce2af42b887e9174103d60928203007e08e411982c9024a018c07a8261047d03d60318125000609340ec86f50e7e03d20ecc12503b103d607a89a913be1fa42b88a1881eb51c43de80f50ae2528a11fc99308d225fa11cc1f5024a018c4ce803f013e16bc3de8125046703e40ac4203824a07d40018159040608e44e1823313de15c416389d2846707d409289c302b20b1c4e984db00c6267418680030d6a11cc35084490de6180c86382dd130e199c09281f500c62674126826113620ccc0f685d5046508e6092815900c6000c9c582c90dea1cfc165899913821fa42b889d084070494031820327161bf43e882cb139e1d1c4cc4203824a07d4031899d13861ecc04f41dd8b72000a0ecd38b02b1075618193ae81e744340794199824a018c12680bd052a0c0c193834f0e7a1cfc88686f52882057a092c16d000502f60fa80630016027a047c187017a041488f939324b608e40ea8199024a076404785b10a0e43320ecc0bd032e141c0ee41d5847200dc92d9393223e061c05e81d90406065428381d4840700dc9c983810ac2072473d82570406023c092c063024908e60c380370472042411ece7d040a42e211cd11f030e042486c41dd9d9e438c1fb90ca83b3077474241d59cee188c7404199828200040cc82091eb6447c7b4403187ea15340fe8030837709cc0ec81d5291e0aea0ceceff1dfa05f4780418380e6038204cc251013105fe0048021046a05fc066815901f2031c3de86030b4a16bc20086ff07ad05fe088817f01f214a20bfc1110012008411a85b5019a1ef42d78407000616942d6855f0142060c08680c70c06163418c8ef1033a086c2b681f3035e14dc274817f0376109211ac2f9022214fa118c5cd06d108be002800900420be429f85810222124c34d82d684574ccc3e040cd804208ac11784710ad636543798009221a131c066933b08f6057419d422f804208aca1382c70a7d08ae29482c708fd089e26580db01aa374c6b5845f0b8d08962718dd3019e173a06cc2dd24ed)))) (q (q (ReplayFast.packedGroup 6 0x19402e801d00c203443ff831500ca035c016800300ce086410a82e906be1ac4329877d00d20f840bf81ee80cf007403080d10ffe0194001802d0172019c174845d0d62063c0c5406780c2007406887ff062a035c001821b015e0d7c19e8066815f007403080d700060c5410d80d10ffe1ac4033c77d0839019603080d7003a000c07083151dee0cdc3268e5522fe02e410a405d8b4600b6004802d003a124c0b8402d80c2076c2c8801d000600b4070831501ae05b40c5836901b100b600480b302e2000c18a82a0803b000c00e802d015e0382016c0e1003a018402e8591082e000c068802d0c02000c0d180650c0645ca032c0030316068c06380ef02650076326805d0b1601842c8801d1caa038419b82bb027e09e4011801501a2035c1f2401d80c2196432684170ca601a403380f5001200840bf810d003a0be40328400803b05fc03086590c9a105c329806900ce008408780ab02d609542c7801d05ad043e03084170c9a1964329806900ce03d40bf810d00ca043c3de80ef01ee0a6c24a410f80c2105c32686590ca601a4033817f001217ac04686b102e104360a78f7881eb002401084cf0a7e101c0ab82810aa205fc358801d0a6d019e001802100ce14fc20385af0bce04ba034c00900d2456c14d80cc80bb038403080090042017417080f50cb21ac4086835d07be0f5c1f08347062213240ff816910f10436030841719f60b8403084170012000c010810d0a9e44e42e3859d258e07240b58583059e17c4422410d804240441ae81430f7903d620b802101ea07242fb85f1204244e481140f580420d741ef806583fa07fc679405d81c2000c010805d0a9e172c28f91390b8e0f9c2cb859d258e0434815907f20d241742b7806501e9043601086b10207063c1ae405d80c2105c086805c81fb498414d873b18e101760308417000601740708009004241ec81386530c9a1ac483b816306ba0f7c1eb83470a9617f42b982a50622132443c819b0ba605da024c009025a000c024809d8cb20272058cfc51c9e19640a28fbc80c303840048003004203f4030807302fe02c408182d702ba1ac4096845d033e0d72081c0fd00c201cc0bf80b10012000ca02853702e61964329835b058e106c00282890b5e1ef407784a9053201ec3bd8240816300240018021003a040c2008315226e1ffc08780cf0161040e004802105f2000c2d7811119e50076001801d2651018600181471e7e068432682bf021606240af889303a6395407e82bb06b6196407b87bd0b4a040c08f806082070bcc001819904da010c081419980060bcc0cc80430389074e00484c708361a6c13f41c581ee07143de85f71c710626004802103120be20e2c0f70f7a17dc0a28f66833305ac0cc81bb8a46509c13f41a1800602ba0a3c0fd0012000c0a3815d0d6204b422e819f07da0b1c1e3419f8d62000c24981030895051e004818b028e067a0afc00303be063a0a3c18b01b2062c8c1818e823300242cc815f02b64f4c26980a50b9e0b6206cc00902fe036408c84df0d36051c13f418f80120f5c1f9818f07c105ce001817281fb002417382dd06720cf419b8355031603f40cfc1990b060b3c2b685870df64cea0ccc009000608dc0c2817503be0f5c0c7c1af068d062e004802105f208d40c4c2d70d36160207ec0fd07c215b48c182c704fd03f600481a31b32460c3eb80fc82e70d7c18981a282db1ffc067825882d7008405582510b0105a6001801c821b00841ae85ad0b5e0d0408683de82af101c128856c829300840e941478c2617ec198856c827f18a4a1b4125801205aa062c021018a13aa080cd110b4a036a024c009000616d41b640438e76040402480430b75046620d82c70a6d040e0ef81e700924b2a07ac221042d02162938085019e461a042c52702da056409f8bf101ea2fdc0428bf5024a040a07ac52702da056409f8bf10226000c26592af0b4a00946b5916b01ea05cc1378de1174e04b4217846d238604647dc8e51092e07a209fc0030a4e132c95785a5004a0f6c09f83e308660d9a09fc52702da05645fb808501262fd2092c6b50a4d040e2938de107b600d456a84cd02062cbc29287010dea121c01f8b6f0006089418380f708de0544088c08b18d1040e293848309722fc207ac6af0a4d03ce218847309f9007e0a5801e81c708240f1817d1cc900ce019818e81bb0cd40e640b5864e02d40af40db84ca08c2059c1f30166395206cc4cf058e131a06ac0d502fa083c83040d5a0960654827402f866a00ba062c52708ea161425a40c3a636062a056c0ad096902f619a850e81374004a554095831205a203acc551445018e03180e302fa078c8444063a19a427c0d890bc80bf00ac03a405580aa017c86081b121a9017e10581cb21650156853908903ca425201cc4870cc500b606c9144802300448488e6703f6420a008c0110002078485740119cde06cc73b400b93d204445d44007805a2c02001c00700720044181800b0006014e1658b8e8097150c6194003800e00e40318003270e1bd416582c90e7e2ae45b187e90ae22e6a005c007007204940058261131e0044193800b04c2018c1818039000e000c1268053007e012c618400b8022049400380390a36018c01f800b134a092c508400b807e004409280070072146c031824d00a6002c61840538496) (ReplayFast.packedGroup 6 0x429410590d2821701144eb41099f5206c47dc41018212061a004c0090a9e015487e85c9006a171207ec0d70276432c82f8f1318ba40ea004c013016e198400440b7816e03f207fc10101fd041e06880ae81c703ec16040118022038c00881071cd206c47384107802207a41069084820717e42fb90e2816f02dc0ca8106816f02dc0f1817d210d02de0859092803f0234081801f016d042e0d990b0820f03f40f5820f2105040e024814d225903863e992c10ba20382080c10103c605f48244101a0aa06cc82540d581aa41aa07fd05720be06c482640fd81fa424484281e5213903f607e90af0396432a07ec1b1041642ea07bc1c903623fda002c3590009012e0258004807300e400240f58c7e0012078c22d0009038610980048193032400240dba18e001206cd239000901b603680048127024c00240cd901a0012065c0ff0009031e0d38004818b087c00240bf8e72001205dc4ad000902e628c800481670ddc00240b1843a0012057d187000902b62b8800481571b7c00240a78a86001204ec7510009026e6f280048133358c00240979ba60012048d1ed00090236270800480f7120c002407789020012039c4e3000901c6243800480d3139400240678d560012032c6af00090186284800480bb1414002405b8a06001202ac501000901262658004808713fc002402d9d1a17c473e4021800a0f6c1ba401d82de001200ad359028a477a009c507000900368b5800480130014283806e800b0024070800500c100260028021001206ec2c040098026002401082f9001a0b5c96187d70dea00140b284708027004c00280090091004e0068005002607e400a800d27d6509c37987d3258613ea00ac4a100b6106a006c015002600340658005004202b200ac013001a032c0028009002a049425f4015802a0b2c009800d0196057400280c4802b0574009800d0196001423a847b01e2094c0f8809702cd00360098003001a0c54a1c400d814e00160708015000a004c0068003003a326c1398337203224ac32786471e364d2c037401d805a00140c5801d0086001400480210e021c1488887dd0726170c18b92c305b1007601680050316004c0bf801d01b6063a00ec043000a00240a485ad0232135200ac02d000a042c00a818f0311005600e8013063200340c8837926660052016c0030059010e00e800500260c6400680030142010c894819105d203841bc835f002a1cbc99985df0c8e20bca1c818a8087038400280030042040c016c33d036900761b98012800b004c00280e080270034001801d0b4a00842d480bb0ba2004c0c18181001205fc04685af00b9007600e8055005a004c060800301be0024010818302e20ce40b9854106b6171c9e593c91ad6127c07e80cc805b010c00984630ba2035c016405580aa0072030c073019901560098043001a000c05d85d1005a030406b87d5255d00b60048003004231a4045817119e601cc17c8235005900760218013001a002400180210b96007403980bb0ba205fc02a8c69011633cc02e40558086004c00e802100c2172c18980d7086e05e40068003022a01fc03b845101360152030c00d000600842e580bb0ba2010c009801d00e60024010817b02fe03dc3de805d85f200b699482d6803b00842e5802d001a0024001809f097e12cc35e82ed034a131483d801d21e5010e009800d000600842f181810b9602ea009c0e10086002401080130b0616042d7805d059e0c3c2d7809080bb00842c08003067a1ac422e881b04fd004e00180bf00860c34004802100260be417185af0992311404c87bd030a133c07780f7037a131a009c043061a004c2d787bd01f208ea009c02103160b5c0c483370226004c31a84e68087161c004840106621624010840500b60a24004840100861c046ac82228087008420283110dea4e1c1fd402d869a038200ec5ef10f10036006802d01990036070802d001a000c00e822f06d204040458558803b007400681d1001200b4189822b03ae000c02e9173013a00342c8801d0af60744189805d052e09dc0119261008603bc016817f0012008403087bd0b4a16bc2d485eb203607040464061803a00340e8831300ba000c8b9948f008603bc004802d045602ac0b5830d005a008429f800905f2007400681d103ae000ca1c865905ae046c15581fd0de6054202ec04301de00b40bf801d001a074400483130456000c30180c70ca60c6c0b58f9c8087007400681d1001200b4189822b03ae000c02e8132805b007400681d1000600b413980e119360c4c34c402d801205c40068337003a06dc2bd85910386075c00480030042068c32c864d0d6200b417c847105ae06242c083090026042c09a840508860af41778042805b00240168049898e509c0ac402d801a068c358801d036e06ec006801d03a2000c010802d227a1f5c961833a805b002411b8175035e0a24098841a801b00742bd800301c2003403981c725f200b408381a30af64be4864805c805b326c326882e801b038400e857b0012000c0d48ed523e61d3c19c800d00e200b4779806500c2117432c864d0d62119c2da8049023602c42f581ff0119019600180210a9e15042e34061803a15ec3a780710352038408381a300bb196403d402d803a15ec3a7800d23e63b54070800300420c5400284030eb64ffc05082b4803b)) (q (ReplayFast.packedGroup 6 0x1ba006c669005210cc0064029804200cc3228a8c804f007c033803500362bd402582b2803f002400c803f009200840208c3080130064029802100ee002404e82cb172500260108077000a0f6c388936701a2033c004806e803300142d280190f7a00c41e1401b81f6056200cc0fb02b20c9c01080050b4a01240018cf30f7a3254140808b01de1f1409b8029221a056c05287f300c201e45128a8700fa03a400f4005800e0124957801b098603e400c8005003a03ec04580cf0142054c379910d004e00b44ce8add0a4a1c4456b402d8032006c07c84c30116054c37e87d101ae00743a3809f024e0002013c0270041006e00c801d01090066181800506de03ec164802d00720564079938b0dea1cfc07d8031131e26544c286352742006c00c4039859600e406583030062048c008853d0e7e1bd49c38a8701262a2a01cc02d0196003e193824b0062289451680f9001e18542f587bc805b0084002802786f60df4078401b804200141be80490142032495a80268023137408980b4800300040a2802c800301bc008855300063a0c86990bf20de01642f890eb007643a4000804d00710006001906f1d06006c000402d80de00442a980031cc639f401685f71d1600ee055804f00921baa01cc0910155005600a8037800e034406c4015800e0052018c007000201fc2ca806e8057001c07d8001003a01a405980bb018e02b424e80390bfe04b40df807f01a2107c21d80948047001c07a400d801a01b41ee814b03590086003800080230f34008401b80564052005c0c5000f001c0118037000a02c4005818d00421df2005c037000e008c002800d019a033c01d4007804601c401880370cb2017c01b86590ca2195c011807100f6002c02180fb008a000c0908047020a04ac9199299007a31c40ed858b0036052c073827d291e030c93c85cb0146001c8568ebd0402414a023c1371ec1011608980f302b1010e07d807b008e000c00580370cb2194432b8031004601c402880ad057e110c06d80430606015c0228c2927161bcc18f83e880af3074618883d02420e1c320405181ca01141088bc6808f01c40898117008e03ec0858158808f044c01b86510062008c15f80fb008719640388159008a04840eb898a801703ec01b86590ca2195c018801d00e211b40058113051a056422180f901b6011c4f6400b806e196432886570062007403d800b17d227a4056844317fa036c19a81cd17f500de0118071008600da023c11302b2279421884c11b2a011446c4043804601c402e4031804601c4009812100f603ec03880d101c611e40a580ed01d6016c021802300e2011c018805c808f016c021802300e200c401bc01300a100c602b859f0839008e0388023006e447ca339175011e00c2011c01300e2011c0838022808f01c4057800323fa011c15186510086004c058809721fa03042bb85630bca4a5c05440618006037a02fc1091f610106046807700c100c602080311eca07a47b44031808200c40cb8f6280bb004c02e81b104164312028c0bf00a24362011c0630046017c0f48e8680c708f486c405f83ca008a02ec0bf211e07948544051839642e2015c02b0a8e1c2c02f404180a238e2018c20503ca38e2011d0c5032e39d2007c4c906224ca49608137284500060078001008200dc06b80b8801f0004001800f01be02bc92d400f819e000403785530702000403785530162025c2bb859b0012008c0348065013a02647244009800631a43be4001801e0004001801101ae03440ce8f13001a17dc78c80091e2d003e00780010022034478581b31e0d003e00881e302fa00040688f0480030004007810d001e018c00080d5006201748b48009020500c606b8010801f0044000800f000603fc01890850aea3f2c41a4031800603fc008806b0272018c00081b101ee00c445b406b814a04a2031c0a500d604a403580010006417c8488011001e04e40e48063215d01ae0078001000600440d580a501f9018e2a294e2807744e404d4001814a000c01d80df000205f41048063028638d2031d23f027a391a000c00301be000491f8086800315a400081411eb500ee01d806300d6000c0a18f4c80d700ec031806b00ea00ec0318143001e3dac2b98fcb01ae3a5a03ac64d127901ae031803b02860222031c03b027a3f6c7d081b31f5500ee0be81e3007600f409e91af1f3d00ee0f1817d02863d62007c0a500c6003c01d806b02fa01d40a18f4680eb00f48d7813d1f1901ae01d81431e9200f48d7813d1f2100ee01d902f0002397a01dc17d0412396a007c01100ea06540be800300d6073c0aa8081016e15ec0eb81a9021e165c947800f260600ec29081930822020c0808f4b1e6e3a540fe8a24816f050c7ae4081807a043c09e91af1f4501d603a81550102050c044813d007a02dc10791af1f6902de01e91af1f4102267ad820f1ed102060e7806b000615ec0eb810f0b2e4a3c007803b03260d2c51240758006037c040808680c7000c05b801101fe045403a9031222a15ec0eb810f1fda4a3c01d80630452044203ac1150022000c05b81b1206a44542bd81d7021e165c947803b0ef210440448074822b004400180b7212240ec88a857b03ae043c07b8597251e00ec1538779082201d2088cec71d7606c475f410f80d6108206ac00301aa082c826410da1ca) (q (ReplayFast.packedGroup 4 0x3ec0ae80ad00ca04b400a400180020074039800b013e001c00183110012001400e80f9270e05843798bef01c202f45f440038012001400e8bf701ba2f9a000c00102ba024c0068031000a0b2416583030012000c54c8a8309be0d4416a8018801b00c4164800102ba000c008800f0fd61cfc1ec800d023a004a007c00f0011004e004800514ae00bc5304011800a002400e81f701ba0f22006c009000a28fc06e8a3680030024002801d00060034000812705960b24018801300225274380910d0dea444439e81d504a6006467b871f01160f240dc8a23002e28da00cca4f1456297c08e8a3c80270c0c0048005152629fc54884df06a200ba000c007006e0002006c0650055002607d8159000a03e400e800913ca0584011809e8013001c00480f50019002607d815927161bf43e88008801b03ec0188992801303ec00283930062262a002c009003a008c04f80050b4a32543e786d51b2a0212004c031001a008c00480050b4a03ec07c938b0f7a1bcc4c980a71531003605d8020801300240068671006a03ec0ac8011059600c4091400d801200142d280fb02b252743809111192a0032004c009003200360188a8a8013009c00d801f00ce001433e80090026015419380d3000a16dc33480030b4a0094010800d081210cc546807f081e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35438 : (runProg 6 (evenMask 217) (s35438,get4 s35438 0) p35438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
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
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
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
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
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
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h20 h28 h56 h64 h72 h76 h80 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35438 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4219,(R Z7539 u104 104),(R u1 Z3 1)⟩,⟨Z1111,Z5280,Z1111,Z1111⟩,⟨Z1948,Z5746,Z1948,Z1948⟩,⟨Z2942,Z6654,Z2942,Z2942⟩⟩,⟨⟨(R Z191 u76 76),Z4370,(R Z7687 u64 64),(R Z191 u76 76)⟩,⟨(R u28 Z1309 28),(R Z5385 u20 20),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2273,(R Z6028 u64 64),Z2273,Z2273⟩,⟨Z3205,Z6864,Z3205,Z3205⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4526 u106 106),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1502 29),Z5498,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2471 80),Z6224,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3462,Z7111,Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5194 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1759 u106 106),Z5615,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2616 113),Z6466,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3737,(R Z7312 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4254 u20 20),(R Z7560 u64 64),(R u65 Z32 65)⟩,⟨Z1148,(R Z5317 u20 20),Z1148,Z1148⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R Z5800 u106 106),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z3018,Z6704,Z3018,Z3018⟩⟩,⟨⟨(R u72 Z289 72),Z4415,Z7751,(R u72 Z289 72)⟩,⟨Z1360,Z5421,Z1360,Z1360⟩,⟨(R u109 Z2317 109),Z6074,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3259,Z6949,Z3259,Z3259⟩⟩,⟨⟨Z555,(R Z4562 u106 106),Z555,Z555⟩,⟨Z1553,(R Z5525 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z6276,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3527,Z7175,Z3527,Z3527⟩⟩,⟨⟨Z930,Z5213,Z930,Z930⟩,⟨Z1823,Z5652,Z1823,Z1823⟩,⟨(R u113 Z2720 113),Z6542,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3794,(R Z7354 u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4294 u20 20),(R Z7617 u64 64),(R u65 Z65 65)⟩,⟨Z1195,(R Z5340 u20 20),Z1195,Z1195⟩,⟨Z2151,Z5868,Z2151,Z2151⟩,⟨Z3044,Z6765,Z3044,Z3044⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4448,(R Z7782 u99 99),(R u103 (R u72 Z336 72) 103)⟩,⟨(R Z1411 u92 92),Z5443,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2335 45),(R Z6134 u99 99),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3318,(R Z7003 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z580 12),Z4603,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1591 93),Z5550,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),Z6380,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3617,Z7210,Z3617,Z3617⟩⟩,⟨⟨Z982,Z5235,Z982,Z982⟩,⟨Z1844,Z5675,Z1844,Z1844⟩,⟨Z2779,(R Z6576 u99 99),Z2779,Z2779⟩,⟨Z3866,(R Z7387 u64 64),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4332,(R Z7661 u104 104),(R u1 Z102 1)⟩,⟨(R u72 Z1233 72),(R Z5362 u20 20),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R Z2236 u99 99),(R Z5994 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u124 (R Z3103 u92 92) 124),Z6822,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z406,Z4492,(R (R Z7817 u64 64) u104 104),Z406⟩,⟨(R u93 Z1486 93),(R Z5466 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),Z6194,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3359,Z7056,Z3359,Z3359⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4672 u106 106),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5589,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),Z6424,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3663,(R Z7256 u64 64),Z3663,Z3663⟩⟩,⟨⟨(R Z1037 u92 92),Z5257,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5712,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2832 103),(R Z6606 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨(R Z3911 u20 20),Z7507,(R Z3911 u20 20),(R Z3911 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4230,(R Z7543 u104 104),(R u1 Z14 1)⟩,⟨Z1128,(R Z5293 u106 106),Z1128,Z1128⟩,⟨Z1967,Z5760,Z1967,Z1967⟩,⟨(R Z2970 u60 60),Z6664,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z244,Z4381,(R Z7736 u99 99),Z244⟩,⟨(R u28 Z1322 28),(R (R Z5398 u20 20) u106 106),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6040,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3209,Z6876,Z3209,Z3209⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4533,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5509,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R Z2482 u104 104),Z6240,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3488,(R Z7136 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R Z905 u20 20),(R Z5198 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1763 u106 106),Z5620,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u124 Z2662 124),Z6474,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3756,(R Z7319 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4270 u20 20),Z7576,(R u1 Z37 1)⟩,⟨Z1156,(R Z5322 u20 20),Z1156,Z1156⟩,⟨(R u56 Z2044 56),Z5806,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3029 124),(R Z6723 u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z321 u8 8),Z4419,(R Z7758 u64 64),(R Z321 u8 8)⟩,⟨Z1375,Z5426,Z1375,Z1375⟩,⟨(R u109 Z2321 109),Z6082,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3291 124),Z6953,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z559 u76 76),Z4569,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1557 29),Z5531,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),(R Z6292 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3538,(R Z7180 u104 104),Z3538,Z3538⟩⟩,⟨⟨Z934,Z5220,Z934,Z934⟩,⟨Z1827,Z5657,Z1827,Z1827⟩,⟨Z2742,Z6550,Z2742,Z2742⟩,⟨Z3830,(R Z7361 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4310 u20 20),(R Z7643 u99 99),(R u65 Z69 65)⟩,⟨Z1199,(R (R Z5345 u20 20) u106 106),Z1199,Z1199⟩,⟨Z2159,Z5958,Z2159,Z2159⟩,⟨(R u124 Z3080 124),(R Z6770 u99 99),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u103 Z345 103),Z4452,(R (R Z7790 u64 64) u99 99),(R u103 Z345 103)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5448,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6150,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3326,(R Z7010 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4616,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1595 93),Z5557,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2530 49),Z6388,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3632,(R Z7219 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z986,(R Z5240 u106 106),Z986,Z986⟩,⟨Z1864,(R Z5688 u106 106),Z1864,Z1864⟩,⟨(R Z2783 u120 120),(R Z6584 u99 99),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3875,Z7489,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4342 u106 106),(R (R Z7666 u64 64) u104 104),(R u65 Z116 65)⟩,⟨(R u72 Z1241 72),(R Z5367 u20 20),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2240 u99 99),Z6002,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6841,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u65 Z441 65),Z4496,(R Z7826 u64 64),(R u65 Z441 65)⟩,⟨(R u93 Z1490 93),Z5472,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),(R Z6202 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3378,Z7083,Z3378,Z3378⟩⟩,⟨⟨Z776,Z4687,Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5597,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2579 49),Z6432,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3689,(R Z7266 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R Z1041 u92 92),Z5262,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1925,Z5719,Z1925,Z1925⟩,⟨(R u56 Z2843 56),(R Z6614 u104 104),(R u56 Z2843 56),(R u56 Z2843 56)⟩,⟨Z4196,(R Z7522 u99 99),Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4235,Z7547,(R u65 Z22 65)⟩,⟨Z1139,Z5301,Z1139,Z1139⟩,⟨(R Z1973 u104 104),Z5774,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2979,Z6680,Z2979,Z2979⟩⟩,⟨⟨(R u14 Z264 14),Z4387,(R Z7741 u104 104),(R u14 Z264 14)⟩,⟨Z1352,(R Z5406 u20 20),Z1352,Z1352⟩,⟨(R u45 Z2302 45),Z6054,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3234 u64 64),Z6901,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z518 12),Z4546,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5514 u106 106),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2494 49),(R Z6258 u99 99),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3495,(R (R Z7144 u64 64) u99 99),Z3495,Z3495⟩⟩,⟨⟨Z920,(R Z5203 u20 20),Z920,Z920⟩,⟨(R Z1788 u39 39),(R Z5633 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2669 124),Z6484,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3761,(R Z7324 u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4277 u20 20),Z7590,(R u1 Z41 1)⟩,⟨Z1167,(R Z5328 u20 20),Z1167,Z1167⟩,⟨(R u45 Z2084 45),(R Z5841 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3033 124),Z6748,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4427,(R (R Z7770 u99 99) u104 104),(R (R Z325 u8 8) u39 39)⟩,⟨Z1401,Z5432,Z1401,Z1401⟩,⟨(R u109 Z2325 109),Z6090,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3297 124),(R Z6973 u99 99),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z563 u76 76),Z4584,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1567 29),Z5536,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),Z6356,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3589,(R Z7187 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R Z959 u20 20),Z5224,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1831,Z5663,Z1831,Z1831⟩,⟨(R u56 Z2750 56),Z6558,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3847,(R (R Z7369 u64 64) u99 99),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z88,Z4314,Z7647,Z88⟩,⟨(R u56 Z1205 56),(R Z5351 u20 20),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2198,Z5974,Z2198,Z2198⟩,⟨(R u124 Z3086 124),(R Z6778 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4467,(R Z7801 u104 104),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1472 29),Z5454,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6171,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3333,Z7017,Z3333,Z3333⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4651 u106 106),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u80 Z1640 80),(R Z5570 u106 106),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2550 113),Z6402,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3641,Z7233,Z3641,Z3641⟩⟩,⟨⟨Z1019,Z5246,Z1019,Z1019⟩,⟨(R Z1868 u99 99),Z5696,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2787,(R Z6592 u99 99),Z2787,Z2787⟩,⟨Z3879,Z7494,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4351,Z7673,(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),(R Z5373 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2244,Z6010,Z2244,Z2244⟩,⟨Z3158,(R Z6849 u99 99),Z3158,Z3158⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4511,Z7835,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1494 93),Z5479,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2424 109),Z6208,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3434,Z7088,Z3434,Z3434⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4703,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1723,Z5602,Z1723,Z1723⟩,⟨(R u49 Z2589 49),Z6444,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3715,(R Z7277 u64 64),Z3715,Z3715⟩⟩,⟨⟨(R u93 Z1076 93),Z5268,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1934,(R Z5732 u106 106),Z1934,Z1934⟩,⟨(R u56 Z2850 56),(R Z6624 u104 104),(R u56 Z2850 56),(R u56 Z2850 56)⟩,⟨Z4203,Z7529,Z4203,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4248,Z7554,(R u65 Z27 65)⟩,⟨Z1144,Z5312,Z1144,Z1144⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z5782,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2990,(R Z6688 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u72 Z276 72),Z4400,(R Z7746 u104 104),(R u72 Z276 72)⟩,⟨(R Z1356 u92 92),(R Z5417 u20 20),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2313 109),(R Z6066 u99 99),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3246,Z6910,Z3246,Z3246⟩⟩,⟨⟨Z531,Z4552,Z531,Z531⟩,⟨(R u93 Z1531 93),Z5520,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2502 49),Z6267,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3501,(R Z7157 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z924,Z5209,Z924,Z924⟩,⟨Z1819,Z5641,Z1819,Z1819⟩,⟨(R u49 Z2687 49),(R Z6534 u99 99),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3765,Z7339,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4288 u20 20) u106 106),(R (R Z7604 u64 64) u99 99),(R u1 Z45 1)⟩,⟨Z1183,(R Z5334 u20 20),Z1183,Z1183⟩,⟨(R Z2133 u106 106),(R Z5852 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3038,(R Z6756 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u72 Z332 72),(R Z4442 u106 106),(R (R (R Z7775 u64 64) u99 99) u104 104),(R u72 Z332 72)⟩,⟨(R Z1407 u92 92),Z5437,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2330 45),Z6108,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3306,(R Z6993 u104 104),Z3306,Z3306⟩⟩,⟨⟨(R u12 Z569 12),(R Z4596 u106 106),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1581 93),Z5542,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),(R Z6368 u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3596,(R Z7206 u99 99),Z3596,Z3596⟩⟩,⟨⟨Z970,Z5229,Z970,Z970⟩,⟨Z1835,Z5670,Z1835,Z1835⟩,⟨Z2769,(R Z6568 u64 64),Z2769,Z2769⟩,⟨Z3854,(R (R Z7376 u64 64) u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4326,(R Z7654 u99 99),(R u1 Z92 1)⟩,⟨Z1228,(R (R Z5356 u20 20) u106 106),Z1228,Z1228⟩,⟨Z2210,Z5982,Z2210,Z2210⟩,⟨(R u124 Z3095 124),(R Z6805 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u72 Z391 72),Z4476,(R (R Z7807 u64 64) u104 104),(R u72 Z391 72)⟩,⟨(R u29 Z1477 29),Z5459,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),Z6182,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3341,Z7039,Z3341,Z3341⟩⟩,⟨⟨Z724,(R Z4656 u106 106),Z724,Z724⟩,⟨Z1647,Z5580,Z1647,Z1647⟩,⟨(R u113 Z2554 113),(R Z6414 u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3647,(R Z7248 u99 99),Z3647,Z3647⟩⟩,⟨⟨Z1028,(R Z5251 u106 106),Z1028,Z1028⟩,⟨(R Z1894 u39 39),Z5707,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2828,(R (R Z6599 u64 64) u99 99),Z2828,Z2828⟩,⟨Z3883,(R Z7503 u99 99),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4364,Z7680,(R u72 Z174 72)⟩,⟨(R u93 Z1292 93),(R Z5380 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2253,Z6018,Z2253,Z2253⟩,⟨(R Z3182 u64 64),(R Z6857 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4516,(R Z7847 u64 64),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1498 93),(R Z5492 u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6216,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3455,(R Z7094 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4730,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,Z5608,Z1737,Z1737⟩,⟨(R u113 Z2603 113),(R Z6458 u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3722,Z7307,Z3722,Z3722⟩⟩,⟨⟨Z1095,Z5275,Z1095,Z1095⟩,⟨Z1943,Z5738,Z1943,Z1943⟩,⟨(R u56 Z2859 56),Z6636,(R u56 Z2859 56),(R u56 Z2859 56)⟩,⟨Z4211,(R Z7533 u99 99),Z4211,Z4211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4220,(R Z7540 u104 104),(R u1 Z7 1)⟩,⟨Z1114,Z5283,Z1114,Z1114⟩,⟨Z1950,Z5752,Z1950,Z1950⟩,⟨Z2946,Z6656,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z195 1),Z4374,(R (R Z7733 u99 99) u104 104),(R u1 Z195 1)⟩,⟨(R u28 Z1311 28),(R Z5388 u20 20),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u124 Z2274 124),Z6034,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3206,(R Z6868 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4527 u106 106),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5501,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u80 Z2474 80),Z6228,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3463,(R Z7117 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5195 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1760 u106 106),Z5616,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2626 u99 99),Z6468,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3738,Z7313,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4258 u20 20),(R Z7563 u64 64),(R u65 Z34 65)⟩,⟨Z1151,(R Z5318 u20 20),Z1151,Z1151⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z5801 u106 106),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R Z3023 u60 60),(R Z6708 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z298 u78 78),Z4416,Z7752,(R Z298 u78 78)⟩,⟨(R u28 Z1368 28),Z5422,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2318 109),Z6076,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3260,(R Z6950 u99 99),Z3260,Z3260⟩⟩,⟨⟨Z556,(R Z4564 u106 106),Z556,Z556⟩,⟨(R u29 Z1554 29),Z5526,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z6278,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3528,Z7176,Z3528,Z3528⟩⟩,⟨⟨Z931,(R Z5215 u106 106),Z931,Z931⟩,⟨Z1824,Z5653,Z1824,Z1824⟩,⟨Z2731,Z6544,Z2731,Z2731⟩,⟨Z3799,Z7356,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4295 u20 20),Z7625,(R u65 Z66 65)⟩,⟨Z1196,(R Z5341 u20 20),Z1196,Z1196⟩,⟨Z2152,Z5907,Z2152,Z2152⟩,⟨Z3045,Z6766,Z3045,Z3045⟩⟩,⟨⟨Z340,Z4449,(R Z7785 u99 99),Z340⟩,⟨Z1412,Z5444,Z1412,Z1412⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6140 u104 104),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3319,(R Z7004 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4604,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u93 Z1592 93),(R Z5552 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),Z6382,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3618,Z7213,Z3618,Z3618⟩⟩,⟨⟨Z983,Z5236,Z983,Z983⟩,⟨Z1858,Z5678,Z1858,Z1858⟩,⟨Z2780,(R Z6578 u99 99),Z2780,Z2780⟩,⟨Z3868,Z7390,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4334,(R Z7662 u104 104),(R u1 Z103 1)⟩,⟨(R u72 Z1235 72),(R Z5363 u20 20),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2237 u99 99),(R Z5996 u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z6828 u64 64),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4493,Z7818,(R u1 Z408 1)⟩,⟨(R u93 Z1487 93),Z5467,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6196,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3372,Z7061,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z755 80),Z4675,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5592,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z6426,Z2575,Z2575⟩,⟨Z3671,(R (R Z7257 u99 99) u104 104),Z3671,Z3671⟩⟩,⟨⟨Z1038,Z5258,Z1038,Z1038⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5715,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2833 103),(R Z6608 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨(R Z4190 u20 20),Z7508,(R Z4190 u20 20),(R Z4190 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4231,(R Z7544 u104 104),(R u1 Z18 1)⟩,⟨Z1132,(R Z5296 u106 106),Z1132,Z1132⟩,⟨Z1969,(R Z5769 u106 106),Z1969,Z1969⟩,⟨(R Z2972 u60 60),Z6668,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z247,Z4383,(R Z7738 u99 99),Z247⟩,⟨(R u28 Z1323 28),(R (R Z5401 u20 20) u106 106),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u45 Z2297 45),Z6046,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3211,(R Z6877 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z512,Z4534,Z512,Z512⟩,⟨(R u29 Z1507 29),Z5510,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),Z6244,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3489,(R (R Z7137 u99 99) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R Z906 u20 20),(R Z5199 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1773,Z5623,Z1773,Z1773⟩,⟨(R u124 Z2663 124),Z6476,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3758,Z7320,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4271 u20 20),(R Z7577 u64 64),(R u1 Z38 1)⟩,⟨Z1158,(R Z5325 u20 20),Z1158,Z1158⟩,⟨(R u56 Z2047 56),Z5809,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3030 124),Z6724,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4420,Z7761,(R (R Z322 u8 8) u39 39)⟩,⟨Z1376,Z5429,Z1376,Z1376⟩,⟨(R u109 Z2322 109),Z6084,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3293,Z6957,Z3293,Z3293⟩⟩,⟨⟨(R Z560 u76 76),Z4572,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1564 29),Z5532,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),Z6350,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3540,Z7181,Z3540,Z3540⟩⟩,⟨⟨Z936,Z5221,Z936,Z936⟩,⟨Z1828,Z5658,Z1828,Z1828⟩,⟨(R u56 Z2747 56),Z6552,(R u56 Z2747 56),(R u56 Z2747 56)⟩,⟨Z3842,(R (R Z7362 u99 99) u104 104),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4311 u20 20),(R Z7644 u104 104),(R u65 Z70 65)⟩,⟨Z1200,(R Z5346 u20 20),Z1200,Z1200⟩,⟨Z2161,Z5962,Z2161,Z2161⟩,⟨(R u124 Z3081 124),(R Z6771 u104 104),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u103 Z346 103),Z4462,(R Z7797 u104 104),(R u103 Z346 103)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5449,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2357 109),Z6164,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3327,(R Z7011 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4618,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1604,Z5558,Z1604,Z1604⟩,⟨(R u49 Z2531 49),Z6392,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3633,Z7228,Z3633,Z3633⟩⟩,⟨⟨Z988,Z5241,Z988,Z988⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z5691 u106 106),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R Z2784 u120 120),(R Z6586 u99 99),(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3876,Z7491,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4345,Z7667,(R u65 Z117 65)⟩,⟨(R u72 Z1244 72),(R Z5368 u20 20),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R Z2241 u99 99),Z6004,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6842,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u65 Z446 65),Z4506,(R Z7829 u64 64),(R u65 Z446 65)⟩,⟨(R u93 Z1491 93),(R Z5474 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),(R Z6204 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3382,Z7085,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4691,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5598,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),Z6434,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3707,(R Z7270 u104 104),Z3707,Z3707⟩⟩,⟨⟨Z1042,Z5263,Z1042,Z1042⟩,⟨Z1928,Z5720,Z1928,Z1928⟩,⟨(R u56 Z2844 56),(R Z6616 u104 104),(R u56 Z2844 56),(R u56 Z2844 56)⟩,⟨Z4198,(R Z7523 u104 104),Z4198,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4236,Z7550,(R u65 Z23 65)⟩,⟨Z1140,Z5302,Z1140,Z1140⟩,⟨(R Z1974 u104 104),Z5777,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u124 Z2983 124),Z6682,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u14 Z265 14),Z4388,(R Z7742 u104 104),(R u14 Z265 14)⟩,⟨Z1353,(R Z5407 u20 20),Z1353,Z1353⟩,⟨(R u45 Z2303 45),Z6056,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3235 u64 64),Z6903,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u12 Z519 12),Z4547,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1527 93),Z5515,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2497 49),(R Z6260 u99 99),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3496,(R Z7145 u104 104),Z3496,Z3496⟩⟩,⟨⟨Z921,(R Z5206 u20 20),Z921,Z921⟩,⟨Z1789,(R Z5636 u106 106),Z1789,Z1789⟩,⟨Z2670,Z6488,Z2670,Z2670⟩,⟨Z3762,Z7328,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4278 u20 20),(R Z7596 u64 64),(R u1 Z42 1)⟩,⟨Z1170,(R Z5329 u20 20),Z1170,Z1170⟩,⟨(R u109 Z2121 109),(R Z5842 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3034 124),Z6752,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u72 Z328 72),Z4430,(R (R Z7771 u99 99) u104 104),(R u72 Z328 72)⟩,⟨Z1402,Z5433,Z1402,Z1402⟩,⟨(R u109 Z2326 109),Z6092,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3300,(R Z6974 u104 104),Z3300,Z3300⟩⟩,⟨⟨Z564,Z4587,Z564,Z564⟩,⟨(R u29 Z1568 29),Z5537,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),Z6362,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3591,Z7202,Z3591,Z3591⟩⟩,⟨⟨(R Z960 u20 20),Z5225,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1832,(R Z5665 u106 106),Z1832,Z1832⟩,⟨Z2751,Z6560,Z2751,Z2751⟩,⟨Z3848,(R Z7370 u104 104),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4318,(R Z7651 u64 64),(R u1 Z89 1)⟩,⟨(R u56 Z1210 56),(R Z5352 u20 20),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2203,Z5976,Z2203,Z2203⟩,⟨(R u124 Z3089 124),Z6794,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u72 Z385 72),Z4468,(R (R Z7802 u64 64) u104 104),(R u72 Z385 72)⟩,⟨(R u29 Z1473 29),Z5455,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,Z6172,Z2382,Z2382⟩,⟨Z3335,(R Z7021 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4652 u106 106),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1641,(R Z5571 u106 106),Z1641,Z1641⟩,⟨(R u113 Z2551 113),Z6404,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3642,Z7234,Z3642,Z3642⟩⟩,⟨⟨Z1021,Z5247,Z1021,Z1021⟩,⟨(R (R Z1869 u99 99) u104 104),Z5697,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u56 Z2789 56),(R Z6594 u99 99),(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3880,Z7495,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z141,Z4352,Z7674,Z141⟩,⟨(R u93 Z1281 93),(R (R Z5375 u20 20) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u12 Z2246 12),Z6012,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3179 u64 64),(R Z6850 u99 99),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u14 Z466 14),Z4512,(R Z7836 u64 64),(R u14 Z466 14)⟩,⟨(R u93 Z1495 93),Z5480,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,Z6210,Z2435,Z2435⟩,⟨Z3451,Z7089,Z3451,Z3451⟩⟩,⟨⟨Z830,Z4704,Z830,Z830⟩,⟨Z1734,Z5603,Z1734,Z1734⟩,⟨(R u49 Z2590 49),(R Z6448 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3716,Z7284,Z3716,Z3716⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5270 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,(R Z5733 u106 106),Z1936,Z1936⟩,⟨(R u56 Z2852 56),(R (R Z6626 u64 64) u104 104),(R u56 Z2852 56),(R u56 Z2852 56)⟩,⟨Z4206,(R Z7530 u64 64),Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4250,Z7555,(R u65 Z28 65)⟩,⟨Z1145,(R Z5314 u20 20),Z1145,Z1145⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z5788,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨(R Z2997 u106 106),Z6692,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u72 Z277 72),Z4402,(R (R Z7747 u64 64) u104 104),(R u72 Z277 72)⟩,⟨(R Z1357 u92 92),Z5418,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2314 109),(R Z6068 u99 99),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3247,Z6918,Z3247,Z3247⟩⟩,⟨⟨Z550,Z4553,Z550,Z550⟩,⟨(R u93 Z1533 93),Z5521,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2504 49),Z6268,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3503,Z7165,Z3503,Z3503⟩⟩,⟨⟨Z926,Z5210,Z926,Z926⟩,⟨Z1820,Z5642,Z1820,Z1820⟩,⟨(R u113 Z2708 113),(R Z6536 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3771,Z7341,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4290 u20 20),(R Z7605 u104 104),(R u65 Z62 65)⟩,⟨Z1184,(R Z5335 u20 20),Z1184,Z1184⟩,⟨Z2144,Z5855,Z2144,Z2144⟩,⟨Z3041,Z6757,Z3041,Z3041⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z4443 u106 106),(R Z7776 u99 99),(R u103 (R u72 Z333 72) 103)⟩,⟨(R Z1408 u92 92),Z5438,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2331 45),Z6114,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3309 124),Z6994,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4599,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1582 93),(R Z5544 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z6376,Z2522,Z2522⟩,⟨Z3613,(R Z7207 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z971,Z5230,Z971,Z971⟩,⟨Z1836,Z5671,Z1836,Z1836⟩,⟨Z2770,(R (R Z6570 u99 99) u104 104),Z2770,Z2770⟩,⟨Z3855,Z7377,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4327,(R Z7655 u99 99),(R u1 Z99 1)⟩,⟨Z1229,(R Z5357 u20 20),Z1229,Z1229⟩,⟨Z2211,Z5984,Z2211,Z2211⟩,⟨(R u124 (R Z3100 u92 92) 124),Z6808,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4478,(R Z7808 u104 104),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5462,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2394 45),Z6184,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3351,(R Z7045 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4666 u106 106),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u80 Z1648 80),Z5586,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2555 113),(R Z6416 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3649,(R Z7249 u104 104),Z3649,Z3649⟩⟩,⟨⟨Z1031,Z5252,Z1031,Z1031⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5708,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2829 103),(R (R Z6600 u64 64) u99 99),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3884,(R Z7504 u104 104),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4366,(R Z7681 u64 64),(R u72 Z179 72)⟩,⟨(R u93 Z1293 93),(R Z5381 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u12 Z2255 12),Z6020,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3183,(R Z6858 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u12 Z475 12),Z4517,(R Z7848 u64 64),(R u12 Z475 12)⟩,⟨(R u93 Z1499 93),(R Z5493 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6218,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3456,(R Z7106 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4731,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1750,(R Z5610 u106 106),Z1750,Z1750⟩,⟨(R u113 Z2605 113),(R Z6460 u99 99),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3724,Z7308,Z3724,Z3724⟩⟩,⟨⟨Z1101,Z5276,Z1101,Z1101⟩,⟨Z1945,Z5741,Z1945,Z1945⟩,⟨(R (R u56 Z2864 56) u64 64),Z6644,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩,⟨Z4212,(R Z7534 u99 99),Z4212,Z4212⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4227 u106 106),(R Z7541 u104 104),(R u1 Z8 1)⟩,⟨Z1117,Z5284,Z1117,Z1117⟩,⟨Z1956,Z5755,Z1956,Z1956⟩,⟨Z2965,Z6658,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z201 1),Z4376,(R Z7734 u99 99),(R u1 Z201 1)⟩,⟨Z1315,(R Z5389 u20 20),Z1315,Z1315⟩,⟨(R u124 Z2276 124),Z6036,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3207,Z6869,Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4530,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1504 29),Z5502,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2477 80),(R Z6232 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3465,(R Z7128 u99 99),Z3465,Z3465⟩⟩,⟨⟨Z883,(R Z5196 u20 20),Z883,Z883⟩,⟨Z1761,(R Z5618 u106 106),Z1761,Z1761⟩,⟨Z2628,Z6470,Z2628,Z2628⟩,⟨Z3739,Z7314,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z35,(R Z4262 u20 20),(R Z7570 u104 104),Z35⟩,⟨Z1154,(R (R Z5320 u20 20) u106 106),Z1154,Z1154⟩,⟨Z2041,Z5802,Z2041,Z2041⟩,⟨(R u124 Z3026 124),(R Z6712 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z300,Z4417,(R Z7753 u64 64),Z300⟩,⟨(R u28 Z1369 28),(R Z5424 u106 106),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2319 109),Z6078,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3261,(R Z6951 u104 104),Z3261,Z3261⟩⟩,⟨⟨Z557,Z4565,Z557,Z557⟩,⟨(R u29 Z1555 29),Z5527,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),Z6284,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3531,Z7178,Z3531,Z3531⟩⟩,⟨⟨Z932,Z5216,Z932,Z932⟩,⟨Z1825,Z5654,Z1825,Z1825⟩,⟨Z2734,Z6546,Z2734,Z2734⟩,⟨Z3823,Z7357,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4296 u20 20),(R Z7626 u64 64),(R u65 Z67 65)⟩,⟨Z1197,(R Z5342 u20 20),Z1197,Z1197⟩,⟨Z2156,Z5954,Z2156,Z2156⟩,⟨Z3051,Z6767,Z3051,Z3051⟩⟩,⟨⟨(R u103 Z342 103),Z4450,(R (R Z7786 u64 64) u99 99),(R u103 Z342 103)⟩,⟨(R u28 Z1414 28),Z5445,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u45 Z2337 45),Z6144,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3320,(R (R Z7008 u64 64) u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4614,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u93 Z1593 93),Z5553,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),Z6384,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3619,(R Z7214 u64 64),Z3619,Z3619⟩⟩,⟨⟨Z984,Z5237,Z984,Z984⟩,⟨Z1859,Z5679,Z1859,Z1859⟩,⟨(R Z2781 u120 120),(R Z6580 u99 99),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3873,(R Z7391 u64 64),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4335,(R Z7663 u104 104),(R u1 Z104 1)⟩,⟨Z1238,(R Z5364 u20 20),Z1238,Z1238⟩,⟨Z2238,(R Z5998 u104 104),Z2238,Z2238⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6839 u99 99),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u65 Z434 65),Z4494,(R Z7822 u64 64),(R u65 Z434 65)⟩,⟨(R u93 Z1488 93),Z5468,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),(R Z6198 u99 99),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3373,Z7064,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z756 80),Z4676,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5593,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),Z6428,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3675,(R Z7259 u99 99),Z3675,Z3675⟩⟩,⟨⟨(R Z1039 u92 92),Z5259,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1917 109),Z5716,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2835 u120 120),(R Z6610 u104 104),(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨(R Z4191 u20 20),Z7509,(R Z4191 u20 20),(R Z4191 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4232,(R (R Z7545 u64 64) u104 104),(R u65 Z19 65)⟩,⟨Z1133,(R Z5297 u106 106),Z1133,Z1133⟩,⟨(R Z1971 u104 104),(R Z5772 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u124 Z2973 124),(R Z6672 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u14 Z255 14),Z4384,(R Z7739 u99 99),(R u14 Z255 14)⟩,⟨Z1327,(R (R Z5402 u20 20) u106 106),Z1327,Z1327⟩,⟨(R u45 Z2298 45),Z6048,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3232 u64 64),(R Z6880 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 Z513 12),Z4535,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5511,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2492 49),Z6246,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3491,(R Z7138 u99 99),Z3491,Z3491⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z5201 u20 20) u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1786 u39 39),Z5624,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2664,Z6480,Z2664,Z2664⟩,⟨Z3759,Z7322,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4274 u20 20),(R Z7588 u99 99),(R u1 Z39 1)⟩,⟨Z1160,(R Z5326 u20 20),Z1160,Z1160⟩,⟨(R (R Z2052 u8 8) u39 39),Z5810,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u124 Z3031 124),Z6725,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4422,(R Z7762 u64 64),(R (R Z323 u8 8) u39 39)⟩,⟨Z1380,Z5430,Z1380,Z1380⟩,⟨(R u109 Z2323 109),Z6086,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3294,(R Z6958 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R Z561 u76 76),Z4582,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1565 29),Z5533,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),Z6352,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3546,Z7182,Z3546,Z3546⟩⟩,⟨⟨(R Z957 u20 20),Z5222,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1829,Z5661,Z1829,Z1829⟩,⟨(R u56 Z2748 56),Z6554,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3843,(R Z7363 u99 99),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4312 u20 20),Z7645,(R u65 Z71 65)⟩,⟨Z1201,(R Z5347 u20 20),Z1201,Z1201⟩,⟨Z2189,Z5964,Z2189,Z2189⟩,⟨(R u124 Z3083 124),Z6772,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u72 Z380 72),Z4463,(R Z7798 u104 104),(R u72 Z380 72)⟩,⟨(R (R u28 (R Z1435 u20 20) 28) u60 60),Z5452,(R (R u28 (R Z1435 u20 20) 28) u60 60),(R (R u28 (R Z1435 u20 20) 28) u60 60)⟩,⟨(R u109 Z2358 109),(R Z6168 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3328,(R (R Z7015 u64 64) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4619,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,(R Z5566 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2532 49),Z6396,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3635,(R Z7230 u104 104),Z3635,Z3635⟩⟩,⟨⟨Z1016,Z5242,Z1016,Z1016⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5692 u106 106),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2785,(R Z6588 u99 99),Z2785,Z2785⟩,⟨Z3877,(R Z7492 u99 99),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4349,Z7668,(R u65 Z125 65)⟩,⟨(R Z1249 u120 120),(R Z5371 u20 20),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2242,Z6006,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6847 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z447 65),Z4507,(R Z7831 u64 64),(R u65 Z447 65)⟩,⟨(R u93 Z1492 93),Z5475,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6206,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3384,(R Z7086 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4692,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5599,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),Z6436,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3708,(R (R Z7271 u64 64) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u29 Z1044 29),Z5266,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1930,Z5723,Z1930,Z1930⟩,⟨(R u56 Z2846 56),(R Z6618 u104 104),(R u56 Z2846 56),(R u56 Z2846 56)⟩,⟨Z4200,Z7524,Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4246,(R Z7551 u64 64),(R u65 Z25 65)⟩,⟨Z1142,Z5305,Z1142,Z1142⟩,⟨Z1975,Z5778,Z1975,Z1975⟩,⟨(R u124 Z2985 124),Z6683,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4395 u106 106),(R Z7743 u104 104),(R u14 Z267 14)⟩,⟨(R Z1354 u92 92),(R Z5410 u20 20),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2306 45),Z6062,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3237,Z6907,Z3237,Z3237⟩⟩,⟨⟨(R u12 Z520 12),Z4549,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u93 Z1528 93),Z5516,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2498 49),(R Z6264 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3498,(R (R Z7151 u64 64) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z922,(R Z5207 u20 20),Z922,Z922⟩,⟨(R Z1791 u39 39),(R Z5637 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u124 Z2674 124),(R Z6490 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3763,Z7336,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4280 u20 20),(R Z7598 u99 99),(R u1 Z43 1)⟩,⟨Z1172,(R Z5330 u20 20),Z1172,Z1172⟩,⟨(R u109 Z2122 109),(R Z5845 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3035 124),Z6754,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u72 Z329 72),Z4435,(R (R Z7773 u99 99) u104 104),(R u72 Z329 72)⟩,⟨Z1404,Z5434,Z1404,Z1404⟩,⟨(R u109 Z2328 109),(R Z6100 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3302 124),Z6975,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4588,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1569 29),Z5540,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2518 113),Z6364,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3594,Z7203,Z3594,Z3594⟩⟩,⟨⟨Z962,Z5226,Z962,Z962⟩,⟨Z1833,Z5666,Z1833,Z1833⟩,⟨Z2754,Z6564,Z2754,Z2754⟩,⟨Z3849,(R Z7371 u104 104),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4319,(R (R Z7652 u99 99) u104 104),(R u1 Z90 1)⟩,⟨(R u56 Z1216 56),(R Z5353 u20 20),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2206,Z5978,Z2206,Z2206⟩,⟨(R u124 Z3090 124),(R Z6798 u104 104),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4470,(R Z7803 u104 104),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u29 Z1474 29),(R Z5457 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),Z6178,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3337,Z7029,Z3337,Z3337⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4654 u106 106),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u80 Z1642 80),Z5575,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2552 113),Z6410,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3644,Z7235,Z3644,Z3644⟩⟩,⟨⟨Z1022,Z5248,Z1022,Z1022⟩,⟨(R Z1870 u104 104),Z5700,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u56 Z2796 56),(R Z6596 u99 99),(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3881,(R Z7500 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4362,Z7678,(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1286 93),(R Z5376 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u12 Z2249 12),Z6014,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3180 u64 64),(R (R Z6855 u64 64) u99 99),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4514,Z7844,(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1496 93),(R Z5488 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2457 u16 16),Z6212,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3452,Z7091,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4707,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z5606,Z1735,Z1735⟩,⟨(R u49 Z2591 49),Z6454,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3718,Z7285,Z3718,Z3718⟩⟩,⟨⟨(R u93 Z1082 93),Z5271,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,(R Z5736 u106 106),Z1937,Z1937⟩,⟨(R u56 Z2853 56),(R (R Z6628 u64 64) u104 104),(R u56 Z2853 56),(R u56 Z2853 56)⟩,⟨Z4207,(R (R Z7531 u99 99) u104 104),Z4207,Z4207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4251,(R Z7556 u64 64),(R u65 Z30 65)⟩,⟨Z1146,(R Z5315 u20 20),Z1146,Z1146⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R Z5796 u106 106),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2999,Z6696,Z2999,Z2999⟩⟩,⟨⟨(R u72 Z285 72),Z4403,Z7748,(R u72 Z285 72)⟩,⟨Z1358,Z5419,Z1358,Z1358⟩,⟨(R u109 Z2315 109),(R Z6070 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3255,Z6946,Z3255,Z3255⟩⟩,⟨⟨Z551,Z4555,Z551,Z551⟩,⟨(R u93 Z1535 93),Z5522,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),Z6272,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3505,(R Z7166 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z927,Z5211,Z927,Z927⟩,⟨Z1821,Z5645,Z1821,Z1821⟩,⟨(R u113 Z2714 113),(R Z6538 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3774,(R Z7342 u64 64),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4292 u20 20),(R Z7607 u104 104),(R u65 Z63 65)⟩,⟨Z1187,(R Z5338 u20 20),Z1187,Z1187⟩,⟨Z2146,Z5856,Z2146,Z2146⟩,⟨Z3042,Z6758,Z3042,Z3042⟩⟩,⟨⟨(R u72 Z334 72),Z4445,(R Z7777 u99 99),(R u72 Z334 72)⟩,⟨(R Z1409 u92 92),Z5441,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2332 45),Z6116,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3314 u120 120),(R Z7000 u64 64),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4600,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 Z1583 93),Z5546,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),Z6378,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3614,Z7208,Z3614,Z3614⟩⟩,⟨⟨Z979,Z5233,Z979,Z979⟩,⟨Z1837,(R Z5673 u106 106),Z1837,Z1837⟩,⟨Z2777,(R (R Z6572 u99 99) u104 104),Z2777,Z2777⟩,⟨Z3857,Z7378,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4330,(R (R Z7659 u64 64) u99 99),(R u1 Z100 1)⟩,⟨(R u72 Z1230 72),(R Z5358 u20 20),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2212,Z5990,Z2212,Z2212⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z6809 u99 99),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z4486 u106 106),(R Z7810 u104 104),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u93 Z1484 93),Z5463,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z6186,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3352,Z7054,Z3352,Z3352⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4667 u106 106),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u80 Z1652 80),Z5587,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2556 113),(R Z6418 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3651,Z7251,Z3651,Z3651⟩⟩,⟨⟨Z1034,Z5253,Z1034,Z1034⟩,⟨(R u109 Z1905 109),(R Z5710 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u103 Z2830 103),(R Z6602 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3885,Z7505,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4367,Z7682,(R u72 Z180 72)⟩,⟨(R u93 Z1299 93),(R (R Z5383 u20 20) u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u12 Z2257 12),Z6024,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3195,(R (R Z6862 u64 64) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u14 Z477 14),Z4518,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1500,Z5494,Z1500,Z1500⟩,⟨(R (R Z2461 u16 16) u64 64),Z6220,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3458,Z7108,Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4732,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,Z5611,Z1751,Z1751⟩,⟨(R u113 Z2612 113),(R Z6462 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3733,Z7310,Z3733,Z3733⟩⟩,⟨⟨Z1107,(R Z5278 u106 106),Z1107,Z1107⟩,⟨Z1946,Z5742,Z1946,Z1946⟩,⟨(R u49 Z2895 49),Z6648,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z4215,(R Z7536 u99 99),Z4215,Z4215⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4228 u106 106),(R Z7542 u104 104),(R u1 Z11 1)⟩,⟨Z1119,(R Z5292 u106 106),Z1119,Z1119⟩,⟨Z1957,Z5759,Z1957,Z1957⟩,⟨(R Z2969 u60 60),Z6660,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4378,(R Z7735 u99 99),(R u65 Z221 65)⟩,⟨(R u28 Z1321 28),(R (R Z5397 u20 20) u106 106),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u124 Z2285 124),Z6038,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3208,(R Z6873 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4531,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1505 29),Z5508,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2480 80),Z6238,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3467,(R Z7129 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R Z904 u20 20),(R Z5197 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1762 u106 106),Z5619,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6472,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3741,Z7318,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4266 u20 20),Z7573,(R u1 Z36 1)⟩,⟨Z1155,(R Z5321 u20 20),Z1155,Z1155⟩,⟨(R u56 Z2042 56),Z5805,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3028 124),Z6714,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z314,Z4418,Z7754,Z314⟩,⟨(R u28 Z1370 28),Z5425,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2320 109),Z6080,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3263,Z6952,Z3263,Z3263⟩⟩,⟨⟨Z558,Z4568,Z558,Z558⟩,⟨(R u29 Z1556 29),Z5530,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),Z6288,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3536,(R Z7179 u99 99),Z3536,Z3536⟩⟩,⟨⟨Z933,Z5217,Z933,Z933⟩,⟨Z1826,(R Z5656 u106 106),Z1826,Z1826⟩,⟨(R u56 Z2736 56),Z6548,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3829,Z7358,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4306 u20 20),(R Z7629 u64 64),(R u65 Z68 65)⟩,⟨Z1198,(R Z5343 u20 20),Z1198,Z1198⟩,⟨Z2158,Z5956,Z2158,Z2158⟩,⟨(R u124 Z3079 124),Z6769,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z343,Z4451,(R Z7789 u99 99),Z343⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z5447 u106 106),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6148,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3321,(R Z7009 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4615,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1594 93),Z5554,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),Z6386,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3620,Z7217,Z3620,Z3620⟩⟩,⟨⟨Z985,Z5238,Z985,Z985⟩,⟨Z1860,(R Z5687 u106 106),Z1860,Z1860⟩,⟨(R Z2782 u120 120),(R Z6582 u99 99),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3874,Z7392,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4336,(R Z7665 u104 104),(R u65 Z115 65)⟩,⟨(R u72 Z1239 72),(R (R Z5366 u20 20) u106 106),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R Z2239 u99 99),(R Z6000 u104 104),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6840 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u65 Z440 65),Z4495,Z7825,(R u65 Z440 65)⟩,⟨(R u93 Z1489 93),Z5471,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6200 u99 99),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3375,Z7082,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z757 80),Z4686,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5596,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),Z6430,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3677,(R Z7265 u104 104),Z3677,Z3677⟩⟩,⟨⟨(R Z1040 u92 92),(R Z5261 u106 106),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1924,(R Z5718 u106 106),Z1924,Z1924⟩,⟨(R u56 Z2841 56),(R Z6612 u104 104),(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z4194,(R Z7511 u64 64),Z4194,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4234,Z7546,(R u65 Z21 65)⟩,⟨Z1134,Z5298,Z1134,Z1134⟩,⟨(R Z1972 u104 104),(R Z5773 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u124 Z2976 124),Z6676,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u14 Z256 14),Z4386,(R (R Z7740 u64 64) u99 99),(R u14 Z256 14)⟩,⟨Z1341,(R Z5403 u20 20),Z1341,Z1341⟩,⟨(R u45 Z2299 45),Z6050,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3233 u64 64),(R Z6882 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z515 12),Z4536,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1509 29),Z5512,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2493 49),Z6256,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3493,(R Z7139 u99 99),Z3493,Z3493⟩⟩,⟨⟨Z908,(R Z5202 u20 20),Z908,Z908⟩,⟨(R Z1787 u39 39),(R Z5632 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u124 Z2668 124),Z6482,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3760,(R Z7323 u99 99),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4276 u20 20),(R Z7589 u104 104),(R u1 Z40 1)⟩,⟨Z1165,(R Z5327 u20 20),Z1165,Z1165⟩,⟨Z2083,Z5816,Z2083,Z2083⟩,⟨(R u124 Z3032 124),(R Z6730 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4426,(R (R Z7769 u99 99) u104 104),(R (R Z324 u8 8) u39 39)⟩,⟨Z1400,Z5431,Z1400,Z1400⟩,⟨(R u109 Z2324 109),Z6088,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3296 124),(R Z6970 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4583,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1566 29),(R Z5535 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),Z6354,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3585,Z7183,Z3585,Z3585⟩⟩,⟨⟨(R Z958 u20 20),Z5223,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1830,Z5662,Z1830,Z1830⟩,⟨(R u56 Z2749 56),Z6556,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3845,(R Z7364 u99 99),Z3845,Z3845⟩⟩⟩,⟨⟨⟨Z87,Z4313,Z7646,Z87⟩,⟨Z1203,(R Z5350 u20 20),Z1203,Z1203⟩,⟨Z2197,Z5968,Z2197,Z2197⟩,⟨(R u124 Z3084 124),Z6774,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4466,(R Z7800 u104 104),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1468 29),Z5453,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),Z6170,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3331,Z7016,Z3331,Z3331⟩⟩,⟨⟨(R u14 Z688 14),Z4620,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5567 u106 106),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R Z6400 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3639,Z7231,Z3639,Z3639⟩⟩,⟨⟨Z1018,Z5245,Z1018,Z1018⟩,⟨(R (R Z1867 u99 99) u104 104),Z5693,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R Z2786 u120 120),(R Z6590 u99 99),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3878,(R Z7493 u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4350,(R Z7672 u64 64),(R u65 Z126 65)⟩,⟨Z1254,(R Z5372 u20 20),Z1254,Z1254⟩,⟨Z2243,Z6008,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6848 u99 99) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z459,Z4510,Z7833,Z459⟩,⟨(R u93 Z1493 93),Z5476,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6207,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3385,(R Z7087 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4702,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1712,(R Z5601 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2588 49),Z6440,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3710,Z7272,Z3710,Z3710⟩⟩,⟨⟨(R u93 Z1070 93),Z5267,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1931,Z5724,Z1931,Z1931⟩,⟨(R u56 Z2847 56),(R Z6620 u104 104),(R u56 Z2847 56),(R u56 Z2847 56)⟩,⟨Z4202,Z7525,Z4202,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4247,Z7553,(R u65 Z26 65)⟩,⟨Z1143,Z5306,Z1143,Z1143⟩,⟨(R Z1976 u104 104),Z5781,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u124 Z2987 124),Z6684,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z270 u8 8),Z4399,(R Z7745 u104 104),(R Z270 u8 8)⟩,⟨(R Z1355 u92 92),(R Z5411 u20 20),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6064,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3242,(R Z6909 u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u12 Z522 12),Z4551,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1530 93),Z5519,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2500 49),Z6266,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3500,Z7153,Z3500,Z3500⟩⟩,⟨⟨Z923,Z5208,Z923,Z923⟩,⟨Z1818,Z5638,Z1818,Z1818⟩,⟨(R Z2677 u120 120),(R Z6492 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3764,Z7338,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4286 u20 20) u106 106),(R Z7599 u99 99),(R u1 Z44 1)⟩,⟨Z1181,(R Z5331 u20 20),Z1181,Z1181⟩,⟨(R u109 Z2128 109),(R Z5846 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3037,(R Z6755 u99 99),Z3037,Z3037⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4436,(R (R Z7774 u99 99) u104 104),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1406,(R Z5436 u106 106),Z1406,Z1406⟩,⟨Z2329,Z6104,Z2329,Z2329⟩,⟨(R u124 Z3303 124),(R Z6981 u64 64),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z4595 u106 106),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1580 93),Z5541,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),(R Z6366 u99 99),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3595,Z7205,Z3595,Z3595⟩⟩,⟨⟨Z967,(R Z5228 u106 106),Z967,Z967⟩,⟨Z1834,Z5667,Z1834,Z1834⟩,⟨Z2768,(R Z6566 u64 64),Z2768,Z2768⟩,⟨Z3850,(R Z7372 u104 104),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4322,(R Z7653 u99 99),(R u1 Z91 1)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5354 u20 20),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2209,Z5980,Z2209,Z2209⟩,⟨(R u124 Z3092 124),Z6799,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4474,(R Z7804 u104 104),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1476 29),Z5458,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2385 45),Z6180,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3339,(R Z7030 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4655 u106 106),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u80 Z1646 80),Z5579,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2553 113),Z6412,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3645,(R Z7237 u64 64),Z3645,Z3645⟩⟩,⟨⟨Z1025,Z5249,Z1025,Z1025⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨(R u103 Z2827 103),(R (R Z6598 u64 64) u99 99),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3882,Z7502,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4363,Z7679,(R u72 Z173 72)⟩,⟨(R u93 Z1287 93),(R Z5377 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u12 Z2251 12),Z6016,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3181 u64 64),(R Z6856 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4515,Z7846,(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1497 93),(R Z5489 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6214,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3454,Z7093,Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4708,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,Z5607,Z1736,Z1736⟩,⟨(R u113 Z2602 113),Z6456,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3719,(R Z7291 u64 64),Z3719,Z3719⟩⟩,⟨⟨(R u93 Z1083 93),Z5272,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,(R Z5737 u106 106),Z1940,Z1940⟩,⟨(R u56 Z2856 56),Z6632,(R u56 Z2856 56),(R u56 Z2856 56)⟩,⟨Z4208,(R Z7532 u99 99),Z4208,Z4208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4252,Z7559,(R u65 Z31 65)⟩,⟨Z1147,(R Z5316 u20 20),Z1147,Z1147⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5797 u106 106),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z3012,(R Z6700 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u72 Z286 72),Z4404,Z7749,(R u72 Z286 72)⟩,⟨(R Z1359 u92 92),Z5420,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2316 109),(R Z6072 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3258,Z6947,Z3258,Z3258⟩⟩,⟨⟨Z554,Z4556,Z554,Z554⟩,⟨(R Z1552 u78 78),Z5523,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2506 113),Z6274,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3506,(R Z7169 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z929,Z5212,Z929,Z929⟩,⟨Z1822,Z5646,Z1822,Z1822⟩,⟨(R u113 Z2719 113),(R Z6540 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3793,(R Z7353 u99 99),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4293 u20 20),(R (R Z7611 u64 64) u104 104),(R u65 Z64 65)⟩,⟨Z1193,(R Z5339 u20 20),Z1193,Z1193⟩,⟨Z2150,Z5862,Z2150,Z2150⟩,⟨Z3043,(R Z6763 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4446,(R (R Z7781 u64 64) u99 99),(R u103 (R u72 Z335 72) 103)⟩,⟨(R Z1410 u92 92),Z5442,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6120,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3317,(R Z7002 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4602,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1590 93),Z5549,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z6379,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3615,Z7209,Z3615,Z3615⟩⟩,⟨⟨Z980,Z5234,Z980,Z980⟩,⟨Z1838,Z5674,Z1838,Z1838⟩,⟨Z2778,(R Z6574 u99 99),Z2778,Z2778⟩,⟨Z3861,(R Z7382 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4331,(R Z7660 u104 104),(R u1 Z101 1)⟩,⟨Z1232,(R Z5361 u20 20),Z1232,Z1232⟩,⟨Z2225,Z5992,Z2225,Z2225⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z6810 u104 104),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R Z4487 u106 106),(R (R Z7811 u64 64) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u93 Z1485 93),Z5464,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),Z6188,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3357,Z7055,Z3357,Z3357⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4671 u106 106),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1654 u92 92),Z5588,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2557 113),(R Z6420 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3656,Z7253,Z3656,Z3656⟩⟩,⟨⟨(R Z1036 u92 92),Z5256,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u109 Z1906 109),Z5711,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2831,(R Z6604 u104 104),Z2831,Z2831⟩,⟨Z3886,Z7506,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4368,(R Z7684 u64 64),(R u72 Z186 72)⟩,⟨Z1307,(R Z5384 u20 20),Z1307,Z1307⟩,⟨(R u12 Z2260 12),(R Z6026 u64 64),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3199,Z6863,Z3199,Z3199⟩⟩,⟨⟨(R u14 Z478 14),Z4519,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1501 29),Z5497,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2468 80),Z6222,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3460,(R Z7110 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5193 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1757,Z5612,Z1757,Z1757⟩,⟨(R u113 Z2614 113),(R Z6464 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3735,(R Z7311 u99 99),Z3735,Z3735⟩⟩,⟨⟨Z1108,Z5279,Z1108,Z1108⟩,⟨Z1947,Z5745,Z1947,Z1947⟩,⟨(R u113 Z2921 113),(R Z6652 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4216,(R (R Z7538 u64 64) u99 99),Z4216,Z4216⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35438 ok35438)
