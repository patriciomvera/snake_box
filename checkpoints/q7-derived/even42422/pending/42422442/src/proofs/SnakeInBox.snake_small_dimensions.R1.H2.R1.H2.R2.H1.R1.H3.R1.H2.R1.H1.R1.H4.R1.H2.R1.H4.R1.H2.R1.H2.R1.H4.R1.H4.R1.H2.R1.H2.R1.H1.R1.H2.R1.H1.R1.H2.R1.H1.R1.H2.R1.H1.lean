import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s37094 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 135805122822326) (lf 140753058881640) (lf 57349)) (node (lf 1400995) (lf 774708756574732316) (lf 101166076067876) (lf 1400995)) (node (lf 2056371) (lf 963865983540641816) (lf 2056371) (lf 2056371)) (node (lf 5973385241) (lf 123156980039726) (lf 5973385241) (lf 5973385241))) (node (node (lf 13355835527) (lf 3490065) (lf 8707610875103090622472) (lf 13355835527)) (node (lf 15637881001) (lf 918829992434565166) (lf 17181769832) (lf 15637881001)) (node (lf 125907840344261) (lf 8264925057125391384604) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038111) (lf 13690847308) (lf 14967038111) (lf 14967038111))) (node (node (lf 25840603750411) (lf 3195205) (lf 1153011673955860492) (lf 25840603750411)) (node (lf 7717953587) (lf 138549404860500) (lf 1153030368606601272) (lf 7717953587)) (node (lf 8560262142083443769540) (lf 8264961087021922041886) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274535) (lf 1130512367651176462) (lf 7047274535) (lf 7047274535))) (node (node (lf 118208171532435) (lf 3424627) (lf 9076770939857856561166) (lf 118208171532435)) (node (lf 135802102669463) (lf 1008901980485435408) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709085556937) (lf 1008898681950814248) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503516619794991923246) (lf 1130504672546062372) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 1204359) (lf 1024123) (lf 5534662808028219293704) (lf 1204359)) (node (lf 1368103) (lf 1134992876326379548) (lf 130853024677926) (lf 1368103)) (node (lf 12953559221) (lf 1008911876090232856) (lf 12953559221) (lf 12953559221)) (node (lf 778323) (lf 112162266251316) (lf 778323) (lf 778323))) (node (node (lf 79791760605864921497911300) (lf 3440925) (lf 7674737322161552801800) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 100066497511478) (lf 7231952429390097743908) (lf 59926403915789)) (node (lf 1035945575462789314) (lf 105563585773596) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1013431976714764496) (lf 16912449620) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9346855575561) (lf 3490125) (lf 82472901722126) (lf 9346855575561)) (node (lf 93089501971846011145191444) (lf 85763786211344) (lf 7969885260326791331908) (lf 93089501971846011145191444)) (node (lf 59928820162573) (lf 10603839518) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 1130531059751780372) (lf 15503777959) (lf 15503777959))) (node (node (lf 48929945346057) (lf 3539325) (lf 135249863294996) (lf 48929945346057)) (node (lf 31339772813337) (lf 112155823800336) (lf 31339772813337) (lf 31339772813337)) (node (lf 51132995510293) (lf 8264961094718503436332) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248919761) (lf 1130534359494672422) (lf 17248919761) (lf 17248919761)))) (node (node (node (lf 4630618117) (lf 9335178535360133824700) (lf 82472499068936) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 1008895937332641822) (lf 118760409858116) (lf 8486285992611741450374)) (node (lf 12953575607) (lf 123151745450008) (lf 12953575607) (lf 12953575607)) (node (lf 2056403) (lf 8265060179407863906358) (lf 2056403) (lf 2056403))) (node (node (lf 13624254603) (lf 3260711) (lf 9003074032256896827400) (lf 13624254603)) (node (lf 130303739076749) (lf 109964249645128) (lf 9076689887159191650340) (lf 130303739076749)) (node (lf 48933703852101) (lf 123155772080156) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892515) (lf 1130511267736879112) (lf 1892515) (lf 1892515))) (node (node (lf 14161191059) (lf 3539287) (lf 134149948997646) (lf 14161191059)) (node (lf 103915996881045) (lf 864776894657298448) (lf 7969930297422576746566) (lf 103915996881045)) (node (lf 130306960629957) (lf 8264925063722461151272) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 11141341222) (lf 16040943819) (lf 16040943819))) (node (node (lf 1269899) (lf 123158389325840) (lf 91269531746326) (lf 1269899)) (node (lf 4362543129) (lf 1008892084880637976) (lf 4362543129) (lf 4362543129)) (node (lf 119311441748167) (lf 1008900880974118956) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880243) (lf 1130522266879852612) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 130851011411976) (lf 1006706695)) (node (lf 11342766245) (lf 11275624488) (lf 127557308317776) (lf 11342766245)) (node (lf 17248559289) (lf 8264852999531353325596) (lf 17248559289) (lf 17248559289)) (node (lf 15101305037) (lf 12885540928) (lf 15101305037) (lf 15101305037))) (node (node (lf 112710479093899) (lf 3522869) (lf 114358605185036) (lf 112710479093899)) (node (lf 16040452239) (lf 1135019269370642508) (lf 8560226090190170095654) (lf 16040452239)) (node (lf 119311039013063) (lf 6715398556030482104350) (lf 119311039013063) (lf 119311039013063)) (node (lf 7852564517) (lf 1130511268005314572) (lf 7852564517) (lf 7852564517))) (node (node (lf 99516339626117) (lf 3195235) (lf 8560117990604973473806) (lf 99516339626117)) (node (lf 65424633258023) (lf 783718697226534928) (lf 9003056057440805912656) (lf 65424633258023)) (node (lf 61028197556239) (lf 864783493069537320) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127639757) (lf 16846094424) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1302559) (lf 112155286855704) (lf 9076536757075279380502) (lf 1302559)) (node (lf 516147) (lf 92364614205464) (lf 516147) (lf 516147)) (node (lf 9076798002144061571222) (lf 8265006131814288850990) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 134706416615604) (lf 1130531063778312272) (lf 134706416615604) (lf 134706416615604))))) (node (node (node (node (lf 155655) (lf 7986913337) (lf 140754334613612) (lf 155655)) (node (lf 55528894341157) (lf 819744752848519196) (lf 118758262374436) (lf 55528894341157)) (node (lf 9224227824150015983770) (lf 819754091852234776) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 5973286937) (lf 8264961099116549947444) (lf 5973286937) (lf 5973286937))) (node (node (lf 7305658333200028598407) (lf 3195157) (lf 7674674271766769500168) (lf 7305658333200028598407)) (node (lf 3154485291) (lf 11678277678) (lf 17181818990) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 810733700471226396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457348696) (lf 117661435084876) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 81604190059559036492267526) (lf 3342661) (lf 7674674273965792755724) (lf 81604190059559036492267526)) (node (lf 16308936883) (lf 688195) (lf 9002947957855609290808) (lf 16308936883)) (node (lf 8560262142083443769480) (lf 864777995511398430) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986798663) (lf 1130534357884059662) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782210711) (lf 3309943) (lf 7969669061156398088212) (lf 118209782210711)) (node (lf 135802505322663) (lf 98961281417232) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159329734856) (lf 11274977320) (lf 123159329734856) (lf 123159329734856)) (node (lf 16040960233) (lf 1130512369127571492) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 1335435) (lf 2056427) (lf 6789041405042750504968) (lf 1335435)) (node (lf 30239724199943) (lf 13087506460) (lf 107764488110136) (lf 30239724199943)) (node (lf 12685058205) (lf 1008916274136809496) (lf 12685058205) (lf 12685058205)) (node (lf 680011) (lf 1008905279020630068) (lf 680011) (lf 680011))) (node (node (lf 110512261111943) (lf 3359007) (lf 1153030365385375752) (lf 110512261111943)) (node (lf 11068532865973856059404) (lf 13087719478) (lf 8707691955289546227748) (lf 11068532865973856059404)) (node (lf 1035945575395639430) (lf 8265060165114212745244) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1153045214430691536) (lf 138553498501216) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1224988445433233416) (lf 3178833) (lf 7969669057857863204878) (lf 1224988445433233416)) (node (lf 101716973740197) (lf 95660598820880) (lf 8560226106682844512324) (lf 101716973740197)) (node (lf 100344827885064449117683724) (lf 117658348077086) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282128667113555558440) (lf 140754333892628) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 48932092846101) (lf 4496490512) (lf 7305649324896429572116) (lf 48932092846101)) (node (lf 4362543159) (lf 5637783568) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726248130400632852) (lf 9298023798844391161900) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105577) (lf 1130511270958104632) (lf 2105577) (lf 2105577)))) (node (node (node (lf 9463472261) (lf 17248821441) (lf 7969669054559328321544) (lf 9463472261)) (node (lf 31338833174565) (lf 13087522846) (lf 134153572876356) (lf 31338833174565)) (node (lf 12819292319) (lf 1135030259721961496) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956932425629850) (lf 12214501430) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7453250302387237781643) (lf 3375405) (lf 1153056753664835592) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 1135017068199903304) (lf 9076770951952484466724) (lf 34637770711055)) (node (lf 48933166948361) (lf 7527028273677414498334) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990851) (lf 1130531058946473992) (lf 1990851) (lf 1990851))) (node (node (lf 1220629) (lf 3473755) (lf 6789140487533087719438) (lf 1220629)) (node (lf 9002857885867424759972) (lf 1134992876326060048) (lf 8560262136579375169606) (lf 9002857885867424759972)) (node (lf 8707854109071898132676) (lf 7379508369780556333096) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 12349038648) (lf 1941613) (lf 1941613))) (node (node (lf 10478020865789331144716) (lf 1597456) (lf 127553416003606) (lf 10478020865789331144716)) (node (lf 106115288719529) (lf 774706000279355416) (lf 106115288719529) (lf 106115288719529)) (node (lf 122610110881943) (lf 117659287601196) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852679253) (lf 1130537660042870852) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1543626759) (lf 3211529) (lf 6125057697579801018376) (lf 1543626759)) (node (lf 12416524455) (lf 819749701120606252) (lf 135253889826896) (lf 12416524455)) (node (lf 614467) (lf 6641584557038233780252) (lf 614467) (lf 614467)) (node (lf 14832738461) (lf 117660629778496) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552835717) (lf 3359035) (lf 130851279847436) (lf 112711552835717)) (node (lf 12953444525) (lf 13086916686) (lf 8707836071577133973542) (lf 12953444525)) (node (lf 119310502125705) (lf 783713201815928862) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241477) (lf 1130531059214909452) (lf 15638241477) (lf 15638241477))) (node (node (lf 98966046916740) (lf 3211625) (lf 7969876223440722624526) (lf 98966046916740)) (node (lf 93694038668630720082395158) (lf 92364614205456) (lf 1153056758496673872) (lf 93694038668630720082395158)) (node (lf 44535523156041) (lf 7527172394363048755240) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906676909) (lf 16846274670) (lf 15906676909) (lf 15906676909))) (node (node (lf 10551960982613777399822) (lf 10939432984) (lf 7305739397988488773654) (lf 10551960982613777399822)) (node (lf 417835) (lf 783720896249823256) (lf 417835) (lf 417835)) (node (lf 1777753) (lf 918829986730311726) (lf 1777753) (lf 1777753)) (node (lf 7986896983) (lf 140751448268880) (lf 7986896983) (lf 7986896983))))) (node (node (node (node (lf 286739) (lf 7852597337) (lf 1130538762775740532) (lf 286739)) (node (lf 99517413531813) (lf 918820090991370268) (lf 135250937036836) (lf 99517413531813)) (node (lf 4362575901) (lf 1135006070465789976) (lf 4362575901) (lf 4362575901)) (node (lf 14564376776) (lf 8265006135112823734324) (lf 14564376776) (lf 14564376776))) (node (node (lf 40133315338247) (lf 3277079) (lf 9076626821371245559816) (lf 40133315338247)) (node (lf 15772000427) (lf 98966985883700) (lf 6789149506826970382372) (lf 15772000427)) (node (lf 47834058006599) (lf 98966515908636) (lf 47834058006599) (lf 47834058006599)) (node (lf 123710025179345) (lf 688206) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 96217938911371) (lf 3260743) (lf 8707800028486463782924) (lf 96217938911371)) (node (lf 8929043885775664726162) (lf 14362001475) (lf 9076770962947600744504) (lf 8929043885775664726162)) (node (lf 13758980235) (lf 109961766567966) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 10403086356) (lf 16577798375) (lf 16577798375))) (node (node (lf 963870386419851410) (lf 3187075) (lf 107762072190996) (lf 963870386419851410)) (node (lf 9076653869361651925158) (lf 1008906378532012048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309215443) (lf 138549740404776) (lf 16309215443) (lf 16309215443)) (node (lf 16040927441) (lf 1130537657895387172) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 7158066364012550996100) (lf 14020088513050138345532) (lf 8559928836122088685576) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 810737553727979550) (lf 127555697705016) (lf 88859811120685952352403462)) (node (lf 16980091037) (lf 963882476215304216) (lf 16980091037) (lf 16980091037)) (node (lf 1810635) (lf 9298167918430513791028) (lf 1810635) (lf 1810635))) (node (node (lf 900812293645844612) (lf 3490079) (lf 1153035862943596552) (lf 900812293645844612)) (node (lf 15906218155) (lf 1008911880586788928) (lf 1153022670682914852) (lf 15906218155)) (node (lf 57729259987013) (lf 963856087936253980) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892581) (lf 1130481580922486792) (lf 1892581) (lf 1892581))) (node (node (lf 1225023080250834952) (lf 3391829) (lf 101164599672846) (lf 1225023080250834952)) (node (lf 134702322573477) (lf 5234688016) (lf 8707836088069808390212) (lf 134702322573477)) (node (lf 114912724082829) (lf 7379472340983537303592) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638241449) (lf 1130504671606538262) (lf 15638241449) (lf 15638241449))) (node (node (lf 10330573028832560988168) (lf 107213926793232) (lf 9002839851673342902292) (lf 10330573028832560988168)) (node (lf 35737953542185) (lf 688144) (lf 35737953542185) (lf 35737953542185)) (node (lf 1761367) (lf 918828887621337132) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 1130531062167699512) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10000375941) (lf 3195139) (lf 91268592222216) (lf 10000375941)) (node (lf 57728185999399) (lf 819747502097350696) (lf 118760544075846) (lf 57728185999399)) (node (lf 1441187619047702584) (lf 6346391615862070296604) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389402717) (lf 109964048269376) (lf 8389402717) (lf 8389402717))) (node (node (lf 15944059559941) (lf 3506477) (lf 81373255860236) (lf 15944059559941)) (node (lf 11745452199) (lf 13423370312) (lf 7305739406784581795878) (lf 11745452199)) (node (lf 57729796874249) (lf 92369580261406) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726437) (lf 1130538755527983112) (lf 7315726437) (lf 7315726437))) (node (node (lf 46731190542357) (lf 3375457) (lf 8560027918612425900046) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 783713199668314128) (lf 9003056051943247773766) (lf 9002857885867424645268)) (node (lf 8707854107422429315212) (lf 9297969753449839362088) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 16845930564) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 85837127663780156267462668) (lf 89620801110040) (lf 135249997512726) (lf 85837127663780156267462668)) (node (lf 105565532897460) (lf 86867055984664) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116164807) (lf 810743596075876398) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389566517) (lf 1130522267014070342) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 4764917767) (lf 3195149) (lf 8560027915313891016712) (lf 4764917767)) (node (lf 128105521160359) (lf 94568939421740) (lf 130856380121176) (lf 128105521160359)) (node (lf 1663171) (lf 8264898035527627112476) (lf 1663171) (lf 1663171)) (node (lf 6510338135) (lf 112163608428616) (lf 6510338135) (lf 6510338135))) (node (node (lf 918828891447050372) (lf 3375425) (lf 6125057699778824273932) (lf 918828891447050372)) (node (lf 1581231) (lf 138549404860494) (lf 8560172056890246201400) (lf 1581231)) (node (lf 114912455598217) (lf 95668115193886) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 1130538755796418572) (lf 15906676901) (lf 15906676901))) (node (node (lf 30238650343447) (lf 3178861) (lf 7969930266636251168782) (lf 30238650343447)) (node (lf 101717107957927) (lf 810742494416699408) (lf 1153056759033544792) (lf 101717107957927)) (node (lf 44535523123217) (lf 9298059825442386935848) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127590605) (lf 16510050422) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 999903581552459926) (lf 138549404860440) (lf 9076626829067826954262) (lf 999903581552459926)) (node (lf 1548459) (lf 963864884028997656) (lf 1548459) (lf 1548459)) (node (lf 48934106603545) (lf 963865983540903982) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986667575) (lf 1130534362850115672) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1204357) (lf 1693418338862694456) (lf 6789032397843495747592) (lf 1204357)) (node (lf 8412526040113757855906) (lf 89620667334684) (lf 108862791794726) (lf 8412526040113757855906)) (node (lf 8389107765) (lf 1008906378532012056) (lf 8389107765) (lf 8389107765)) (node (lf 761939) (lf 900818887158333492) (lf 761939) (lf 761939))) (node (node (lf 40134926016521) (lf 3473689) (lf 7969876220142187741192) (lf 40134926016521)) (node (lf 1417261) (lf 1135006073083625524) (lf 8560036937906308562980) (lf 1417261)) (node (lf 98531217821735768159698950) (lf 864776895597117468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 141302345474265) (lf 1135024762163740756) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 95667109314694) (lf 3457353) (lf 1153049057351761932) (lf 95667109314694)) (node (lf 31339638464533) (lf 15033983072) (lf 9003083065844430651448) (lf 31339638464533)) (node (lf 44535388921869) (lf 112160789856286) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911047) (lf 1130494775867523092) (lf 16040911047) (lf 16040911047))) (node (node (lf 13745439023113) (lf 3416479) (lf 127553281785876) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 12885426192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 46734814781461) (lf 95669054717996) (lf 46734814781461) (lf 46734814781461)) (node (lf 1958097) (lf 1130512369261789222) (lf 1958097) (lf 1958097)))) (node (node (node (lf 2483101701) (lf 9445872513900345131228) (lf 6789068426640514777096) (lf 2483101701)) (node (lf 100617059360903) (lf 918823944785068062) (lf 135252279214136) (lf 100617059360903)) (node (lf 4362592287) (lf 117653516173336) (lf 4362592287) (lf 4362592287)) (node (lf 1827019) (lf 8265006136212335362102) (lf 1827019) (lf 1827019))) (node (node (lf 1138699) (lf 3227941) (lf 8707908112678497615880) (lf 1138699)) (node (lf 15906218149) (lf 13087801408) (lf 9076680879959936892964) (lf 15906218149)) (node (lf 44535120453641) (lf 10469670940) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876131) (lf 16845438984) (lf 1876131) (lf 1876131))) (node (node (lf 5570207763) (lf 3359063) (lf 118756785979406) (lf 5570207763)) (node (lf 134702859493557) (lf 711654505045000208) (lf 1153049061109858372) (lf 134702859493557)) (node (lf 121510062301381) (lf 6715398561528040243240) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449960491) (lf 1130537656955863062) (lf 7449960491) (lf 7449960491))) (node (node (lf 221203) (lf 112163272884240) (lf 8707836061681529323540) (lf 221203)) (node (lf 3825639465) (lf 756690501989793816) (lf 3825639465) (lf 3825639465)) (node (lf 65426915254295) (lf 94563637772332) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896691) (lf 1130538758749208632) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221666949) (lf 3293443) (lf 114358336749576) (lf 13221666949)) (node (lf 57727112224777) (lf 92369916117032) (lf 134153707094086) (lf 57727112224777)) (node (lf 175926223028280) (lf 7526983236581629083676) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241820701) (lf 9298077853035035983936) (lf 6241820701) (lf 6241820701))) (node (node (lf 42334217805837) (lf 3506479) (lf 91268860657676) (lf 42334217805837)) (node (lf 11745419407) (lf 112155823800355) (lf 8707691956389057855526) (lf 11745419407)) (node (lf 114912455614661) (lf 774706002561171486) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852630117) (lf 10403020812) (lf 7852630117) (lf 7852630117))) (node (node (lf 46732801187861) (lf 3490145) (lf 8560036925811680657422) (lf 46732801187861)) (node (lf 31339772698647) (lf 86867055984656) (lf 8560262142076933308496) (lf 31339772698647)) (node (lf 44535523106831) (lf 8264961092519480180776) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429788191944442740780) (lf 13959913552) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 990878240020267148) (lf 100066497314840) (lf 7231862349700968775702) (lf 990878240020267148)) (node (lf 516157) (lf 810740295393411096) (lf 516157) (lf 516157)) (node (lf 135804653068439) (lf 819750795330633774) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664461493) (lf 1130537660177088582) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11208302727) (lf 3375377) (lf 7305658325498614562824) (lf 11208302727)) (node (lf 101716168319113) (lf 13087637548) (lf 129757942218856) (lf 101716168319113)) (node (lf 97926681115943860034904130) (lf 7895981168451274506268) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6376054815) (lf 117661166649416) (lf 6376054815) (lf 6376054815))) (node (node (lf 25839664226315) (lf 3506497) (lf 7969732107153134878732) (lf 25839664226315)) (node (lf 1581225) (lf 1597518) (lf 7674737348549831868472) (lf 1581225)) (node (lf 128107668971721) (lf 8264952079822667284510) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 738668406630473742) (lf 1892455) (lf 1892455))) (node (node (lf 84023517546408279848181778) (lf 3162479) (lf 1153035863346249742) (lf 84023517546408279848181778)) (node (lf 105015777091735) (lf 11543085072) (lf 1153056760107286632) (lf 105015777091735)) (node (lf 53331750395921) (lf 7896125290236420390952) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 2097307) (lf 1957999) (lf 1957999))) (node (node (lf 319523) (lf 548888) (lf 8707836062781040951318) (lf 319523)) (node (lf 1564843) (lf 864786790262095896) (lf 1564843) (lf 1564843)) (node (lf 5973401625) (lf 1008901980485746734) (lf 5973401625) (lf 5973401625)) (node (lf 135805928259798) (lf 1130533264412213352) (lf 135805928259798) (lf 135805928259798)))))) (node (node (node (node (node (lf 90117) (lf 1112522164304265398) (lf 140754334580840) (lf 90117)) (node (lf 1466531) (lf 878296495806578716) (lf 107763145932836) (lf 1466531)) (node (lf 1400987) (lf 1008901980485435416) (lf 1400987) (lf 1400987)) (node (lf 6510288969) (lf 138550143057966) (lf 6510288969) (lf 6510288969))) (node (node (lf 11208417415) (lf 3522833) (lf 1153012773199069192) (lf 11208417415)) (node (lf 15637749897) (lf 95668451000366) (lf 135255768875116) (lf 15637749897)) (node (lf 112713432342661) (lf 95667980976156) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 1008918473160163404) (lf 1843297) (lf 1843297))) (node (node (lf 43432789794827) (lf 3227973) (lf 7674593209172499939340) (lf 43432789794827)) (node (lf 92487031301390908245950482) (lf 138546787287107) (lf 8560226100085774745656) (lf 92487031301390908245950482)) (node (lf 7969930299079227113608) (lf 100066161770526) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986864231) (lf 1130517865209397262) (lf 7986864231) (lf 7986864231))) (node (node (lf 118209782145171) (lf 3539315) (lf 9076842997451894620174) (lf 118209782145171)) (node (lf 100617327796375) (lf 1135002771930857488) (lf 100617327796375) (lf 100617327796375)) (node (lf 14027432137) (lf 11274928168) (lf 14027432137) (lf 14027432137)) (node (lf 16040943791) (lf 891802890870751259) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1335431) (lf 1007731) (lf 78074452492296) (lf 1335431)) (node (lf 30239724216359) (lf 1135014318951071772) (lf 134151559610406) (lf 30239724216359)) (node (lf 12953559197) (lf 1135012667535654936) (lf 12953559197) (lf 12953559197)) (node (lf 778315) (lf 963869282075787316) (lf 778315) (lf 778315))) (node (node (lf 79791760605869319544422404) (lf 3473693) (lf 7969885227341442498568) (lf 79791760605869319544422404)) (node (lf 11068316684945203691532) (lf 1008906383028650038) (lf 7305739405685070168100) (lf 11068316684945203691532)) (node (lf 963880284776317062) (lf 109961632350236) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1153045214564942040) (lf 9298167937122211463254) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 44531361898509) (lf 3359055) (lf 6051207674188580175886) (lf 44531361898509)) (node (lf 93091568025198314593337380) (lf 86863432056848) (lf 8560181070686570725444) (lf 93091568025198314593337380)) (node (lf 59928551661581) (lf 963857187447930910) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 1130533258775068692) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 48932092846103) (lf 3383707) (lf 17181081620) (lf 48932092846103)) (node (lf 3825655861) (lf 1008918473160097808) (lf 3825655861) (lf 3825655861)) (node (lf 64327135043605) (lf 100067101294636) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105581) (lf 1130537658029604902) (lf 2105581) (lf 2105581)))) (node (node (node (lf 2483200005) (lf 17249050849) (lf 6124994647185017716744) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 10603487262) (lf 127556503011396) (lf 8486322021408760414342)) (node (lf 12953575599) (lf 138546787287064) (lf 12953575599) (lf 12953575599)) (node (lf 1728667) (lf 112162400469046) (lf 1728667) (lf 1728667))) (node (node (lf 11476787339) (lf 3309863) (lf 1153051256106614792) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 109962102210632) (lf 8560262117887677497380) (lf 8707709974640019669132)) (node (lf 57729796874309) (lf 138548935098396) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990891) (lf 1130512367248523272) (lf 1990891) (lf 1990891))) (node (node (lf 12013723795) (lf 3359067) (lf 135249460641806) (lf 12013723795)) (node (lf 134702859460773) (lf 85767141687312) (lf 8560226107782356140102) (lf 134702859460773)) (node (lf 121509793800333) (lf 95668786282536) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 16845684774) (lf 16040943787) (lf 16040943787))) (node (node (lf 1286173) (lf 138551552344080) (lf 101165136543766) (lf 1286173)) (node (lf 3825541145) (lf 1134992876326060056) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415315) (lf 1135001672419541036) (lf 135804250415315) (lf 135804250415315)) (node (lf 9224480056519836713138) (lf 1130531062973005892) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 134149546344456) (lf 1543577607)) (node (lf 101716168335525) (lf 13087604776) (lf 129756331606096) (lf 101716168335525)) (node (lf 1153027620231151800) (lf 9297870667660967264284) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16980386013) (lf 1008911876090396736) (lf 16980386013) (lf 16980386013))) (node (node (lf 112711552835723) (lf 3359031) (lf 118756651761676) (lf 112711552835723)) (node (lf 96218744414351) (lf 13691543628) (lf 8707800042780114944038) (lf 96218744414351)) (node (lf 128107132035271) (lf 7084333437505344225310) (lf 128107132035271) (lf 128107132035271)) (node (lf 6778560549) (lf 1130512367516958732) (lf 6778560549) (lf 6778560549))) (node (node (lf 810733704834072708) (lf 3309923) (lf 8781478919489890746382) (lf 810733704834072708)) (node (lf 65424633258007) (lf 864783491727163408) (lf 1153049061915164752) (lf 65424633258007)) (node (lf 61028197523471) (lf 8265006128515753967656) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307900154029) (lf 16846225512) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10551816850382935736334) (lf 112163272884248) (lf 6789149499130388987926) (lf 10551816850382935736334)) (node (lf 516139) (lf 1008898681950502936) (lf 516139) (lf 516139)) (node (lf 9076770979996205891734) (lf 105564793733166) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041812513980596) (lf 1130534362313244752) (lf 1135041812513980596) (lf 1135041812513980596))))) (node (node (node (node (lf 286727) (lf 7986815065) (lf 1130537662861443182) (lf 286727)) (node (lf 88255274378863047984037892) (lf 900805692213452828) (lf 127554355527716) (lf 88255274378863047984037892)) (node (lf 1548349) (lf 864790088797028376) (lf 1548349) (lf 1548349)) (node (lf 123709622509769) (lf 100067638165556) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 1122313) (lf 3277077) (lf 7969822176946659196936) (lf 1122313)) (node (lf 7181017131) (lf 819754099167117364) (lf 135256305746036) (lf 7181017131)) (node (lf 1026930679425286276) (lf 7896017197248293535772) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1585320401457348688) (lf 123158993305676) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 81605370651179753903570950) (lf 3162439) (lf 8707691942095406694412) (lf 81605370651179753903570950)) (node (lf 12282388627) (lf 1597524) (lf 9076734934150581715000) (lf 12282388627)) (node (lf 8560262142083443753096) (lf 8265006123018195828766) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986798631) (lf 1130537656418992142) (lf 7986798631) (lf 7986798631))) (node (node (lf 118209782145159) (lf 3424633) (lf 1153003977911222292) (lf 118209782145159)) (node (lf 135802505322647) (lf 98961684070416) (lf 135802505322647) (lf 135802505322647)) (node (lf 5839167571) (lf 117659019165736) (lf 5839167571) (lf 5839167571)) (node (lf 17248936173) (lf 1130531060825522212) (lf 17248936173) (lf 17248936173)))) (node (node (node (lf 1597579) (lf 2072701) (lf 7231763262812585050120) (lf 1597579)) (node (lf 88859811120685952419553314) (lf 756694358199435294) (lf 108863999754296) (lf 88859811120685952419553314)) (node (lf 16980091061) (lf 13422362648) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608356753915930) (lf 1135006070466052148) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110512261111941) (lf 3408159) (lf 7969930263337716285448) (lf 110512261111941)) (node (lf 11068532865973856010252) (lf 105564055650368) (lf 8781478931584518651940) (lf 11068532865973856010252)) (node (lf 1646665) (lf 9298077833243826683932) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 137997836312584) (lf 843877) (lf 843877))) (node (node (lf 10035389073414974177288) (lf 3211601) (lf 8559964868217642598414) (lf 10035389073414974177288)) (node (lf 101716973740181) (lf 98959536357392) (lf 8707800059272789360708) (lf 101716973740181)) (node (lf 100344827939109294114947084) (lf 9298167906335885885470) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257865) (lf 10403102742) (lf 15638257865) (lf 15638257865))) (node (node (lf 48932092846089) (lf 13086425104) (lf 7969732111551181389844) (lf 48932092846089)) (node (lf 31339772715033) (lf 138546787237904) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762974708232082422267924) (lf 105564659515436) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1908945) (lf 1130512370469748792) (lf 1908945) (lf 1908945)))) (node (node (node (lf 10000343173) (lf 141304157438144) (lf 8707538817509052563464) (lf 10000343173)) (node (lf 22542605918217) (lf 774711505823563816) (lf 135253084520516) (lf 22542605918217)) (node (lf 12819226783) (lf 15033171992) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 9298167919530025418806) (lf 1810525) (lf 1810525))) (node (node (lf 1155085) (lf 3391789) (lf 78074720927756) (lf 1155085)) (node (lf 61026049777679) (lf 1135017065582231619) (lf 8707908128071660404772) (lf 61026049777679)) (node (lf 57729259970569) (lf 756691604051656734) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 1130533257969762312) (lf 1990819) (lf 1990819))) (node (node (lf 15944596496403) (lf 3490139) (lf 7231862345302922264590) (lf 15944596496403)) (node (lf 9002857885867424759956) (lf 10469212176) (lf 8781623065464292442182) (lf 9002857885867424759956)) (node (lf 8117504253868195217548) (lf 7527082322370501181480) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478765) (lf 16845832248) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10478164980977407000588) (lf 89620666875928) (lf 129752439291926) (lf 10478164980977407000588)) (node (lf 106115288703145) (lf 783713199668314136) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804250415303) (lf 9298167914032467279916) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329415253) (lf 1130538759554515012) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 2617368583) (lf 3260681) (lf 6789140484234552836104) (lf 2617368583)) (node (lf 11342766217) (lf 900827139401121836) (lf 17181573200) (lf 11342766217)) (node (lf 680003) (lf 7084306414808068325404) (lf 680003) (lf 680003)) (node (lf 16980353181) (lf 9298167925027583557696) (lf 16980353181) (lf 16980353181))) (node (node (lf 112711552966797) (lf 3391803) (lf 134149814779916) (lf 112711552966797)) (node (lf 1433773) (lf 117653516173379) (lf 8707908129171172032550) (lf 1433773)) (node (lf 128106595147913) (lf 783713202218582046) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 1130533258238197772) (lf 15638241445) (lf 15638241445))) (node (node (lf 810733704834072708) (lf 3228009) (lf 1153029266276384782) (lf 810733704834072708)) (node (lf 93696104730989123407855638) (lf 1134999473395925008) (lf 8707908156658962727000) (lf 93696104730989123407855638)) (node (lf 53331750412365) (lf 900812289685913640) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484301) (lf 16375832692) (lf 16980484301) (lf 16980484301))) (node (node (lf 86441664369572064459407374) (lf 5637693464) (lf 7674674279463350894614) (lf 86441664369572064459407374)) (node (lf 94905178124558540946620442) (lf 900814488306286616) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287348821) (lf 8265060175009817395246) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986896951) (lf 140754334384208) (lf 7986896951) (lf 7986896951))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7852597305) (lf 140754334679156) (lf 77978150488493595035746308)) (node (lf 95119098552453) (lf 918841536836894748) (lf 17181212708) (lf 95119098552453)) (node (lf 8389140541) (lf 12080021528) (lf 8389140541) (lf 8389140541)) (node (lf 123159866687688) (lf 9298023803242437673012) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 13745036271621) (lf 3375385) (lf 1153022668803866632) (lf 13745036271621)) (node (lf 11745452171) (lf 98966985932852) (lf 7231871364596804927524) (lf 11745452171)) (node (lf 98530627489893313900199942) (lf 8264961085922410414108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345490649) (lf 14362001486) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 96217938911367) (lf 3293511) (lf 1153035863212032012) (lf 96217938911367)) (node (lf 1482805) (lf 14362894422) (lf 1153040264211398712) (lf 1482805)) (node (lf 1053954476615417994) (lf 918821190637289502) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257863) (lf 9933119508) (lf 15638257863) (lf 15638257863))) (node (node (lf 963870385950048390) (lf 3219847) (lf 108861583835156) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 12214255632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134419) (lf 7527055302971760164908) (lf 14430134419) (lf 14430134419)) (node (lf 1958121) (lf 1130538757407031332) (lf 1958121) (lf 1958121)))) (node (node (node (lf 1089541) (lf 114852565098911132447113276) (lf 1152999579059339272) (lf 1089541)) (node (lf 100617059377319) (lf 819744752982736926) (lf 129754720993336) (lf 100617059377319)) (node (lf 1564735) (lf 1008918473160097816) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 123157382692916) (lf 2056413) (lf 2056413))) (node (node (lf 900812293645844612) (lf 3522847) (lf 8560262102494514708488) (lf 900812293645844612)) (node (lf 95119232770189) (lf 12885426211) (lf 7305793448880598712356) (lf 95119232770189)) (node (lf 40136939708425) (lf 10469621788) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 1130484879457419272) (lf 1925349) (lf 1925349))) (node (node (lf 1204243) (lf 3424597) (lf 107761669537806) (lf 1204243)) (node (lf 134702322573461) (lf 5637341200) (lf 8781623064364780814404) (lf 134702322573461)) (node (lf 130305886871749) (lf 7527046293573482151976) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638012073) (lf 1130512368188047382) (lf 15638012073) (lf 15638012073))) (node (node (lf 10330573028832560971784) (lf 107215269134352) (lf 1153022669609173012) (lf 10330573028832560971784)) (node (lf 35737953542169) (lf 14362001424) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106587207) (lf 8265060173910305767468) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986913395) (lf 1130533261190987832) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 101164197019656) (lf 11074117765)) (node (lf 57727112241161) (lf 864783498371137576) (lf 127556637229126) (lf 57727112241161)) (node (lf 1441187619047702584) (lf 6641539521041959993372) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321693) (lf 918839882334961728) (lf 6510321693) (lf 6510321693))) (node (node (lf 24740957921293) (lf 3359023) (lf 6051198665889813790732) (lf 24740957921293)) (node (lf 11745452175) (lf 112155421147171) (lf 7674674288259443916838) (lf 11745452175)) (node (lf 57730333745161) (lf 6420241643651337650206) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852597349) (lf 140747891343368) (lf 7852597349) (lf 7852597349))) (node (node (lf 46730922074117) (lf 3408225) (lf 8781388847497343172622) (lf 46730922074117)) (node (lf 1499191) (lf 819741997224149008) (lf 1153049061244076102) (lf 1499191)) (node (lf 8707854109071898083468) (lf 7084369471799921393704) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429788191944845590604) (lf 13288824902) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 103914386137229) (lf 94568939094040) (lf 17181098006) (lf 103914386137229)) (node (lf 101717040857256) (lf 963857187447488536) (lf 101717040857256) (lf 101717040857256)) (node (lf 118211661586583) (lf 8264952088618760306734) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852433461) (lf 1130531063107223622) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4765048839) (lf 3244301) (lf 8707601867903835865096) (lf 4765048839)) (node (lf 12416524453) (lf 1008900885470511148) (lf 134154915053656) (lf 12416524453)) (node (lf 1728707) (lf 92369446043676) (lf 1728707) (lf 1728707)) (node (lf 6510338127) (lf 13422411848) (lf 6510338127) (lf 6510338127))) (node (node (lf 918828892453707914) (lf 3408193) (lf 6789140486433576091660) (lf 918828892453707914)) (node (lf 12953428137) (lf 138551552344142) (lf 8707746009480191049784) (lf 12953428137)) (node (lf 128107668906181) (lf 810734799580200990) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 140754333827084) (lf 16443547845) (lf 16443547845))) (node (node (lf 47830836387863) (lf 3195245) (lf 8560226076996030562318) (lf 47830836387863)) (node (lf 101717107957911) (lf 94563234840592) (lf 9003074085033454960744) (lf 101717107957911)) (node (lf 53331750412305) (lf 109962437656616) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307497500845) (lf 16509788278) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 999903581552459918) (lf 138546787147800) (lf 1153022669743390742) (lf 999903581552459918)) (node (lf 1548443) (lf 1008900880973791256) (lf 1548443) (lf 1548443)) (node (lf 6510288983) (lf 1008901980485697582) (lf 6510288983) (lf 6510288983)) (node (lf 13798700558169410289718) (lf 1130537661385048152) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1335429) (lf 1693418338057388088) (lf 7674476113383164837896) (lf 1335429)) (node (lf 8412490009117514285188) (lf 85767544659996) (lf 114360350015526) (lf 8412490009117514285188)) (node (lf 4094009373) (lf 12214255640) (lf 4094009373) (lf 4094009373)) (node (lf 761931) (lf 109963242962996) (lf 761931) (lf 761931))) (node (node (lf 40134926082057) (lf 3490073) (lf 8560172030501967134728) (lf 40134926082057)) (node (lf 24741897609229) (lf 12080930868) (lf 8707610890496253411364) (lf 24741897609229)) (node (lf 127008023060679) (lf 864776895999770652) (lf 127008023060679) (lf 127008023060679)) (node (lf 141302345474257) (lf 14362001492) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95668115988618) (lf 3391821) (lf 1153052355886694412) (lf 95668115988618)) (node (lf 64325255864357) (lf 16912769148) (lf 1153055657374416952) (lf 64325255864357)) (node (lf 59928551710789) (lf 86867056377886) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911015) (lf 1130504671472320532) (lf 16040911015) (lf 16040911015))) (node (node (lf 31337759301653) (lf 3441021) (lf 129752305074196) (lf 31337759301653)) (node (lf 1515577) (lf 109956397858832) (lf 1515577) (lf 1515577)) (node (lf 64327403610181) (lf 810742496564248620) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248919785) (lf 1130522264866586662) (lf 17248919785) (lf 17248919785)))) (node (node (node (lf 4630585349) (lf 9445872513900345131196) (lf 7969660047360073564168) (lf 4630585349)) (node (lf 127005875364007) (lf 89620801503262) (lf 17181376568) (lf 127005875364007)) (node (lf 4228309039) (lf 138546787237912) (lf 4228309039) (lf 4228309039)) (node (lf 2056415) (lf 105565330604086) (lf 2056415) (lf 2056415))) (node (node (lf 1006739467) (lf 3309861) (lf 8781695088973470040072) (lf 1006739467)) (node (lf 12684992653) (lf 918844280247222339) (lf 7969885242734605287460) (lf 12684992653)) (node (lf 57730333745223) (lf 8265105201110486532124) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925351) (lf 1130493675550572552) (lf 1925351) (lf 1925351))) (node (node (lf 82814444134824463330082835) (lf 3408215) (lf 127552879132686) (lf 82814444134824463330082835)) (node (lf 101716973625493) (lf 756690501989793808) (lf 1153051260133146692) (lf 101716973625493)) (node (lf 130306155323589) (lf 7084333443002902364200) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 1130538756467507222) (lf 16040960235) (lf 16040960235))) (node (node (lf 1286299) (lf 13086867472) (lf 8707908119275567382548) (lf 1286299)) (node (lf 3825639449) (lf 774704900767711256) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 963864884029276204) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 140754334187576) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13221798021) (lf 3326211) (lf 118756383326216) (lf 13221798021)) (node (lf 57728185999369) (lf 1008898686447255592) (lf 135253218738246) (lf 57728185999369)) (node (lf 175926223011896) (lf 711654508266242076) (lf 175926223011896) (lf 175926223011896)) (node (lf 8389369933) (lf 112163071557696) (lf 8389369933) (lf 8389369933))) (node (node (lf 81000833945388945089052676) (lf 3162419) (lf 101164465455116) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 112155823800387) (lf 1153022670817132582) (lf 16040452263)) (node (lf 119310502125765) (lf 8264916051025648255006) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693637) (lf 16845471756) (lf 7315693637) (lf 7315693637))) (node (node (lf 83417800140907063963435012) (lf 3514795) (lf 7305739393590442262542) (lf 83417800140907063963435012)) (node (lf 65424767508519) (lf 1134993975837704208) (lf 8707836094666878156880) (lf 65424767508519)) (node (lf 52232238784527) (lf 100066832859176) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980484331) (lf 16846028880) (lf 16980484331) (lf 16980484331))) (node (node (lf 990895282651873428) (lf 105564055535640) (lf 7305649325995941199894) (lf 990895282651873428)) (node (lf 499755) (lf 819747494782369816) (lf 499755) (lf 499755)) (node (lf 135804116066455) (lf 100067235512366) (lf 135804116066455) (lf 135804116066455)) (node (lf 138554908754148) (lf 1130538759688732742) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 13355786375) (lf 3408145) (lf 7674593206973476683784) (lf 13355786375)) (node (lf 128105521160357) (lf 810743601377476654) (lf 130857453863016) (lf 128105521160357)) (node (lf 97926681079912863791333380) (lf 8264916049926136627228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6375989279) (lf 123158724870216) (lf 6375989279) (lf 6375989279))) (node (node (lf 25840603766799) (lf 3522881) (lf 8560027917512914272268) (lf 25840603766799)) (node (lf 105564794618024) (lf 117658683621460) (lf 8560181064089500958776) (lf 105564794618024)) (node (lf 119311039013001) (lf 9297969747952281223198) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944167) (lf 738668412469018638) (lf 7449944167) (lf 7449944167))) (node (node (lf 84023517546404981246148614) (lf 3285391) (lf 8560262105793049591822) (lf 84023517546404981246148614)) (node (lf 135802505339063) (lf 819750793317302288) (lf 1153056760912593012) (lf 135802505339063)) (node (lf 53331750363153) (lf 8265060171711282511912) (lf 53331750363153) (lf 53331750363153)) (node (lf 61030076637231) (lf 2097275) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 417827) (lf 1597464) (lf 8707908120375079010326) (lf 417827)) (node (lf 2056383) (lf 918829986595848216) (lf 2056383) (lf 2056383)) (node (lf 6510288981) (lf 11677630510) (lf 6510288981) (lf 6510288981)) (node (lf 135805928259766) (lf 1130534363923857512) (lf 135805928259766) (lf 135805928259766)))))) (node (node (node (node (node (lf 155653) (lf 7986913385) (lf 1130534364192292972) (lf 155653)) (node (lf 1351717) (lf 783715955829489692) (lf 108862657576996) (lf 1351717)) (node (lf 2056363) (lf 1135002771930857496) (lf 2056363) (lf 2056363)) (node (lf 53332287234073) (lf 7084369478396991160372) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 13355901063) (lf 3490067) (lf 7231952413996934955016) (lf 13355901063)) (node (lf 8560118005452542083208) (lf 107214061289518) (lf 17181802604) (lf 8560118005452542083208)) (node (lf 1026932878649893058) (lf 7527082315773431414812) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 12986944728738600517712) (lf 1135019264605585484) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 43432789794823) (lf 3260741) (lf 1153012773467504652) (lf 43432789794823)) (node (lf 12282405043) (lf 138551552344148) (lf 8707800052675719594040) (lf 12282405043)) (node (lf 8560226109437932765320) (lf 7527136360068471586846) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927751) (lf 1130531059349127182) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615985488007) (lf 3162487) (lf 82473304375316) (lf 100615985488007)) (node (lf 135801968418983) (lf 11677319184) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101206733) (lf 1008898681950863400) (lf 15101206733) (lf 15101206733)) (node (lf 16040911023) (lf 891802896575283236) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1597575) (lf 2072827) (lf 6051171642093026263048) (lf 1597575)) (node (lf 25841275035655) (lf 10940022812) (lf 135251071254566) (lf 25841275035655)) (node (lf 16980123837) (lf 12885426200) (lf 16980123837) (lf 16980123837)) (node (lf 1007711) (lf 1008905279020580916) (lf 1007711) (lf 1007711))) (node (node (lf 79791760605869320014209030) (lf 3490077) (lf 8560181037701221892104) (lf 79791760605869320014209030)) (node (lf 11068532865973856059428) (lf 12215148598) (lf 7969822192339821985828) (lf 11068532865973856059428)) (node (lf 1035937878814244998) (lf 918820091125661724) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1153045214564942032) (lf 123159664394326) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 44531361898505) (lf 3408207) (lf 6789077437138304417806) (lf 44531361898505)) (node (lf 93091568025198314593337364) (lf 92361661284368) (lf 1153030369411907652) (lf 93091568025198314593337364)) (node (lf 100344827939109294114947140) (lf 1134993975838146590) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 1130537656821645332) (lf 1908841) (lf 1908841))) (node (node (lf 31337759285257) (lf 2349006864) (lf 6125057704176870785044) (lf 31337759285257)) (node (lf 35737953558569) (lf 1135019264605519888) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974726248130400632900) (lf 7527136367765052981292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1941713) (lf 1130538757541249062) (lf 1941713) (lf 1941713)))) (node (node (node (lf 4630683653) (lf 17249050817) (lf 6789077433839769534472) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 10940039198) (lf 129755526299716) (lf 8486322024707295297670)) (node (lf 12953575583) (lf 688152) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 1008906378532208694) (lf 2056395) (lf 2056395))) (node (node (lf 13624270987) (lf 3326247) (lf 1153052355618258952) (lf 13624270987)) (node (lf 1433647) (lf 109956800512067) (lf 8707836070477622345764) (lf 1433647)) (node (lf 44535120437257) (lf 6420223629252828135454) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925315) (lf 1130517864806744072) (lf 1925315) (lf 1925315))) (node (node (lf 14161207443) (lf 3391835) (lf 17181032462) (lf 14161207443)) (node (lf 134702322458773) (lf 85767544340496) (lf 8707800060372300988486) (lf 134702322458773)) (node (lf 130305886822541) (lf 6715425583125804515368) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772246187) (lf 12348489755) (lf 15772246187) (lf 15772246187))) (node (node (lf 33537050976269) (lf 1335312) (lf 108861718052886) (lf 33537050976269)) (node (lf 106115288719541) (lf 10469212184) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441748119) (lf 11543412780) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 1130533261996294212) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 135249057988616) (lf 2617319431)) (node (lf 92919941079177) (lf 783720904101576748) (lf 130855843250256) (lf 92919941079177)) (node (lf 565315) (lf 86871887822876) (lf 565315) (lf 565315)) (node (lf 15101304989) (lf 1135012667535818816) (lf 15101304989) (lf 15101304989))) (node (node (lf 95118293049477) (lf 3408183) (lf 127552744914956) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 13690830915) (lf 1153035864956862502) (lf 8781505959233624260750)) (node (lf 114912455614601) (lf 7379481342685233922078) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906709733) (lf 972862741059141644) (lf 15906709733) (lf 15906709733))) (node (node (lf 85771907383428) (lf 3342691) (lf 9002839848374808018958) (lf 85771907383428)) (node (lf 65425170161703) (lf 900812289282998288) (lf 1153051260938453072) (lf 65425170161703)) (node (lf 100948774286038799349235726) (lf 9298023796645367906344) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484325) (lf 15838961772) (lf 16980484325) (lf 16980484325))) (node (node (lf 10551960965571011592206) (lf 10939383832) (lf 7305658333195195957270) (lf 10551960965571011592206)) (node (lf 516123) (lf 1134999473395925016) (lf 516123) (lf 516123)) (node (lf 9076798002144061472918) (lf 900815588220796974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 138554908639412) (lf 1130537660848177232) (lf 138554908639412) (lf 138554908639412))))) (node (node (node (node (lf 548871) (lf 7986815033) (lf 1130538762373087342) (lf 548871)) (node (lf 88255274414891845003001860) (lf 900827138327379996) (lf 129753378816036) (lf 88255274414891845003001860)) (node (lf 4362575925) (lf 900818886352863256) (lf 4362575925) (lf 4362575925)) (node (lf 123159866687688) (lf 7527136372163099492404) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 13745036271623) (lf 3162391) (lf 8560117987306438590472) (lf 13745036271623)) (node (lf 11745468587) (lf 864790095440904244) (lf 17181868148) (lf 11745468587)) (node (lf 1026932878448541828) (lf 8264952078723155656732) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1585320401457315920) (lf 138552156323916) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81605370723237347941498886) (lf 3211591) (lf 1153022669072302092) (lf 81605370723237347941498886)) (node (lf 16308953267) (lf 1135024764781297750) (lf 1153035866164822072) (lf 16308953267)) (node (lf 5302231115) (lf 9298023791147809767454) (lf 5302231115) (lf 5302231115)) (node (lf 6912794663) (lf 1130538755930636302) (lf 6912794663) (lf 6912794663))) (node (node (lf 819742003734659206) (lf 3449251) (lf 90169885884436) (lf 819742003734659206)) (node (lf 135801968320663) (lf 1135006070465789968) (lf 135801968320663) (lf 135801968320663)) (node (lf 7718215763) (lf 9298167911833444024360) (lf 7718215763) (lf 7718215763)) (node (lf 1958125) (lf 1130533259848810532) (lf 1958125) (lf 1958125)))) (node (node (node (lf 1335443) (lf 14020088513050675347548) (lf 7305550239107557474312) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 774708756708950046) (lf 114361557975096) (lf 88859811084653856798556166)) (node (lf 12684992669) (lf 112155421147160) (lf 12684992669) (lf 12684992669)) (node (lf 1827037) (lf 12080283700) (lf 1827037) (lf 1827037))) (node (node (lf 92368171745412) (lf 3440927) (lf 8560226073697495678984) (lf 92368171745412)) (node (lf 11611234469) (lf 107215269249088) (lf 9002839860469435924516) (lf 11611234469)) (node (lf 44535120453701) (lf 112160655638556) (lf 44535120453701) (lf 44535120453701)) (node (lf 876645) (lf 1130480481410842632) (lf 876645) (lf 876645))) (node (node (lf 1225023080250851340) (lf 3244369) (lf 90169483231246) (lf 1225023080250851340)) (node (lf 134702591025331) (lf 109955994812432) (lf 1153035866970128452) (lf 134702591025331)) (node (lf 100344827939109294114897932) (lf 123155906297886) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257833) (lf 16845553686) (lf 15638257833) (lf 15638257833))) (node (node (lf 10330573011789929414664) (lf 107212852920336) (lf 8560027921910960783380) (lf 10330573011789929414664)) (node (lf 3825655849) (lf 638992) (lf 3825655849) (lf 3825655849)) (node (lf 102762974726246480931749908) (lf 109962706092076) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105553) (lf 1130517868027969592) (lf 2105553) (lf 2105553)))) (node (node (node (lf 11074084997) (lf 3162371) (lf 1153003977105915912) (lf 11074084997)) (node (lf 57727112241189) (lf 783718705078321192) (lf 17181474884) (lf 57727112241189)) (node (lf 864796144030826654) (lf 16912449560) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321749) (lf 123157516910646) (lf 6510321749) (lf 6510321749))) (node (node (lf 15944059559947) (lf 3440941) (lf 6789041407241773760524) (lf 15944059559947)) (node (lf 11142112669538808283150) (lf 1135017070347386952) (lf 9076843009546522525732) (lf 11142112669538808283150)) (node (lf 57730333810761) (lf 8264898036627138740254) (lf 57730333810761) (lf 57730333810761)) (node (lf 8929278100447367282850) (lf 1130534357481406472) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 46731190509587) (lf 3539291) (lf 7305649321597894688782) (lf 46731190509587)) (node (lf 9002839869819446395028) (lf 756691601501437968) (lf 1153040265150922822) (lf 9002839869819446395028)) (node (lf 8707800064226900869260) (lf 810740297540993064) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 59930564993069) (lf 13154607172) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10478164998020038606868) (lf 85766403489816) (lf 130851950936086) (lf 10478164998020038606868)) (node (lf 864792845495992488) (lf 810734797835190296) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311441649815) (lf 123156845821996) (lf 119311441649815) (lf 119311441649815)) (node (lf 64329148440629) (lf 140754334285892) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 4764852231) (lf 3293449) (lf 7305649318299359805448) (lf 4764852231)) (node (lf 15637749927) (lf 918828892922937388) (lf 127557845188696) (lf 15637749927)) (node (lf 1614019) (lf 7527028272577902870556) (lf 1614019) (lf 1614019)) (node (lf 1135030266232406172) (lf 123158187999296) (lf 1135030266232406172) (lf 1135030266232406172))) (node (node (lf 774704907278172292) (lf 3506491) (lf 135249326424076) (lf 774704907278172292)) (node (lf 12953444521) (lf 117660831105102) (lf 1153049059096592422) (lf 12953444521)) (node (lf 119311039013061) (lf 8264925058224903012382) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443613413) (lf 1130534357749841932) (lf 16443613413) (lf 16443613413))) (node (node (lf 98966516703364) (lf 3309929) (lf 7674737325460087685134) (lf 98966516703364)) (node (lf 93696104703966975552176150) (lf 11274616848) (lf 1153049062452035672) (lf 93696104703966975552176150)) (node (lf 44535523155985) (lf 900812290088566824) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980484269) (lf 16846323828) (lf 16980484269) (lf 16980484269))) (node (node (lf 855771350710796430) (lf 13086916632) (lf 7969822184643240591382) (lf 855771350710796430)) (node (lf 1564861) (lf 94563234840600) (lf 1564861) (lf 1564861)) (node (lf 48934106603593) (lf 112161863598126) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986798679) (lf 1130531064315183192) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 1106053) (lf 7852466233) (lf 140754334695542) (lf 1106053)) (node (lf 99517413499013) (lf 89620667285532) (lf 101166210285606) (lf 99517413499013)) (node (lf 4094074925) (lf 864791188308672536) (lf 4094074925) (lf 4094074925)) (node (lf 15034163400) (lf 105565196386356) (lf 15034163400) (lf 15034163400))) (node (node (lf 22541666230281) (lf 3408153) (lf 7305793433487435923464) (lf 22541666230281)) (node (lf 15772016811) (lf 1008905283517022260) (lf 7305658340891777351716) (lf 15772016811)) (node (lf 98531217785703672605851654) (lf 100066027552796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345490641) (lf 15033172046) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 783713206178758790) (lf 3342663) (lf 8707836057283482812428) (lf 783713206178758790)) (node (lf 29140480991253) (lf 15033720928) (lf 8707908139066776682552) (lf 29140480991253)) (node (lf 1679437) (lf 7896125284738862252062) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 16845537300) (lf 15638257831) (lf 15638257831))) (node (node (lf 963870386419851398) (lf 3375485) (lf 114359142055956) (lf 963870386419851398)) (node (lf 9076626847213796245654) (lf 105558351282192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16309182611) (lf 783720898799976492) (lf 16309182611) (lf 16309182611)) (node (lf 17248936145) (lf 1130504672680280102) (lf 17248936145) (lf 17248936145)))) (node (node (node (lf 872488965) (lf 141304224719085) (lf 5534689829625983565832) (lf 872488965)) (node (lf 96218610196615) (lf 864780749256523806) (lf 130854232637496) (lf 96218610196615)) (node (lf 4362592311) (lf 13690830872) (lf 4362592311) (lf 4362592311)) (node (lf 1810587) (lf 138550545711156) (lf 1810587) (lf 1810587))) (node (node (lf 109962438189190) (lf 3178789) (lf 8707836055084459556872) (lf 109962438189190)) (node (lf 12684992677) (lf 12886237248) (lf 7969876235535350530084) (lf 12684992677)) (node (lf 48933703852103) (lf 1008892084881096732) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990885) (lf 1130485978969063432) (lf 1990885) (lf 1990885))) (node (node (lf 1543675923) (lf 3473749) (lf 108861181181966) (lf 1543675923)) (node (lf 103916265447589) (lf 117653515730960) (lf 1153040265016705092) (lf 103916265447589)) (node (lf 112713566560397) (lf 8264916056523206393896) (lf 112713566560397) (lf 112713566560397)) (node (lf 1049465172316979368) (lf 1130531059885998102) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 237595) (lf 109964249595920) (lf 8707800032884510294036) (lf 237595)) (node (lf 4362543157) (lf 15033171984) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254343) (lf 9298077842039919706156) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896947) (lf 1130534360702631992) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 13221601413) (lf 3227907) (lf 107761266884616) (lf 13221601413)) (node (lf 31338833158153) (lf 900812289283219496) (lf 129755660517446) (lf 31338833158153)) (node (lf 1441187619047702584) (lf 6715326497336932417564) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241820749) (lf 918839882737614912) (lf 6241820749) (lf 6241820749))) (node (node (lf 42333143965709) (lf 3408175) (lf 82472767504396) (lf 42333143965709)) (node (lf 16040452267) (lf 112155421147203) (lf 7969822193439333613606) (lf 16040452267)) (node (lf 99135164195684672269221896) (lf 7084324430306089467934) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258181) (lf 140754333794312) (lf 7047258181) (lf 7047258181))) (node (node (lf 46732801155093) (lf 3440993) (lf 9002749776382260445198) (lf 46732801155093)) (node (lf 31339772796967) (lf 864777994168942608) (lf 1153051260267364422) (lf 31339772796967)) (node (lf 44535523139599) (lf 7379517376979811090472) (lf 44535523139599) (lf 44535523139599)) (node (lf 13429720636300764741676) (lf 13288562758) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 121506572181645) (lf 107213926793240) (lf 6125057705276382412822) (lf 121506572181645)) (node (lf 105565532897448) (lf 10603446296) (lf 105565532897448) (lf 105565532897448)) (node (lf 135804116164759) (lf 98967723868206) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329169461) (lf 1130533262130511942) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 9597689991) (lf 3162383) (lf 1153011673687425032) (lf 9597689991)) (node (lf 11342749833) (lf 1135014320024813612) (lf 135254426697816) (lf 11342749833)) (node (lf 1613893) (lf 6420241642551826022428) (lf 1613893) (lf 1613893)) (node (lf 6510338079) (lf 1008916274136907848) (lf 6510338079) (lf 6510338079))) (node (node (lf 918828892453707908) (lf 3440961) (lf 7231862344203410636812) (lf 918828892453707908)) (node (lf 1417385) (lf 1335374) (lf 9076680890955053170744) (lf 1417385)) (node (lf 119310502109321) (lf 810734799982854174) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547813) (lf 10403037198) (lf 16443547813) (lf 16443547813))) (node (node (lf 47832447000599) (lf 3244397) (lf 9002947934765865107470) (lf 47832447000599)) (node (lf 135802102669491) (lf 94563637493776) (lf 1153051262549065832) (lf 135802102669491)) (node (lf 53331750395977) (lf 918826688195428392) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 16846340214) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 8191210140077751713934) (lf 138551552344088) (lf 8707800033984021921814) (lf 8191210140077751713934)) (node (lf 2056381) (lf 1135001672419213336) (lf 2056381) (lf 2056381)) (node (lf 53332287348761) (lf 1135002771931119662) (lf 53332287348761) (lf 53332287348761)) (node (lf 135805995245751) (lf 1130538760896692312) (lf 135805995245751) (lf 135805995245751))))) (node (node (node (node (lf 1597573) (lf 1693417238545760312) (lf 8707493781512778776584) (lf 1597573)) (node (lf 8412526037914533249156) (lf 107212853379100) (lf 118758396592166) (lf 8412526037914533249156)) (node (lf 8389107757) (lf 105558351282200) (lf 8389107757) (lf 8389107757)) (node (lf 1007709) (lf 918833285667848244) (lf 1007709) (lf 1007709))) (node (node (lf 79790579942186610048679940) (lf 3375389) (lf 8707745983091911983112) (lf 79790579942186610048679940)) (node (lf 59926403964965) (lf 12080144436) (lf 9076545771971115532324) (lf 59926403964965)) (node (lf 118210990497927) (lf 8265006121918684200988) (lf 118210990497927) (lf 118210990497927)) (node (lf 141302345441489) (lf 1135030259721961556) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 95668115988614) (lf 3440973) (lf 81373390077966) (lf 95668115988614)) (node (lf 64325255864341) (lf 16912449603) (lf 1153056756886061112) (lf 64325255864341)) (node (lf 59928820162629) (lf 1008893184392675358) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781959) (lf 1130512368053829652) (lf 16577781959) (lf 16577781959))) (node (node (lf 48929945346069) (lf 3473789) (lf 130851816718356) (lf 48929945346069)) (node (lf 35737953558581) (lf 1135017065582231568) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972254741) (lf 8264952087519248678956) (lf 48933972254741) (lf 48933972254741)) (node (lf 15906709713) (lf 1130531060959739942) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 1409392645) (lf 9445872513900345000124) (lf 8707529810309797806088) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 107212987547678) (lf 108864805060676) (lf 6715398561535624495238)) (node (lf 4228309023) (lf 639000) (lf 4228309023) (lf 4228309023)) (node (lf 1826971) (lf 109963377180726) (lf 1826971) (lf 1826971))) (node (node (lf 9597722763) (lf 3162407) (lf 9003056017858387312648) (lf 9597722763)) (node (lf 15906218125) (lf 918844288233209928) (lf 8560181053094384680996) (lf 15906218125)) (node (lf 48933166964745) (lf 117658213859356) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990887) (lf 1130494775062216712) (lf 1990887) (lf 1990887))) (node (node (lf 10134659219) (lf 3424599) (lf 129751902421006) (lf 10134659219)) (node (lf 134702591025317) (lf 783712100156669968) (lf 1153052359644790852) (lf 134702591025317)) (node (lf 114912724033677) (lf 7527055300772736909352) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 11007123492) (lf 15906726091) (lf 15906726091))) (node (node (lf 1302683) (lf 13086916624) (lf 1153049057888632852) (lf 1302683)) (node (lf 35737953443865) (lf 918820090991050776) (lf 35737953443865) (lf 35737953443865)) (node (lf 103366625961301253300994070) (lf 1008900880974069804) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662515) (lf 1130512371275055172) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 127552476479496) (lf 7231862348606289805445)) (node (lf 10920940896786378440712) (lf 1008913530189774888) (lf 17181491270) (lf 10920940896786378440712)) (node (lf 12953575609) (lf 711654508668895260) (lf 12953575609) (lf 12953575609)) (node (lf 6241755165) (lf 105558754050112) (lf 6241755165) (lf 6241755165))) (node (node (lf 81000834017446539126980612) (lf 3391797) (lf 107761535320076) (lf 81000834017446539126980612)) (node (lf 12819226767) (lf 112163272949836) (lf 7969876236634862157862) (lf 12819226767)) (node (lf 128106595147973) (lf 9297933719155262193694) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693605) (lf 1130494775330652172) (lf 7315693605) (lf 7315693605))) (node (node (lf 83418980840614172431630340) (lf 3539297) (lf 7674674275065304383502) (lf 83418980840614172431630340)) (node (lf 65424767508503) (lf 10603446288) (lf 1153040265822011472) (lf 65424767508503)) (node (lf 61028331806735) (lf 7527136365566029725736) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726093) (lf 14496784472) (lf 15906726093) (lf 15906726093))) (node (node (lf 990895282651873420) (lf 109962102112280) (lf 7969732112650693017622) (lf 990895282651873420)) (node (lf 499739) (lf 864783491727163416) (lf 499739) (lf 499739)) (node (lf 9076798002144061571270) (lf 7527136368864564609070) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980596) (lf 140754334302278) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 10134610055) (lf 3440913) (lf 7969741112153366380552) (lf 10134610055)) (node (lf 128104447385737) (lf 819750800632234030) (lf 134155988795496) (lf 128104447385737)) (node (lf 97926681115941660810297348) (lf 94568469331996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321431) (lf 138551887888456) (lf 15101321431) (lf 15101321431))) (node (node (lf 43432789811215) (lf 3547567) (lf 8707601870102859120652) (lf 43432789811215)) (node (lf 1466419) (lf 117660831105108) (lf 8781541992974418231352) (lf 1466419)) (node (lf 128107132035209) (lf 98966650126366) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986815079) (lf 1130494775464869902) (lf 7986815079) (lf 7986815079))) (node (node (lf 84023517546408279848181766) (lf 3342703) (lf 8707836058382994440206) (lf 84023517546408279848181766)) (node (lf 101717107859607) (lf 864786790262095888) (lf 101717107859607) (lf 101717107859607)) (node (lf 12396576851988690042896) (lf 9298077839840896450600) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1648378493627318350) (lf 2097403) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1351843) (lf 734173611149213724) (lf 1153049058022850582) (lf 1351843)) (node (lf 1466539) (lf 95662746484760) (lf 1466539) (lf 1466539)) (node (lf 53332287332377) (lf 117659421818926) (lf 53332287332377) (lf 53332287332377)) (node (lf 135805928128694) (lf 1130537662458789992) (lf 135805928128694) (lf 135805928128694)))))) (node (node (node (node (node (lf 286725) (lf 7986913369) (lf 1130537662727225452) (lf 286725)) (node (lf 29140078370853) (lf 810737553593761820) (lf 114360215797796) (lf 29140078370853)) (node (lf 2056347) (lf 11677319192) (lf 2056347) (lf 2056347)) (node (lf 6510288921) (lf 819754093865517108) (lf 6510288921) (lf 6510288921))) (node (node (lf 13356032135) (lf 3522835) (lf 7305739390291907379208) (lf 13356032135)) (node (lf 1400875) (lf 1008901984982138926) (lf 135255903092846) (lf 1400875)) (node (lf 918844288368394372) (lf 810733700068573212) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 12986944728738600517712) (lf 13690896460) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 43433863667727) (lf 3293509) (lf 7231952416195958210572) (lf 43433863667727)) (node (lf 12148170899) (lf 1335380) (lf 8781587028970692018232) (lf 12148170899)) (node (lf 8560262138234951729288) (lf 864777995108745246) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 1130533258372415502) (lf 7449927719) (lf 7449927719))) (node (node (lf 118208171532423) (lf 3252619) (lf 6789077440436839301140) (lf 118208171532423)) (node (lf 105015642742935) (lf 864790088797028368) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101206729) (lf 1134999473396285480) (lf 15101206729) (lf 15101206729)) (node (lf 131407344877742) (lf 891802894427799588) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 1204363) (lf 2056435) (lf 6124958618387998687240) (lf 1204363)) (node (lf 30239321546759) (lf 10469531676) (lf 17181229094) (lf 30239321546759)) (node (lf 12685058221) (lf 109956800512024) (lf 12685058221) (lf 12685058221)) (node (lf 778267) (lf 12080234548) (lf 778267) (lf 778267))) (node (node (lf 79791760605869320014209028) (lf 3522845) (lf 8707754990291166740488) (lf 79791760605869320014209028)) (node (lf 11068532857727317475340) (lf 12214362166) (lf 8560118002699601379364) (lf 11068532857727317475340)) (node (lf 8486466154191170060422) (lf 918820091528314908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214564909264) (lf 138552827412566) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 44531361882121) (lf 3457359) (lf 7674521152677973508110) (lf 44531361882121)) (node (lf 93091568025198314593222676) (lf 94560952975376) (lf 7969930296323065118788) (lf 93091568025198314593222676)) (node (lf 100344237589254090412032012) (lf 10603888670) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047028777) (lf 1130538756333289492) (lf 7047028777) (lf 7047028777))) (node (node (lf 48929945329673) (lf 10938941456) (lf 7231862348601457147924) (lf 48929945329673)) (node (lf 35737953558553) (lf 13690830864) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762089264516544363790356) (lf 8265006130714777223212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248886993) (lf 140754334040102) (lf 17248886993) (lf 17248886993)))) (node (node (node (lf 4630814725) (lf 141304224555201) (lf 7305586267904576503816) (lf 4630814725)) (node (lf 1384489) (lf 10603749406) (lf 130855037943876) (lf 1384489)) (node (lf 12819292335) (lf 14362001432) (lf 12819292335) (lf 12819292335)) (node (lf 1663131) (lf 12214452278) (lf 1663131) (lf 1663131))) (node (node (lf 13624500363) (lf 3457321) (lf 1153055654153191432) (lf 13624500363)) (node (lf 25841409253391) (lf 109964249694280) (lf 8781623046772594769956) (lf 25841409253391)) (node (lf 57730333745221) (lf 7084306415907579953182) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925283) (lf 1130522262853320712) (lf 1925283) (lf 1925283))) (node (node (lf 7748434236364146507923) (lf 3440987) (lf 6125057700878335901710) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 1008892084880637968) (lf 1153035867104346182) (lf 6936804533563976614036)) (node (lf 130306960629901) (lf 7084360464600666636328) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023324234301610) (lf 12349300792) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 51129237020685) (lf 548880) (lf 118757322850326) (lf 51129237020685)) (node (lf 101717107974313) (lf 756691601501437976) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610110881991) (lf 8265105209906579554348) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566579) (lf 1130534361507938372) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 4764803079) (lf 3178761) (lf 17180983304) (lf 4764803079)) (node (lf 128104447402149) (lf 810742501865848876) (lf 134154378182736) (lf 128104447402149)) (node (lf 581699) (lf 6346436651858344083484) (lf 581699) (lf 581699)) (node (lf 16980353229) (lf 12885590080) (lf 16980353229) (lf 16980353229))) (node (node (lf 112710479093893) (lf 3424567) (lf 129751768203276) (lf 112710479093893)) (node (lf 11745468585) (lf 13691805772) (lf 8560262118987189125158) (lf 11745468585)) (node (lf 128107668906183) (lf 7527055295275178770462) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443580645) (lf 1130522263121756172) (lf 16443580645) (lf 16443580645))) (node (node (lf 98966516703378) (lf 3178857) (lf 9076626824669780443150) (lf 98966516703378)) (node (lf 65424633159703) (lf 918826688060915728) (lf 1153055658985029712) (lf 65424633159703)) (node (lf 1712209) (lf 105564391079976) (lf 1712209) (lf 1712209)) (node (lf 15906676941) (lf 16846258284) (lf 15906676941) (lf 15906676941))) (node (node (lf 10551960982613777399830) (lf 13086867480) (lf 8560036930209727168534) (lf 10551960982613777399830)) (node (lf 1007679) (lf 11274616856) (lf 1007679) (lf 1007679)) (node (lf 9076798001593970114710) (lf 109962840309806) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 1130538760359821392) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 155659) (lf 7986683961) (lf 140754334629998) (lf 155659)) (node (lf 88255274414894044026257412) (lf 918823944650850332) (lf 134151425392676) (lf 88255274414894044026257412)) (node (lf 4362575917) (lf 1008905279020367896) (lf 4362575917) (lf 4362575917)) (node (lf 15034163414) (lf 864790090139303988) (lf 15034163414) (lf 15034163414))) (node (node (lf 22541129293831) (lf 3211543) (lf 8707691939896383438856) (lf 22541129293831)) (node (lf 11611234443) (lf 900818892459933748) (lf 17181884534) (lf 11611234443)) (node (lf 1630279) (lf 9297969746852769595420) (lf 1630279) (lf 1630279)) (node (lf 1585320401323098192) (lf 117653516222542) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 81605370723245044590043142) (lf 3227975) (lf 8560226075896518934540) (lf 81605370723245044590043142)) (node (lf 16308920467) (lf 14362632278) (lf 8560262128882793775160) (lf 16308920467)) (node (lf 15772262603) (lf 105563719991326) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 140754333843470) (lf 16040927463) (lf 16040927463))) (node (node (lf 963857191810515078) (lf 3539321) (lf 101165002326036) (lf 963857191810515078)) (node (lf 7010591510958326464662) (lf 12080021520) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7718232147) (lf 123156577386536) (lf 7718232147) (lf 7718232147)) (node (lf 17248936169) (lf 1130534359360454692) (lf 17248936169) (lf 17248936169)))) (node (node (node (lf 1597587) (lf 14020088513050675216444) (lf 7969633025762309292040) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 783715955963707422) (lf 118759604551736) (lf 88859811120682653817520134)) (node (lf 16980091053) (lf 112155823800344) (lf 16980091053) (lf 16980091053)) (node (lf 1810643) (lf 117659824472116) (lf 1810643) (lf 1810643))) (node (node (lf 109960357789828) (lf 3473695) (lf 8707800026287440527368) (lf 109960357789828)) (node (lf 11611234445) (lf 105558753960000) (lf 9076626836764408348708) (lf 11611234445)) (node (lf 48933166964805) (lf 85767544750108) (lf 48933166964805) (lf 48933166964805)) (node (lf 106994141370981130044981282) (lf 698136016694919176) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1225023080250851336) (lf 3375445) (lf 91268994875406) (lf 1225023080250851336)) (node (lf 99517816152213) (lf 112155286503440) (lf 8560262135479863541828) (lf 99517816152213)) (node (lf 114912724082885) (lf 138549069316126) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241481) (lf 1130494776001740822) (lf 15638241481) (lf 15638241481))) (node (node (lf 10330573028832560988180) (lf 107212987154448) (lf 7969822183543728963604) (lf 10330573028832560988180)) (node (lf 3825655833) (lf 138546787287056) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400518164) (lf 918828887218683948) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153052362330144976) (lf 1130522266074546232) (lf 1153052362330144976) (lf 1153052362330144976)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 90169080578056) (lf 13221568645)) (node (lf 31338833174537) (lf 810740302842593320) (lf 114362497499206) (lf 31338833174537)) (node (lf 1581121) (lf 6198817663272125448220) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 138550679928886) (lf 6510321741) (lf 6510321741))) (node (node (lf 24740957888523) (lf 3457325) (lf 1152999579327774732) (lf 24740957888523)) (node (lf 11142328850567594852366) (lf 13422362691) (lf 1153049058962374692) (lf 11142328850567594852366)) (node (lf 48933703852041) (lf 9297915704756752678942) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876069) (lf 1130537656016338952) (lf 1876069) (lf 1876069))) (node (node (lf 29139004497941) (lf 3318163) (lf 7969732108252646506510) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 774706000279355408) (lf 8707908146763358076998) (lf 9002857884217955877012)) (node (lf 8707854109071898132620) (lf 8264952085320225423400) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 59930162339885) (lf 13154345028) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10478164998020038606860) (lf 107212852920344) (lf 134150485868566) (lf 10478164998020038606860)) (node (lf 864792845495992488) (lf 86866653331480) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804250415255) (lf 138550008840236) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566549) (lf 1130517868967493702) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 2617434119) (lf 3326217) (lf 7969732104954111623176) (lf 2617434119)) (node (lf 101716168335497) (lf 94568939372588) (lf 129756868477016) (lf 101716168335497)) (node (lf 1630403) (lf 756690504942682140) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 138551351017536) (lf 1826911) (lf 1826911))) (node (node (lf 918820095354028164) (lf 3350935) (lf 17181016076) (lf 918820095354028164)) (node (lf 1433769) (lf 123156241842254) (lf 7674728341350577111096) (lf 1433769)) (node (lf 128107132035269) (lf 9297942726354516951070) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 1130537656284774412) (lf 15906676933) (lf 15906676933))) (node (node (lf 1237015) (lf 3342697) (lf 7969885230639977381902) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 783720896249823248) (lf 1153055659521900632) (lf 93696104730989123407757334)) (node (lf 53331750412361) (lf 8265042157312772997160) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906480301) (lf 16509747227) (lf 15906480301) (lf 15906480301))) (node (node (lf 999886538786652302) (lf 123158389325848) (lf 8560117995003019984918) (lf 999886538786652302)) (node (lf 1548467) (lf 94563637493784) (lf 1548467) (lf 1548467)) (node (lf 5973401685) (lf 95663149400110) (lf 5973401685) (lf 5973401685)) (node (lf 7986798647) (lf 1130533263338471512) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 1138821) (lf 7047159865) (lf 76974940848136) (lf 1138821)) (node (lf 6641602578041397330052) (lf 107212853329948) (lf 107763280150566) (lf 6641602578041397330052)) (node (lf 4094074909) (lf 100060793061400) (lf 4094074909) (lf 4094074909)) (node (lf 778333) (lf 900818886755680308) (lf 778333) (lf 778333))) (node (node (lf 40133852274697) (lf 3424537) (lf 7674728314962298044424) (lf 40133852274697)) (node (lf 8633859947400709554314) (lf 1008913530995081268) (lf 7969741127546529169444) (lf 8633859947400709554314)) (node (lf 98531217821732469624815622) (lf 7527136358968959959068) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890961617) (lf 16912449614) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 86871016292486) (lf 3408201) (lf 8707908114877520871436) (lf 86871016292486)) (node (lf 64324987412517) (lf 15033172035) (lf 1153049060304551992) (lf 64324987412517)) (node (lf 44535388921925) (lf 8265060166213724373022) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577847527) (lf 1130493676355878932) (lf 16577847527) (lf 16577847527))) (node (node (lf 7896026205551422750854) (lf 3391869) (lf 118757188632596) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 105558753935376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1089988771729391762) (lf 8264925065921484406828) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2105583) (lf 1130511269750145062) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409359877) (lf 141304224719037) (lf 81372987424776) (lf 1409359877)) (node (lf 127005338443943) (lf 900806791725080606) (lf 134152767569976) (lf 127005338443943)) (node (lf 4362592303) (lf 5637783576) (lf 4362592303) (lf 4362592303)) (node (lf 1827027) (lf 7527136373262611120182) (lf 1827027) (lf 1827027))) (node (node (lf 109962438189188) (lf 3195173) (lf 1153040260990173192) (lf 109962438189188)) (node (lf 11611185293) (lf 12885450816) (lf 8560172045895129923620) (lf 11611185293)) (node (lf 57729796874311) (lf 1134992876326518812) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876163) (lf 10402988040) (lf 1876163) (lf 1876163))) (node (node (lf 3422724115) (lf 3539285) (lf 114358739402766) (lf 3422724115)) (node (lf 103916265447573) (lf 196624) (lf 8707908145663846449220) (lf 103916265447573)) (node (lf 130305886871693) (lf 94569274638376) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 1130534358420930582) (lf 7449976939) (lf 7449976939))) (node (node (lf 253979) (lf 112161125400592) (lf 1153035863748902932) (lf 253979)) (node (lf 31339638497305) (lf 16912449552) (lf 31339638497305) (lf 31339638497305)) (node (lf 48934106488855) (lf 112161729380396) (lf 48934106488855) (lf 48934106488855)) (node (lf 111830139851395719213236274) (lf 1130537659237564472) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 11074183301) (lf 3260675) (lf 108860778528776) (lf 11074183301)) (node (lf 57728185999397) (lf 900827139132686376) (lf 130855172161606) (lf 57728185999397)) (node (lf 175926223028284) (lf 7084261378811794538524) (lf 175926223028284) (lf 175926223028284)) (node (lf 8389369941) (lf 8265060184905422045248) (lf 8389369941) (lf 8389369941))) (node (node (lf 42334217707533) (lf 3457327) (lf 90169349013516) (lf 42334217707533)) (node (lf 12819226791) (lf 112163272900684) (lf 8560118003799113007142) (lf 12819226791)) (node (lf 99135754527527676485877768) (lf 7527046288075924013086) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258149) (lf 1130484879725854732) (lf 7047258149) (lf 7047258149))) (node (node (lf 46731190509573) (lf 3473761) (lf 9076536752677232869390) (lf 46731190509573)) (node (lf 34638441930791) (lf 918821190502694928) (lf 1153056757825585222) (lf 34638441930791)) (node (lf 61028331806791) (lf 7527091329569755938856) (lf 61028331806791) (lf 61028331806791)) (node (lf 13429788191944845393964) (lf 16845946950) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 846763051944411276) (lf 98966985670680) (lf 6789140491931134230550) (lf 846763051944411276)) (node (lf 105565532881064) (lf 774711497837576216) (lf 105565532881064) (lf 105565532881064)) (node (lf 135804653068487) (lf 819750794927980590) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664576181) (lf 1130534361642156102) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 10134560903) (lf 3244303) (lf 6789149491433807593480) (lf 10134560903)) (node (lf 15637749925) (lf 11544059948) (lf 17181638744) (lf 15637749925)) (node (lf 46734412161093) (lf 7084324429206577840156) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 13422461000) (lf 6376054863) (lf 6376054863))) (node (node (lf 1171471) (lf 3473729) (lf 7305649320498383061004) (lf 1171471)) (node (lf 1581229) (lf 639043) (lf 1153029269094957112) (lf 1581229)) (node (lf 128106595131529) (lf 7896017198347805163550) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 16845488142) (lf 15369543845) (lf 15369543845))) (node (node (lf 47832447049751) (lf 3309933) (lf 9076734911060837531662) (lf 47832447049751)) (node (lf 105015777091751) (lf 1135001672419213328) (lf 1153055660595642472) (lf 105015777091751)) (node (lf 44535388905489) (lf 918826688598081576) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298226494919463764140) (lf 2097179) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 303139) (lf 1335320) (lf 1153035863883120662) (lf 303139)) (node (lf 1564851) (lf 11543085080) (lf 1564851) (lf 1564851)) (node (lf 5973401673) (lf 11677581358) (lf 5973401673) (lf 5973401673)) (node (lf 135805189939383) (lf 140754334449752) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1138823) (lf 2056315) (lf 1152998479547695112) (lf 1138823)) (node (lf 8412526040113556504708) (lf 1008895937198424092) (lf 127554489745446) (lf 8412526040113556504708)) (node (lf 8389107741) (lf 105558753935384) (lf 8389107741) (lf 8389107741)) (node (lf 761883) (lf 9298077846437966217268) (lf 761883) (lf 761883))) (node (node (lf 79791760533807327459983364) (lf 3391773) (lf 1153029265873731592) (lf 79791760533807327459983364)) (node (lf 59927477723173) (lf 864791194952532022) (lf 1153012775078117412) (lf 59927477723173)) (node (lf 127007083520135) (lf 9298023790048298139676) (lf 127007083520135) (lf 127007083520135)) (node (lf 9445746397716005191888) (lf 15033172052) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 783713206178758790) (lf 3457357) (lf 6051198666989325418510) (lf 783713206178758790)) (node (lf 64324987297813) (lf 16913031292) (lf 7674737355146901635140) (lf 64324987297813)) (node (lf 44535388872717) (lf 1134993975838097438) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 1130522263658627092) (lf 16577781927) (lf 16577781927))) (node (node (lf 31337759301641) (lf 3506557) (lf 134150351650836) (lf 31337759301641)) (node (lf 31339772813353) (lf 13422362640) (lf 31339772813353) (lf 31339772813353)) (node (lf 64327403610133) (lf 98967589650476) (lf 64327403610133) (lf 64327403610133)) (node (lf 1941737) (lf 1130533259983028262) (lf 1941737) (lf 1941737)))) (node (node (node (lf 2483134469) (lf 9445872513899808129212) (lf 1153002877594271752) (lf 2483134469)) (node (lf 8486322024707362447522) (lf 89620801552414) (lf 114362363281476) (lf 8486322024707362447522)) (node (lf 4228243487) (lf 117653516222488) (lf 4228243487) (lf 4228243487)) (node (lf 1728715) (lf 7896125297933001785398) (lf 1728715) (lf 1728715))) (node (node (lf 11476770955) (lf 3211559) (lf 1153049057083326472) (lf 11476770955)) (node (lf 103915460010125) (lf 109956397858883) (lf 9002902910864219226148) (lf 103915460010125)) (node (lf 57729259986953) (lf 9298167905236374257692) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892547) (lf 1130504670667014152) (lf 1892547) (lf 1892547))) (node (node (lf 12013707411) (lf 3473751) (lf 130851414065166) (lf 12013707411)) (node (lf 134702591025301) (lf 810733698323546128) (lf 1153055658179723332) (lf 134702591025301)) (node (lf 121510062301325) (lf 783718699374067752) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726059) (lf 16845668388) (lf 15906726059) (lf 15906726059))) (node (node (lf 1269907) (lf 117660831105040) (lf 90170020102166) (lf 1269907)) (node (lf 4362543145) (lf 85767141687320) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038939215151126) (lf 11543363628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 1130517868833275972) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1105927) (lf 3449251) (lf 129751499767816) (lf 1105927)) (node (lf 10920940896786378424328) (lf 1134999476013858856) (lf 118761215164496) (lf 10920940896786378424328)) (node (lf 12953559225) (lf 7895918118056491204636) (lf 12953559225) (lf 12953559225)) (node (lf 8389369885) (lf 1008911876090347584) (lf 8389369885) (lf 8389369885))) (node (node (lf 95118293049483) (lf 3424565) (lf 108861046964236) (lf 95118293049483)) (node (lf 16040583343) (lf 1135019264605519939) (lf 8560181054193896308774) (lf 16040583343)) (node (lf 110514274869385) (lf 94568603549726) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564549) (lf 1130504670935449612) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516339626131) (lf 3162467) (lf 7969822180245194080270) (lf 99516339626131)) (node (lf 30239992635415) (lf 774711497837576208) (lf 8707908152260916215888) (lf 30239992635415)) (node (lf 61028197556295) (lf 864783492666884136) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726061) (lf 14496522328) (lf 15906726061) (lf 15906726061))) (node (node (lf 8117414155484147122316) (lf 109955995164696) (lf 8560027923010472411158) (lf 8117414155484147122316)) (node (lf 1007677) (lf 900812289282998296) (lf 1007677) (lf 1007677)) (node (lf 8191327264458147414166) (lf 864786791201767470) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138554908754100) (lf 1130522267685158992) (lf 138554908754100) (lf 138554908754100)))) (node (node (node (lf 11208351879) (lf 3457297) (lf 8560036922513145774088) (lf 11208351879)) (node (lf 12416524425) (lf 864786796906020910) (lf 135255500439656) (lf 12416524425)) (node (lf 97926681115943859833552900) (lf 7527055294175667142684) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321375) (lf 1008918473160114252) (lf 15101321375) (lf 15101321375))) (node (node (lf 43433863553039) (lf 3178821) (lf 8781388846397831544844) (lf 43433863553039)) (node (lf 3691421747) (lf 123158389325908) (lf 9076689898154307928120) (lf 3691421747)) (node (lf 128107668906121) (lf 7527091324072197799966) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274567) (lf 1130511268139532302) (lf 7047274567) (lf 7047274567))) (node (node (lf 100615985488019) (lf 3482023) (lf 8781623034677966864398) (lf 100615985488019)) (node (lf 135802102669479) (lf 900815587817930768) (lf 135802102669479) (lf 135802102669479)) (node (lf 12396644407632368042000) (lf 112161460944936) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1648378493627318318) (lf 1130494776941264932) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1368227) (lf 756694358065217564) (lf 91270471270436) (lf 1368227)) (node (lf 1466523) (lf 95663149137944) (lf 1466523) (lf 1466523)) (node (lf 5973385289) (lf 9298167915131978907694) (lf 5973385289) (lf 5973385289)) (node (lf 1112522164304265398) (lf 1130538761970434152) (lf 1112522164304265398) (lf 1112522164304265398)))))))
set_option maxRecDepth 524288 in
private def p37094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc10f815f0062038424654a5888e0e3aa51c13d031d528606b8ca892df23bc4b7420b83ee00fc150820aa93f04f40b4549d817a0462a4dc0bd0229526605e80f09003209442547fd8ffa1af440053b7837a4edc32446a988da198424646a78d5218b435348e7931a239aa4bc7f11835525623686f309190e363fd87f9071a177aa49c3810bbd07760dd81dca92319fc350548f817a045aa46c201051e00c2a3ac06728e90d6e1ad822ea917008c36654898e1a521e2338494a90b119c0398496a9070c14204548180b20592a3fc1ff0e361b32a3ec8bd10cd51ee0a285c50b2d2e36a3d8b8d0f9e2e2aa3dc7d10fa62eba45bc8b728f3264c4345477917a259aa3ac467092a0284a39c90b1322219aa38c021004e045aa37c4d1096e3b0aa36cfb706323c92a35c5a528d3266c499c98d1265519e23684f528cb013c24554638d9a209c3df8648a8c307dc01f86d7041d517e1f588f1134623a24cbc43708a521764cb885d28bb254c344545b882211524c5c99b1032217e42f898aa8b3119423d54579322242aa2ac1f70415514e03b80aea8a32c941e08b62905b208441647bb904e1eeaa27c4650daa130c23d47bb8f761922a26c3190dae010c106544b827a059207ac50d0c9e149a079c0f3002e03d2a24c579025950f6a1e8688a88f06dc21e817103cd51160db843f020e07a28bdc43722f5510e20e8751106150fe345943d88ae14b64ac895b11f107c60de81f08a5314a430d852ca7d319e40db817303ca20fe2df8279a7d222b20b6c667107d059e0b3801902d9003e00780050a3e036a05bc1fd009a1bd419e8279043902d605b80150169470603b80b4912f0164243485390d22146009885310a112a63a085128947030429880f084db02141364271931a225a136c46f0bb61c7425442458dd2121208ec1ff06fa09c4121408f80c60194033806100be023c89a91c524320b640ff943924a6047438f925b101a48ac134837d04790476a1c925303fe50f4122922b071a203492d40918dae082a047c06300ca018402f846f011e3cac89091c105b21c8408e84a9280a1a0422481f0811f049c032806100be023c89b921b05b21c84a1c9405287a49841c6922d101a49a2047c08f011a0244032806100be128c3909425287a09b4a1f94392883510489d426d8e4250f4a1282d904da510689c8817226150f60ff943ca84b11bca12426d85b244ec271826d17bd50fea02872108de04740c484a8a87b09a41be8242a877172c253543983fe1c541368240861b0c342045183860a0e428c0c05902d145ee2098456a2c304f40c9515fa2be460c8c0881722cd457e8b0917b101a457a8b0c80f10164582251c05f094650e490e44a388de128aa1cc05f2852487c237943b09521c74a1c543b80be50a490f85db2873202c912543788da07f402d8030a86b1374a1354338dde15042464889932622224bcc99112f150c637b805b0911241e4a78906a85f264c45b47ff8f721ffaa16c31307a150ae1ce8bd88947173427084a2a853138ca13c713282950962e684e1094d508e09f8408a843015c1a28168a83f172c3ff541d806203260e080c885af0b5c1688408a837031408b541988de128aa0ac46f09495036237941490cb22cc345886512b922a6a0688a8a82f159443088aea82b1c84252541383fe0912a08c13d0319503e2c086a0a71b19949c6540d93462542a05c71d281311bc254540788de1c8425453e783764f9aa02c1ff0e4209129f7c76f27dd500e33085810a9521ce4c38872801b06ec00649239346248a445c97b111525d64c38974a803198c3328caaa7ff1ee43ed53fd8cc2152a470c86511c14fee33193f988564fde412883ea7eb264c48053f38e42090a9f8c975130e240a49cc9a312714fbe2c1854c924f227c4a9486190c2249a465c99911954fb69cc8952a7d71ccc28553e990be24f29efc1bb27bd4f9e334800d88460772005c00d00160004371847b041a241c4a788baa71f19a49c753e591be263445053df8cd64f7a9f1c901132625a29f0c1bd0382045a9efc43103b94f763e88419105d4f6e35887faa7b34f644088813245d4f66918881524d94f5e3e88e7c8fbf1ad43ef53d5a46e49cc40b927ca7a722944cf53d1a7324f0620b93c0a79f0e649e6c3fd05c94f2e07381dca79308041018408a78f2094217877510814e8641093a0a78b201c402926ca787093490853c19042197c3e8882ea77f218443f812ca77b23cc44fc999113d4eee9d28452910323e4096886390c622029dcc11303e54ede0a281f0a76b0c949d9c8f311bb266446e53b188e211cc32453af85fe0c929d6c58b0b7d4eae18293a9851a109c20453a7836a197c0e653a5a73223ca9d1c1dd03b210a40b453a18cbe20ba9cfc6f30915257e45a88bd932222f208dc11b003e047247dc86511f5213e427895f0d5d235e4bf88d691a7268c469539d827a00c29cdc1bd03e54e664cc8996a72f06dc21c845703d24e564789393934622a2458c95b11614e4635789671322257a9c7c1bb01d64e3621681dca71710dc9c4c411036a115c06988f9039e229643188a4a70f06d406981cf270b04b49c1c89f133221ea22dc6730d15076e0dd81da88b3116c1ec8458a70306d4329841103994dfe0db86750872079a347c50f0a911a3634786170d194df61d3843508b1) (ReplayFast.packedGroup 6 0x82e36e820aa8f711cca3d548980e65222254c471095105b6412816ca88b19eca22544d84ae513244bc46d112d50ce2369432848b11b41225425810a50929c6c1bb271950063309400828f06fc0a347c3904e1f0a14bc201052d09060ff8240847f07fc11f451388e2144a0ebc1bb03ad07660dd81d883bf06ec0ef421f83fa087a10ec1fd043908660fe8218843707f410d423d83fe08f2243c46d090d1236236848c8e8f20a43a3483d904a20f241dc825107520e64128838894f11bc253431184060c422cbc4730b2d085e0fe821683df06f40f741f5837a07d20f6c1bd03d921064128840a743107c9d0448988da1222242c46d0909558638e9560823b020c08e42b184020ac2a9bc07f2a6d50160439404a86311b4a1853c78cce4f1aad5c06d00e6451aad4c53d0911569e1fe83f90721569601886bf0481568e00b82d90231568613580b0ab3f04f4a83559d89d25052ac7c27f0159537603d9408929718ac1f5958f1295535e03781f92876535ca6e54f1898e53c2acdc71d2829566602294f0ab2f1c64a0a540d89d201eca06439789d211bc2e58396ab2b542ca43559380f209ac0565591815a013c28055318dde54c2309c67f0c254eae22393aaab1f256c476552780f209bca9348c591de2312ac6c27f08c20f5aaa0c2512a81562e31785dcab1314442a7437186e21022ac3c46107a953a62559510a8ef1b2c36087f8927b10ac425490b80ea561a480c7170ff11686a3b8728892b013c27a94e888fb031408c447b808a119c4b4896713262644480890b08f611f424b84950b42166433b850d0c5624f42df5587815a561600b8118a9f753ec394558390a22432121c1ff048609041b882d6a97719a4a5d552783fe549aa67c71d299d56064a98931933224c2a78c4650daa53c2abfc26927e555f69de8450aad7119cab5557b85b25272abcc087280d55de232847c845f07e4117554183f21c04aa042b18e7e0ac2abac42b081155ce134837d07a954560fc955105965452ab8c2c5293955be09080a0a7e707fc9f9556d806e069c051556b8b6e125a49ec93d131a251a9f9c37d27e555a60409408aa531ee43799528aacf0d4c3fe55278e3e549aab2c7b92ac71c7c3fc496f90de25bc394543b826a06740bd45d78bae50eaab0c46f010a176c25354db80de536aaafc713094b11bc03d84a492e7264c4b9551783c2063a43ac99110e953660338199026a0d9c2dd94d92a3925f602580b292f72314477897c91d31ba4a8b4891934623a41f5486b912225ec435555d826a06742ce804502b9556e213834eaab303ac0b2555783f20d4ca9d83c50462555616282faaa87158caa19550aaa70a0c05a55458b6e5512aa8c7050ac6521aaa2c467049e1c34aa2954f86b25472aa6c04b015d552e237871309d61292aa4c1ff27e5551e02580ac891711b42455545aa0a125aaa1c10d10ee243a446c991111955061ac822eaa6311b402a9530aa7f0cdc1958408814f07e4053553d8e6e1d52a9dc37506f65432a9cc13502f554de16c9438aa6b0dcc2045533858a0462a75c46706ce53aca8e9505aa0a244aa98c5450911150e2a185350c9150ee2e88648871311bc38884e728750ac616982b101860a5a1c2c385071210224b0c99312c21aba4c4c70908ce53ac2dd89130fe6253c4c4552f83fe090a4c2c991130954b638984dd2a571ba439a5529867e1f821adc1f900ca029e385835a814b029400080a6aa4f0dfc121552588ca00ec23e551788da545aa91c295081151e6a3c8900a8cb00eca32552183f21c2c1b3822eaa3f1ee43fc551780b2545aa8ec1f90e1a08ba08ec7150239543e233950f092d546e2e787fcaa3311b4374951789e6122aa8ac9132a0a08b2a89c2db2871544613f80b4aa1f16c43fe539f802a00949cf550d85760abc204550ba7ea2432a84c0150042541e19f8168aa0b253c46155038c721522a80c2bd0a8a03c2a7fc717100653f636187868b9317242e28648a9f7515c4b354f98576074ca5654f78d861f6aa32c4650dbe166c23e45e588de137ca3245e38bc618dc2f254f5810e5032a79c7b90de61b32a78c59d08f953be3799466a9db11b49cf400580c605ec00280a2a9cb0d9ca7254eb8e1216ec24b486d929e21b2a74c07701650e5e38e807b094d0e561ca83f7072d539e0249498a89b07dca2654e583f2537243bc98710ed538e00c80150319538600a818ea9bf07e4127822d28fa028aa6ec70100de08ba250c46f0941536e0fc813503360d6411794d982f6535e46094d592f62242a69c4ff01690d4604084a4869b0d441f7834ca9a319f435053f3810e4fcaa67c5cb0941533602480ad003e03c20cac195231e069c9174195834a06ac8cb4191832a00840c854c9a992532c90582552461532e12c825b2401532682e905304ae413aa63d28d24260c7c8d154c5a06e418c18f904ea98707f40298216a98310e433a943ca97f0edc1cf83b1182952f61e183bf18151f963f29197245e066c8e347e58fca463c0d191848fcb06a40ce91c28fbf1f7c3f254bb804e03849d154b98cc6161c42186a4a96f208432d80d728861d44154899d119f25fc46754b58fa21f4c73254b383b204f49d154b185120b3aa57c6f7043d52b605e80eca9571ee43ee41f387e60fb433f81f2a9530dec1ba8408a223035c88854a788da)) (q (ReplayFast.packedGroup 6 0x9fc12381090956481c05391df23aa475c38080f923b656bca2b8967134e56c48ec49a789ea205c8ee40f984fe02a4a058f82814f09fc08480a9048e12ac90390f3134e029c95e9299254e4adc233855900da56bc0fc95cb2b52243448a8353118a064c1168133027a46b4022885101f20ebc59840a7848e481c05392952526156403686ff2bb6521a053c247240e572c05392a32bba4a82053c06b048e481ca0e822f014e0d4c90392c12b5e515c4b395b10ffa4ae2960c7fd2581507646188bd1226259cad792a9ab624aca4d3d0f3134e0424905827f015202ac12384ab240e569c95192910ab21bfcad795a928ae0d4c4b38193004e5404a0e92a8ab4f13d4ad395d7902e4a5aad3c4f5015202ac12384ab240e572c40b92bb0ab256bcad4945706a6259c0c980272a024b14a0ec6d10e5143ce13f810909d243cc952826d0ab543ce879920aa59319842a450f3902e203413692c89f0f1c0411788bd2bb1269e13f81090152091c2559207134e569c87995d72bbe469494a8f87252546960fc941d234a119495955dfa1ee43c487a86ff2bbb56bcaedd4572bb3259cad851a5817601acae5941d256601048d255d78956091cad384f5102e5742879d2a32522507487955d1a5764a5ca0e90f8ab4f4af494c90fb283b01ac05d81230ab256bcad4890f06a621dc0c881e10215269e13f8109015202ac90384e909be269a8d2d58f11fe22f4426822f026626a61a98192934f11bc4d389a9027a528c0c98449281209b49cd86c12b4e18e4a0e49a9a31a48040d49208934f56f423789a71352063c0c98031089209b49cd95a70c7203224d4c9a5135204cc09e92032ba2469486991ad00d64f6605d804127b1574690189a513520114aeb929721f24b0c03595d0abaf480c2ce8b32a29f1ca4ad886d3102e452c8aa94ef229d042605a826b0211563e020958eabab1ee448055d38dbe55da2aac175092d042689680b50c261554084920704fe091c8df92050ab247fcae09200aba302ec9ec485587da0e62086c855021915562aa80b4ab9f1ba4244455585061552ae6c6390d49572e380870d257957263888734ab4301e4ad055c78846076aae2c44503d9570e40b914eab830d64ad455bf860e051a6ebcdf102ee375aaddc6e9091556565c483b51729553e1858146aa2b19a40ec53d9ab76563a42ac87710a94f3ea858496a59b18e435051e18082563c37f9594a35309ac03c94429f0f1bfc2ac806d00825654ac74f85925a240a7c1d1df23ae20348f04b9b8cfe07ba439c8732409252e03581f9231a435c8df8135007a02ec4284873a41216dc8df46aba54a4b0c12892968c2701eca0c455ba59a4abc40592a68aab481c2aa807b2a29155690394192a290b2628880c8858f3e147c48648838f111c9e741c58a3e516209cd4590d56521a084c10900ee553c9e5945300922e6c903410980ee553c9e59453009e006490393d9031e064c22486132735003e2ac85550ab64af47c18f8721ee4acc8d4929501761194ac781f900d623fc481884d10ea21cc09c8137001e04240e381c5058e0b244a555bb909a23faaa7d5bb240e514c02780492a9e2e6eade8b9b225a156490255bda25a048c86b554f80ee553aaddc077283156e69f195b0aa9f5064aa792bd09864acaadbd5b10daa01144b493f52aed56d69c981e6ab671bfca4355b18daa1ca295fd2bf100a4b02ad4d4892b335414a8e558f8a3e513aaa7c4b7095a4adaaa2c03d10a14b3640792ccaa2b482c25b9204a59b205c96654f3889253ae33f939aa9bf10a40ee54b7902e4aeaa59c66503b1454e2ac855722a5529e33086a4a8870b6c9eec71b04814f669ec92bb095a4ad29ecc4c1096a4aca9eac721094d4f2e38984a6871b1c7c1c6424384d2090a9dcc06529bd4e8e0dd94b2a70f07f4a5349a383764e8a4ccc41b270d264e3829514931301c44c4499180e655124c6c41d296d261e9ec93d4930711b4ad4498180fe56824bfc0492b1d259603a958e92c711b4a79495b80e653aa4acc0732a9d02460fb8090929f2084a2140f58ad603d20e6c1b50399078e0db81e283d306dc0f4494d8cd24f2a419c8211065083e0fb820e841b07dc10641cf836a073a0e8c1b503a107260da81c8839706d40e5447988ca11e223fc46508fd07ae0db81ea83cf06dc0f341e5836e0792118c1f90461125e2338496845b07e4116422b83f208aa4a4c44b2771251e41093dc905f2084417449388ce124a24cc467093120c6410883091fb131cacc413b91fa04ea459c8fd1165229e47e88a6910723f4441485792b6215a490c95b12b123be4ad89209137256c44d485b91de216a437c8ef10dd21664a788589227253c489491f92fe247a48cc97f1231231e4bf88c690ff25fc43f4945931a251246fc98d11bd221e4cc8886910b2664442491b9332246a46dc9a311b5238e4d188e2925b261c4964871932621c2181c991060521364c8884c8f6f260c3db494593021eda357c9650d5d250e4b186ae8c57253431548ed928e18aa475c9490c55236e4a1862a910f251431543eb91da0faa442c8eb07d50c0e46d83028277221c09d4857910a04ea009c8570025215642a8012909b2134009485990b2004a42dc85b002556be38680730ab2521aaa8c06d2aa156b63329490aa3b01cca8e435188de0d42a57c1fd295d) (q (ReplayFast.packedGroup 6 0x52de2e385c10c91513e16588e4a70f4e1c076541d8332028a4adc6fb0aae256aa03c6e909de260a9ecc05929d9260e02a898291d714ac48f88eaa29b099c8a652c784f61bac960c33b04394afe0439434a56f0c6c95b52bb810a509a95cc6e328b1138e38984e2a56f1b8410641c58dc60712382c705006a049c2ab9474a56b143c3a352b3860a0e4a957c08704854ab63838065024a0b2c050947d0459138e2718350a5571c4c2738734a553020c8a652a1a53a090c358821d04360ca415682d708120ddc11e529d856a0cd410b52938e420902906c2ad0811480e01a812123c30184aa89473013d0afe19a82bea3bb01e405951dba8b24f8c39451d980ea02f449551d780de0d6411751d5926623b28dfc6f5043946b61828447072546ae31685e0a34f1ac4a0a51a58dd6086a8abc6370d4145562ce9576857f0afc10b51538ad62cc28a6c7150dd6452ea978241043a4eac10d51498dee087288fc6f7043543fe15b821aa1fb01dc05650fb88ce560c43950f9809a085a87bd42f0746083287ad42f041943c603d84eb0161434e03d954a9f0f013c27b80b09df310a44d4c66903b525ee02386d70e5225a49fa942f28b2515428a829929cd2396380825304590dae4348867285e22f41069455045a08bc20a8315051210ec44288e506d5154e03282532ad915362a686310aa5252e45e892b2a3a009c4d4492b8e1a01cc45e9533045924a6018817f0229243eadc958e90ef11241c9487380e255aa001c0032259216e2db91d68e7f1cfc23d41398082147c09c48518d12221c4a941398afa24ac49493f528ae04e2384c305068d043e38f824082130a543664101828e00c2001c0030212481c0878851014e156403684ab2a4e48443849487121a4fd413780792416040490484f52406563c43a90d690a3000c05392012416203440992112aca483a355d50b2aa1156e3a1847b817e0a5a087c10f24090406080920a821f000c03c94068203453c40595272421000e001912c81f316dc8ea40038006029e3d49212801f25ec1184003814e03e4001800f23fe4824905810909ea12ac90395af122a2314486870d00da119c08081232b7a480c8df810f009221d4aa080212402541c2ad4101821212ac90395af121a4fd42ac806d122a231427a92032b1e1c342338101240211ec02580ad2a12156e79e8f3f21ae483c402921124261184428447ba40e043e9fa894b231a0114a2785150a3a434a085c51d289d040612895a9075e2c92007c109001e13a4902400f81f24822001c0f9014e0424255920700ee21d4ade800f0ab201b423d8003253247848784003821211d403692070ab2119c03b88752b7a12ac0fc870d2b5e2434487891527ea21dc46290fb0202156c085810f00060b2ca2790ff0a3a43f43c5910088f711ec94b84f5252511ee0368559091e119c03b8875095607e438695af121a243c48a8877118a43ec23d84f521ea04048a5447baba2216c355400f801e4a542749296801f11ec232847500ee12ac0fc806b10e613a495e90f72b9602ec020855b2292469488f813304a2003c0c992a300960e04a8392be90e701ac0fc92c321f24aec77c855a88f721cc274847a90e74aec26f92b481f321cc8a681090bd211d4280920b1022202c90880f9241d21ce7c391ff021217a42478501095621ca8a5c0bb021521ce905914f10162044908920f2a52481cad7891129aa123c03685e92416202c8df8873231a4844ab3943a9f0f029c7c39299102e202c948929d22964a7a7c3d20700ee21d4ade855908ce042425595af121a243c43b8f86a29f482c40b9200a29b17a4084914d0a024adc03d880b28164ae28a6c10909be48128a5c3812b0d434e90682bd299921461ea955707ad04069fa806b03f207840c78191294604cc1a98231020221448a590f5008a434a8a5d58f007a469a8a4c46500d607e49ec485b80ee25fc87c80bb021607840c794a30266216c8d550fb80ee21d487d80bb021607840c794a3026646b442dc03d10b5448e3318838a23f01ac0fc81e1020e063c0c8813306a621644618230a1e7227c9c04f8780d607e486b80bb021607840c794a3026655148c64f8386e6064a77dc06f2a813be62ae94090e324b1a4d3c42d03bd156e23280bb2b1e01042ad88fe90eb012405647ff8e3250222adc875109a042c0999516814f0a0c053447b89ea4aca07cc71d2a3d029e08480a9048e12ac903827f014e03e48a89299254e11ec95e84e90ab64b0a23dc5592b8103e6053827f048e0424255920708f6451c8a483591f0603e48a6447b814e0424054920708f61ffc37c86ff28124a523ffc27f25221ffc94986d500d2091c2558817252e13a494a855912b753eca4347ff89ea575a23dc27f048e12ac23d87ff134e4a8c2ac895b2b52559c95749a7815213a4952855ba816156a3ffc70100d2091c255954106b2230c45e891312ce56bc40b87ff09d24aa23ffcf87256911ee034827f048e12ac26f84f508f64a8c952855912b6264cad492af25560d4c38b88110ffe4ab223dc0692a82230c48995af296d029e13f81090152091c2559207014e3bec77c9123228e45448a4870101f24534ad589a70a02452c2f486d5101a3e0c1a98193027a447c23d914e9f0720348ab95a922a6204caea9154934f09fc8a484f52b8503e627495c2814f) (ReplayFast.packedGroup 6 0x55dc2f7947e86df1bfc01d86d50c0217e49e7957686db0dbc1f0836cadff1cdc3bf48618cee162c43085bc862304fc18848e580ca2392b7ec0590919557e27b955eaddb011c3719576838306fc0e096ecadf7172c3fe56f99db2048477a56f7863e083229dc6ef0a755bd6039895aade70054a0a56f1a73e5052a45c273069516862d0822c9ebb3d347ae84af1ea5264e0398992a8ab011c3719454967f0094a454b2bade22cac0a88b3eade305640aa8b20addf22d4446817aaddb07f40298030a8eb1564a3a56bd8daa51627a0c4d92d790b0602982c09e7b3cf41258f40add7016cb2a56e9ad963d92b60c0592d810b0637882c104355b9e26f80b09baf0b2c2b18dd719d1595615c9654aa671bd4a9956e5940a034c53248b7916e5132b62c6f32d895b8e4af9454adc3014407656df85c2046ab6ec647037618d40e080f301da01542a440a584b6067c05256db84960282b6cc7070986093448756d786fa08f2b6acf8528b15b4e36882530e515b4616c807f023d5b3e32f841f10615b369ca8454ad971e8c7bc5293810e4a4aa94c4d10dae0964a9456c9919e23dab13c65f2c4d1c1625c8704932312f44c856c7834216dcaec4b6789be53c25afcb3b16ce03645af56c589da121210fc057043d2dbe06c8b6e8a7713b429d8484ad871b0c3bb556b80ce55aaa3fc067092d05ae1a2816a8e771ceca3f56c1837e06ec0b256bd8dde5af2b5fc37f0ff55af629d8488ad73019c12a96b8ad77093cb5cc1ab01455ade1658de8ad6b1aec3bb56afad5e082ab59c4e12b2d5ac6031819901395abe45d886d011d5ab633a83daad5716c41a9953980c60664a9c56a98e2a0902b53c5cb07255a9621c845483cb05cc0f256a38e42021c8a556a1867a0862b4fc0d9039d5a763ae87670d995a6e239846f0bbd08de11b8722ad33194cafe5697a7be0144b2b41878302061c018421f868a087ab4ac46d08e21522b49c64f2c755a463b2875b0d995a3e3eb87d90d994e463f587c910311d3e04a81308e9b1d3c3a69390ad1b1124340818903e15a2e3388e68ad131af435887e0927f4f7c335843103b6014424694950eca2102430c56510c224fab43c449030a07b2b42c76b0aa15a0e3299673124e1a22b40c5730ce6194cb3989270d1559fe07e857303d222a4346567d8d1a04b4b3dc88312b959e60ef93d90a9959de395849b0a0159d607381de87b707a4155c8a90d110a9e15583db054d59ce20d80d3039d59c633a8d0e930b4ca485684b326851fce47f89850fe54e469c88728acdf10c441e566b8b1617c42d456478cd6591ab2bc66b2cd5581e207964aa53741cc9658253253518a646f9656843f1bd410f45178c52145c2d3494f8c9e581c4a7566d8ed61522b07c3b52c1d59ae21881daaca7198cb2956698e3e08fab33c651128d5996144898cacc7164c0a35661884a4fdab2fc07f0479597606c82a8acb71f3c2c59635ac6a266ab2cc67b1ce5595e20a820707720c9ab2ac6f1043558360a4960caca7211c9fb4235846a08e41e956518f7e165aa08c37d01065042b27c083047923663788218916322c446c564984460b320e8d64927a60742342c64d0bf61a12b26c5fb0b51592e14482a8ac931d4432d8832ac8f10c49fb56458cb6253ab21c2a9064a237c466564188a658fe1f08324ac7b05242d3563b8a1a14aab1cc67d0d4958deafd88f2ac6b24cc2d45633847252923b4c7df26dd1d7e3b4875f0d9958c64d095f6ac3310bcb0c562f860a0d2ab16c6390a9d58ae377848aac534eec41755ed8cae2064af6882eac4f114cb12d3a51061588e31f854eac2b1064b0a56198cc65862b10c71b047d587e33281daac3b229c49b561b91f6263ab0cc8432c11585e33d810703d5585619288df133620bab09d3df0cd60af49fb561184220d22b07c7d3103158363e2834aac174b342a756098eda4fdab03c99f12421a12b02c657128d580e19f87deac0317cc34655ff8e3a1282afec14f039957ee9cc8946abf3195c3e7882eabef1f3c9d055f592661692af9c6652b8d57c614e8884abdf1c5411f55ed90be266aaf5c71d094957a6477899eabcf1bd410c55e59336217c40e55e38a2619224cec99d123e14aaaf0c89f1129577e02b8216abbb199400655db8cca0772a24c0852831479606b80fb03d25124823c87f115d410e8f2904700e601c48215047a3ca41e40379046a3cb018c032806723c9576603284bd0e1a028ca39849696472cc459481071645575e37595d5809a086aae9c13d00a205a29cec07d273955d6386822c925f1f843ed83052ae916b646d892f0b59235636b803910d2219ca1788bd01220834472841505120b3a047c0a3011e0292167c70100ca239411782ff0876221446a82cea9e30204acb5479806e55b4a3c94f0aba3168cae955cb8dee13b44c155c386260832ae0c89111920aa2adec0530435542ea859488aa5f1bdca9755b9916e0832963c057258d56ae340939a86231ef4188514b8dee016c8a555a980ae1bd41a2821cab4f0154243558789b6122aac1c6f700b61232ab7c8f308a955ae37f84bf00721b5ca8b5567852e10223a1c2ad0e860a5aab2c03b0145555e36186b30fc1552e01a80612add551613193f2aa83173426d93d4aa6709cc19e821caa5f016c2455529806a1bec093951792de0282a84c52f0a72)))) (q (q (ReplayFast.packedGroup 6 0x608e03f8083224160862fc9276b03f01dc0fa581d80ee064ac0dc44108c5606600c8192b02f0eb490a5815803e03bac09c04b06994eb62f893acb02305bc0fa580f82de07c2c06c97912e1602e04b86090365602632d8521106135be04a80971add601e83a824d217d60162b8812e87d310d41d3845486d30b341f48368b00703f433d9046b003012c1a357ffaf2a5eb2bfed7fd077a0e9c6ac57fd98320e945f157fb812a02646144e4b978231c4725809520a5392e5e083a7192537fe6ff8e4aaff3104c41754618626046cbaa9460afef212c91d57f590023df2143c40f050d5fce47884588eb310442078c7a8eaf55f40e446ad8eb21ab43ab57f1884e5c841a357ef8512034c2088457271623cc32588cb10821d241544287868e1024102828705455fb6ba197eb81fa4efab64d6c92c0d5e0e9c980fb2f0618940f457e99e923d1444257e7af3e5c02bf2d7131b095f8e1028348afc305240e681c90cb2034c6e057df884e0b0c41a834cafbb1144b8a841118f505b63b5816cafb725c43bec9790ef95f6620897009bff36341118dfeafaf19640e757d59a8203ec66657d388725d0abe8c2930811371e1518205069932ee6e38cbaaf9f0efc22c57cd84065e12be5c3a515455f2629192eeaf8f20c49e99704ac5b18b4b165783836e4e4c469978311215f16bbc812eaed7104cbb58456af8701d4058578181d65e029dfd3bf115d2346096886390c623426e3d7251b8d5f0625f9302af7f15c42488564af7b10fc0f44307837e0c1c9d457bb8cbe107cbd981ccaf1b044cbc655ed8f9e1804af655e9ac8a57a4b9f567582c259d2bdcc3ab2f695cde07d843f2e6d5ede898965f24295ed61119214af674f4c9d057b1ac0e5ebe46788a2af5b046cbaa9130af57526c00a9498af534e6c05e974eaf4f1f6c1a557a5a7e21d52bd1c15f02c200c2bd0c3c107523062bcfd3bd08ad5e769ca8456af3710e41e096cd2e1d5e665f983c121b55e5e9ca81e8af2b0efc1e08be2ae7f196c3a8973eaf271bec2d195b6af2310dc21c8cecaf1f061c0f8555980a25562201c3fd07e2100c084578d822200c29dbc1f1276e064abc5c3090f855e261a4834b00ae086a44dc89b11f15e1e2a884ed0a9d5e161838030af070b341af81e2af0319a40ef577f8cd210a44a681db129252ecbbec15f00615deea6e8015009e5024284577990c623e2bbbc6350c8e5b742a75775a4c2481c126921aaee744bc896824d22755dc602a850aaed3076cbb481dc82134f240848408aedf10e421a8d00aedb014c8d2576b91e64e64b83576980a203c2bb3c1dd03b60144a4c5765ae4a5d8e9de8458aec30964903575f81fe4512baec223225d5d6e89d9143101644e2741ccb52e023a0abacd721069d518614c913f227644dc89e8ef50e6e1b44906912d04b204a429094610eaa5d5e4ba88b8852310249e482910d995d56baa8df301fa33b2baac0fb01fe3472ba9d6cd288d5d461478118ae9f07c49cd807d02314836213832924195d3602a848cae97009c0c9495f92be08323dfc7bf0d995d263ed928ca9bb142ca6e8500ae8f01e411e574581860a5aba1c0fd0cf607a2ba0c32908115cfe06b963b8ada58eab7ac7512de95cf614892b4ae7710d49dd5739841a257c11757378cf207a2b9ac0fd272d5cce07d817103c55cc62099645131a26841f188fb08ad5cbe2248408ae533aa473684132e525cba87fc05321fd5cbe22c972d8782312ab95c8fb1dcd5ca647993992bf23a7ab93c63f0a915c9632f9672ae470ef422c572187fa0b0ab7bc32f05851f2e3e58960adeb035c15448ef91de234243bc30510ed5b4e21481daad7703fc74a56b98ada5ac606b874e8f071e0c3c286ccacf319a4b3c51e5887e479209cc4ad02714a8613192a0a70f016c9c3436f89620dbab57c4b72de9186e38096d28a2f186c28b567f8ce659fab49c0652d755a1625e96b8ac9b00fcb5755438c9a5932a3cc4c728f14abe39092aea55301b4aa1495b896e256a133c2672551243e261890ea977005ca5d56138dc25bdab08c56b2d25079633c81e4abfb00dcb58556b8cce5a12a80c42f2c25513e20b95fc811f00d40475155884e58422a9c4d30aa53e0e12c956a928b0194a2741c5807e071242bc04522a9050e0a18f8283730154a80413b837204ea181c1b910ad07ee0fd83029047208c4a247b790461edab4fc41b2d3d5c1620f9704aaf701fcabd52b9808e4ae2abac0732ae95a8637a96a0a8cb1324a3255d1808a5742ac3c0592b0d0afe02982bea53b09cc94e5541810a5502a67c46f299d53e602894f8adfb1114a75494d837625324a4c1bd12910c461998310acdf1bccb7e511f80b6447ab29c4252ca5575e335966e84fb09f4aeb53d5810e4f52a57c05b295d5a7e32e969eae3f197422a93bd2d3d5c760ee969701e1583620f865f113e4e640e6960d27415c6e32b8151083e0732b8cc23329495c5e33085850d3d5c562078450ae271964b3957018cba5c022e8c71d0ba2129ab88c6710ca61a22773c3c108b13b967738ee50c9120fe41f81e6a08f07a4823812eae1f19e40b981e6ae1b17d4346570b8cfe212435257098a1a19543155707882657e2b82c65f039d5c0e3ba816cae0303540e753cf809a09d4b2a45418a661504324436f80761b5437f836f014621a443393f528ae) (ReplayFast.packedGroup 6 0x19a44a694bb2efa5b4a4c6c98d1d51266e3e281492cd526361b48e0130aa212c144898d083a0a1c17c8e8b1d3e363cafc866913365b4c625827102921804bf05859afde56f41a35791af22103c22b88f11c020a24c2c586d88ea16babf7c3470dea0d2a1b4c21506d20a1c21497ef2c8e1d247368e011b9a10dc62583c12e2a23cc465960701ae05b4745584988920e42c0dc12524595cbe182972eafdf0da4b94579991965e6444257898292595abc1c6790be26122b99c3490de25e2283fc41d2bf1239e06593e686d30a1c21497df1a5a38041438c4b08525f7c17c981b01f641fcb998d8f115e22b446b88e706d23932b99d7331c990da60b8822307560da2b96c2231a0137ae07d907f2f06363c43c80950251369e39f8408850f0a1c66042cd80960592143cda7050e37ac700842b30d60b3406982892e5a0c14baa97ef1cd961ae333876b108137ae6d3842b050e211441d816d0e9237acc2a8e838836034c1448e832fc75ebc1544deb850e369c2158845107a192c41d874902da08546cb8deb01a63a0c451891f2c7637ca6d3ccc11d52197c6d38e0127166152b96c41b06920d2c10281492e595f861e1809503655f7614482a2af330bf4bf182a2ae5b614c0e456bb80ea02b26e3c0552959369e10a8dc71cd6369cb9288a7134257dc7314dc7884206d41438e0130aa106c14496bb05fa0c14baa8dc7112220847544dc781a6106c10a889d11925f846e356bb81a6106c10a834906960814c2997e0850f0a1c66042cd842a03cc6d38db301aa5e62143d86b0856209416682151c0261cc06996bb1cda10dcc3a83052e5a5f747a390db226261b447994ad0892232c0288286ae5b5cb473656bbad763802c3ac0d32f4237829ded3bd1dcd61ce10a8e011b4e3704208843717e661c622b93bd1cbd61be9d28456b0db436c898949b002a52b2c35c2cd2e5161a69d293a0b0cf1084c2d58638cb2618ac32c51d2571618e0a886010b5d6186222939aac630544b18585f878606c2c2ec681031207d2c2bc71d0ff50b362109857059a1114c2dc84508c55d5621d8e4c859b615cc2a8e010842211417c8cc102da41fc144841b01a63a0c44e88a311a621fc46782a330b63334baa82cd049604a2c2dc0fb059a04a41258d8eb0b334b4bc1d7831c993a0e20d97131d0516fe3f8858b0bde05dc2df485390a6028ac2bc7c530aa330475497b3af665c92c2ac2151b99614ebd782a2a0ff10fc69650779982034c6e65069a0ee41a412b907ea053049c8145851b05a414c90a8253246160ae6018df90c0206cabffc56d2faf03fc096421585ea0852a30c33f2cad395e6608de188221154479889f039e196474f483f8fe2162c147c679107d0856c1582151bc21db41474de1884e595c19f8de0851f0bac1474c3398425ffc64e428f842a0e6c17b982b084e0a3c9e388410c9630cc6b18c21193a398c72b80950c020544810911dabc206ca147c2f7042a0e6c19f911d08b223cc44f828f17c631c4bdc8d849cbf196472f428f85ee0854c15833f223a0e6c21398512e06116447b887f11e6227c3d487ad0f2e0cf41ea8305104a5f5c147950d037a5182147d82b084e5c0c3d487ad0f2e199c10a88250586153c14794610c725d3abebc3f90586032c6608e9f08225f5ac28c2f7042a0cfc88e839b18671164479889f1982104461986591d0544761ea839b1ac6308464e8e63012a180432c8151036640dc8cb8895016a183c27d889f2d1a46540e5983502464472c0ac87500926052c25c66b2cae0cfc42057ff82a2398abcad0fd10ea01e41cc4c3388223a0c0e6970102a230ca6f0c66b27be0af4420421585d60bdcc1588251056109c14c83130eda3784bff81bd042a0c14204950d30960ab41a4984f24665e5486d4215842a363a4b5c72912ea25aa10ac2f730565ff4bff8de124761eb43d48215245a414ca648127056e436abfed7fd2df2358abcad201007e1b7410788b912ea1ab428a85232cde48a26f0cd8f30560bdcbff8de12f2a11243b6842730a219acb2b950110820d143d494c9240248c4ba39830b0a30bdcbff8de12f2a1164479889f18963a7c66097b98cb2104472fc151039937862248d631bc2397cbdc5831849a4852bffc2f72ffe358c6108de13062342ac19cd63184260cc71c584faf2a358c1e18c20b09b0544b355801803a00bc0b257df888a118a10ad12b300201dc1fe8875015a085402597deb097109c20482ad068d5be61d683c3183159a6b7c8eb6a04303540e54e5f9ac608846f084491c7208fcb34965f047a5d1c38a8083204203fc72f53a7883e4e9abaec0fb2eb961262c5883eb08f12c48505845860a0e3ac21c0970c1206c2be3c41f0cbe5f1ac20c1f100fa4e6ac1fc42702c203940eb583d815a21d402581d6b07752740f658398fb60d22c1bc049015d601ec039082b05344ac87e8077002e0064c148192b06b01d408a801712c960ce04a83ab20a5408681097b706ba450ac18c0fb012a0f0c898905300ea60c40565631883e4e9c4539630b063005c08a582fb05e095412791feb05f4144124904eb05b60b4128824f20b960b690f825b20a160ae17b9728865f0cbc20458298d025d3a895c90b03d94086810912504b644aac00c42700ee6004056582784ae47fac00c21530015ee661097b91c71609611183ab20ed)) (q (ReplayFast.packedGroup 6 0x1eb416985490c724e6a1e5d72908560854079986b18f60a1c178875907960f1c1b4833f18320e6c22c88f510be1f643eb87c50ed65fec2238305104a1ea43cb87ad2dba102408482d705260b4c0768019002a015461983990e46063c24d85cd1852497c82d8125227130ce3f3871d103214146144c199866306481b43cb850e0bbc6f59729050e0bc43ac8447060a10ac4128215309e0f2c7a3858308120b4c9169791226137ae10a828705e25e64177984e98f70854b94842b02da37fc4afc0f321dd14fe215853f08c51d663ac97292cae057cb4b82871cae112c2158825037a4f24178979312be0bbc58c83d52faa5e3482991310f5a606a4afc2872e520bc43ac979327be10ac10a853f05de60ca3acc28718f65e4c3ac82c5042a0c4c83b895e98f7085463d87591bd531ee14394610eb20854be84759af420a1c73697ad042a1d64b9480f3085661acbd0979302da1164479889f18f60a1c72b844b037a209417787a906d25b8491890531c960cc4a6597e4a8c30bb4a3058759c9a57863f88ea498f72fcc63d8e5f1b81257e86d83d504e609a4140827f048e435c86c90e512be405a72bd7292bc24f7c10a90771cad5ff628a842b104a20ac1628333043e20d416b8409240248cc90a82d305aa1b74898923500d61cdc383822d117e25cc3a955e1abc20bbc1434e57af425e4cbfe976f1cad5ff6bd08e6cabc35e84b94842b104a0a1c10a97fd2bc206ec335965707aa60cc3d492311b1e1e8c4208333043e0b5cc189200b0675a5cb23816d0f4a5334a4c922d20a6049489855e1af425ff410a836907aa60cc829976f1c9661d4af04deba0ee37aabe8d07721b55b86be896e0b0b34424844812122b9522ea45834eb03360a4c0c80f0b0ab103c1545835a91e020403a8504b05700540b2573388565ccc4204a5d93de0f0c52e56e1adc26162c14c01f002a03c2c08c7fd26395fee015801d01d95fa602495a0ae535e84b9457d5889660f4089807703d939d6751804d068d0f2e05a984f0795257e47286d70072257a614cc290c12180473a4c29988217fc61457ad85de0f52bd0c2f1050d0f2e1e59052af3303cc6ff90daaf275e4cbd08e38af2739b41d38c4aaf23048c09290db06d2414abaac25121055cb624d850885930a4c07082c8adf310d422856c981e2077ab3ac6eb0dce0d32a91c27d06995186b7c8d59075e2f8a895c6f30aa13a8e1a397ef04353a0e41495229bc306140bf8030865b10f4ba14287842a0a1c19683c5078e0bea6b7d05d20a209348274cbb802a04621e5d7fb1ade2f8a196c287042a0c4c1968cbb048e09a4140827f04e60f2c9ef8de10f5a1e8c83b90d921ca405c86b90e121ce00e436b820d09a250bc4b4861a9bc34f7c215821502da37fc87743cb842a0cb421582871d061e8cc2583cb050e032c1cd8e0119825d546f08e6c9d0710ac29f8ea2997732ec1e5c28708c20f2a6cbce4d1b1e088c70043cb850e0f2c196842b042a0e6c29f8d971d465184af0912b01a605b4741874910760cfc8688c4b02a202546c254619d4611740b694611bff37fc63d80d51b6551861cd8d97202e60a4ba390d9306a432c07d972d2fa93d2600b80ac9d4705b4079453fa8c2575a196c32d08425ca2196c215050e0c4c196853f1d46091c42590ef04d20a0413f8273244e4a0483392130e021b5c0938035041a49aca1787a512d24a1439482a1012e2fca751c28707aa14fe1968215050e0f2c29f84451bd63d243169841047a3a8caf0812701a6035c230922724d644ac3d586692502094c6bd4ea3865a14fc222828707963a8a7a4cdeb03ba3d24af080d322572f0404a8c709e931114751c4613052419a6f5c46121dd14fe10a8deb1b9a035c74593e720ed0cb6143831301963d241968ea32256091c4258269050209fc13992272502419c90987010dae00e4106942f12d21ca425584d1099649ac926853f2b4d44ae65d8ea38c5a1114bd4432d865a5ca265dc3d5050d306661080951ac50da643a8049003e03b2196c0cb1e920a1c222832d2da60cfc230928d2f521a043fe860f251e201c93b432d81963d2414383cb088a44ac2309067183208540658f49050e0f2c222912b08c2419caf081bd1c0203cc1b4832b065a0ca48d1928d242632ec3c6879f0a8a1e949449281249a3a8c9354cbb850e0ca490982fd1c020a247bd8f77042a5d5494297a9053e1a0444887fd113a32ec94743699efa085420480bf01da00540288053047a0d3c1b49226abc32fcc04a8d349833306404a8d589d47131412c979299771fc465d8ea286d31f141b4512ba256528603b88749e9308546f58e6d2f2237326f5c215050e0f2c7008dcd18960a24754841d1bd634b27a2d6c930ed37fe06994a09bf303dcc084d979902365c6018d411bf202540a897132bc260aa4c6c7c7109d1cfe33484292ce90da66ff82232f6631c2143d7ad050e26343358825085206ec10a965727be5a5c0af8369060a1124b4693c908121cfc05f8841052e1f5c36286bb00621fe40c2839286d36154143898d27be032cb2b814906d210a47009755051239b420798772f4223cc47a8f451e925fa4138885f2f321f146258e4d1d3e18040d78363103161e62c98648af5b0da46258e6d07825eb2c3bc40f08ad0da64c6884506d161ce456977d84e206baa5dc4290376) (q (ReplayFast.packedGroup 6 0x43ea494c07d12516436208990cb23758c46935919886e10d46ed58cd88de07fcc665917a132130c8595915883a20bac89c02702c9644620d81ceb21f0fb41c94da9883636a2ad2c1ff2b496436abe81ceb2171ba4c6c5909943a1f3c51159078cea19c4694589581f66252c82c67516b94f4e9e99644b20710e4b8759018106528aa2dc43928b55ef607d97bcb1ff007c00a80ecb1fb1c8436658fbb0520772c7cc4d116c95d362a2974ca5c3096412592e0b1ef104ca1f5759aeb2121ac7ad8d331ab4264c6a90b2b1e70fdc1f68348b1e31a34c77c52d08b163b6013801901e163ae29190e0b1d319ac42058e78a0a11b424086cc9b53107c6d458e5812e06c2c71c4cb264d5cbe0de972eb1c354bc15b854cb1bf03a4bac854cb1bb11cc36486bf0ff61772c6dd7a303b5636602a848ab1af10440e758d3b1a64cbc2599348b1ab12c485158d3897e132c99058d18c9e193472a58cf8de21ddac66c7212d39632e327864d17416326a188485112e1bcc1a658c78cd64f7c05e971ca9ef1bb4a7b8776b09710acc254e658ca2193473258c5a72a61dac61cca11cb603545cc58c1997217f45e258bf8ca6193c3268ca6aeb3016cbac571f88365c7ac5ed6311d0d62ee215968f108162e63338548ad871ad4b6157cd88525f341a5834903fa5e8ac5bc6690a91314606a8c509a7710fc69d56b58d625ad2c5ad26124ce204c9164a5d94ba4802c59c017002a0452c58c34d0696109c10d4291884e0a42c57c6510ca6193465b57c9af924c12c56d26d243a094491758aba6824d6425f90aab153480415092328ddf1bbc242574d8dde5d32ba0c3f707da0d3a96bd131245a048c86d5299a5324b5cba090e0987f181c61f57418242416296bc123024a405a953c07b009a02c294cd1372196049c81142ab8cea0aac0f34c5981ae034c62c529188725e5a61fc5f30bf630fa83ec3352e8141c65ed83a917b941a6838929120fa093412c9068a52341c412d825120d141f68358253252141c6838907d04920954834507da5ae092c8465071a54e4a641279070a0df62a4837824d04b241f2837d06f04a64a5ac54d2c32166092c97358a78de61f6abacc42700aa0164bac58a5886e61bac51c3fd07e20d3ac50c5db03e15fce9c997f28b2f1af42cb589f80fa01fcc224c7781aa31dac4ec0fb14fd626e21481bb2f0b4f24bc28408b1331af435887dab07307f4101983897a3181c2fd8bd0b12f1f14c37c41330de5fe2c1cc6cb0d7260e29ddd70708264eea454c67508721a2c45481e8afdf181cbf75895887e5ab2a6dc70729b5624e06b967cb1231944327864d1d095fbe2fd8c1e87b719d421c83daaf4f0d2c3dc97ef2f4d623e490868cb11b181c40d55ed882657b2be2d7c508b15d2e00f974ab11719e40bb81eab1131b2435b87e0b10f10fcb8748d9a23e2364a61854c8eb31f4c3ac58858bf205ccc39970eb107530caef81d6b1030ebc0d8539788264e5abfec6f50fb93a76bfe8e9d1c615ff63e897fcb0ff4c348868127212560ceb7098330d9961f603e818ead93009c00c96c8914b22946ac8d4f073a358a7a4c0751e92045a65dc017197561ee00b8015022d617602680acb09f009c01081148f7f4ec43df8648b0672cfc0158114af1f1a04bc75781885a5e02c18c24d215960b607d9046996b053c65a581b873e5ed2bfec7cf1c515fee2068324afcf10342078d9cafcb103422b57d5882620c2be8c5910c91518e38e9462af4315dc09854fd82aa59aa442c289082a2212419c4191065369e35e94fc8793005c0138168862f595cb4b81688623591caeb8431104a06ec22297df27be595c1e4831105da0bcc6d342a59196221418b82a48c3f187c4185703885e5c0abccc3b32ec6513abc8c42f08115df69c197fea7a34f444799733876a1162b94c6f30fc11d6620b87591c955b86014802302295b76013802102313a763e98e9c86470bfc19147c389ca02ba2cac5950f855856013801901dd05f601380ee82f31f5432b81552c2900260be800902f155ae20897e6996b055465a54cb9c964f4cb0254a1876655f4a27475982b21d621e5c65f079551863b58838a7cb10d47264881910211627a3d3931e8d4ee625e870d27714f0623684712ff655aa8a4c0fd03c941de38986cc862b1124c2e42a3862a0a8a7a3c8f12e29395ebbe88a087970f2c9e04e4b882e19640ac81cc9bff012c0b14deb8fa25eca63dc7cf2f6530ce12c93169833016c8a448a5914a38241d88e38914b0e7c1d28e108eb34f9419243cb933e2294a2742878032008405642158052006c077400f842a0a1cb94882508561d641828447001e06ec335965708120a4cb8e83cb067e61aa1e5c28705de0854b94842b001e19ac1438759088e0c1441281bb08120a4cb8e93df2cae5ccc10f83cb309e4804c1987a905ae5ff452ed83124610f2eb2b83050cd65ccc10f842b088e20940dd840905265c740af8e8327925a5c9ef853f05ae61141e597fd2402485412594a120a50f2ec22830507222974b4780310e2201dcc168d8e801f0a1c3ac8447060a0d4cb94842b104a085463d83cb20ee0b1476c84090f461ea43cb87ad05ae0b4c87390e521d2438486c90cb0e021cdc2ae806b001e1e021e5c215050e5ca43ac8c7b088e0c14215882501e6199c3b583cb037a102414980ed00aa) (ReplayFast.packedGroup 6 0x2164abb94590caa5c24476813b2ba2208a7d6cf1d1e9600141238827104a205c406881332c63eb29c3c8290c8a101c31d86331f963ef423794629f5b209cca78ff32022404c7d185cf120201943fc900b0e3a3f644ad87ad1fc93c767a58f1d270e205c4098ff29e3b3d2c78e86f71fb6655a78ecfad1e3a656c37b8f4b000a209c412941d0e2e173c3ed824707ea1004a32948b05ea52baa32c6f700b604f4246952f09da51944098fe4a8cb12fca3289671026402c382861b1dde15148035465917a515ca8e94892b5e0d4c2ab819300fa3c22a0ecf4b101a65c49c3c6f71fb7209c7dcc8250fb53eb637b8f4b104e20943ed827510263b3a0b5c05b02d53c7637b846d04ea3d2c4148645080e18ec31981fd1e3a3b0ca318f31901a3b4278ecf1d1e623f543d18fdc9e633c747a586f708da20a432284070c7618cc0fe94631e621e8ccb44f31901a4a0a78ecf4b000a3c740428f310c761bdc0fe846d0c6620a4322840728c62034caa8ff49e3b091c7a5995b0df200147cc8065101a3f6c38b8fd71f5a259c4b688bd10da08bc4a283531e0201f4a8d8fd109a606ac2a9808f1e3a3b8c15b80bd270d3eb6799861a9e63173426d94189e5f209440298991f6d3c9e01a812701413b7e38e87f8800b09d4123882707f610041c78277000a3afc7ca8fb11e6201943808f271f723cbc76f8fa92b6225b47d6886d1f56256438e81a11006172c7d74fad8e0201944b3896d117a515c436951d092e05d44ac4edf84ea3afc13b8fb11e5e1c04032824710521914203863b0c6607f423686f732b6518c38b8fab1f6a50744b3896d117a515c436951d092e21ccad981751f5e155c0478fad2b963b7aa0ec2751d7e09dc7d88f2f048e209c41294651f6e507410897fca8cb1c043698728a83b52bc1fa88250802087cbd34f2f899612fc7d48fab0e3a656a793c275000a3afc7ca80651e6209dc7d8824729ca230c43682f51e4e12ac265952f1f513c9e4028fb7043e3c6c01b941c9227148ca2c400584ee091c00289131e4e3e7479a806506b6067c461886d1e5e3f0c01d80a3208713147f08f3b8f5a400a797c277104e209437b88090fb63ff2793c80d0009244e13b8275101a3b22002c27708020fec1c78275048e209c002891330ae3b42489c46f1052191441384070c7618cc0fe8f271f3a3cbc7d28063033e1c74a31995b10061bd47cb85cb1f4625647cd891310d13c9e03283590e3a3ffc79d8efb033e230c43689591f963c9c799c4ab2a5d2566265956486b301942378829104e07f4cad86cd0dea0d64cb888030b96209c31d86410ff617821acc359104e3cd47ff8fc31ffa067c401803b0146172c4348fed12274fd4a324359904e0d647ff8fc3100613242e58fec86b3209c26984cb1f96507c7e0400584ee10041fd838f04ea091c489995b000a65441ac84bf09963ef21acc27532ea3b0a002d043104e00143fd8ed0800b0d640028f3286b3209c3fd8f3a800b0d640cf800512b23bec7e94005904e230446194d510da001405185b10076200c7e54f33904e6582489c275208609dc20083fb071e091c37c89131f3a3af47978f991f4a12fc799886728ae543a799c19f097e023c0518edd006e0adc78c821f32ad244e13a904304ee091c48987171ffe3b4479d8fdb097e3bec0cf88c310da3c9e04780a310263bc401b9011056e087c793491384ea410c13b840107f60e3c391891306b23cd43588827104a204c3ed8f3892271be413b8275048e08bc46088c329aa21b448987fd0b6265dc7e98f331d86067c00284ab099654bc7de597784ea125c2559975097e54bcca85975895609d476484b12a5e3b02cb9cfcd09663b52ca9d9531f7265c64099010b2a72034ca9596f9fce65b64068facb2d720347d459699f76203480a59678b9a5122cb2d965096e130c7de59659f9e12c47df59638dea1f6acb0c7fb1f49657e38c8786b2bb1ac43fc595b9052209c0fe846d0dee1b3236cc6d90b36147423c5959901a4032cabc8131f45655640b880b1f71654e4028fb6b2a33f4c7e184b31d91653e36a86d31f915b5628e86db2daa15fa342c4250d09653603c826f0161099603c804d04ca02c2ca5c697296d652621181d6a90f12b428e86db290e0004a2c47558e6e0a843aa59478676530a2d0c7010b4165166b7825904a647faca1c52d2df165060a88e571cbd64fe21c8675287d64f607e8573115164ee1d496f8b27319fc22281f0b26f00ec36d9576b26b010c370820eaf975f2c854932509924d32be5d7cb216e12cc99a57cb895e12f484f4ab194b65f2c558593380ea02bac98c2772ed95b6e01c96dab25f0adc88f576d856e5db2a42c70d290964b690092150496414ac95d79f270160ae010982ab2531084c7984629077109441d59278c0e1a32bc7c4452f1d20b60b8843d05551a16423883c8a3717ec3e7865b1042162c338868512a2254c49893990b4a20bc41683dd0a36236ac92c4550a5a1a32c91c425108a05b2c90c39d08a5647e38984a08ec31d8495a5601b1de5802c45c6710be61a22b1ad6050faa58d22dfc6790b7d408632e902086df019c1b7568580725a126d4c4111b515f7e21e988aad33108cbef56138086584a2cac4172d310c3e1878594b23b00e4903436b80860daa167c253059d235612988d4929701f44a550fb80e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1914203863b0c6607f46728de510224054a31950f29163e6c30d805f1f81379676790110c36522c7d14ce590b21c943d6941c96ff08c47ab42658462551413284fb1fa22dfc40b8faa96ff08c405b88111fb1099602687790d5e0014202863b07f60994be180b11f323c041728077059637945bf81f501fa3392aa2c0051fc94f8e002863b0c821c84aa480872a8a0dfca0a940909c2178202fcec709c2017a9ebc9731e31410e80388052a1e4a0a804c7a50f5a40227f2c4e5254d3f7ec7e93869e7308c47e797fd1fc23c941188fcf2ffa3f8423788290c8a101c31d863303fa1bd4a31885932dd3cd64148825319d3c967f2880510223f9ca878fde9e435e941b742319e4208c47ad4f219e421e5c7be4139b2c23862036c06d0ab2048c09c4f219ed208c4cb08e190aae3d4411899611ece14747404e998a42048c2be4e199052209437882b90eed1e1e3c38fc6922701b42ac95b290af042c9f186ff2b611dee3e78d7086df010448942319fb6410c3bd85e920ee1dec2f4904304621eac24786af000a0dbc42b8e191ada141c026995510221bfc79288fd11fe515c79c4e198b36167476799551e49215ecb89042871b2044cb142318f560e347e1877b0bd2123c42b85070d5e20947ed8ffd27ae20542cd88071c323ec47ff833b04623c821c6c8570ef617a424788270c761904408880b1fb63b3c8088253071a3e8a42bcfdb0ef61eacb5f8fc31ffa215c40a8fb090af166c36f85e9091e1abc31d88250c8265547908857120a222cca785df1e6a16dcaae87d11d31653e026800521f95afe3bd804d0d5e001437f994f2d7e3f24cb48f3990e643f479c5971ad7e658c3bd59698d5e24349fa88571e4a6554cb1c8171f6d65560029974ad7f20443bd4f2990263eba3bdd0431e521dec7ddc7ad10263eea794cfdb1ed93b960338037034a028a4c6c0050c8a18ec31986410f4a3b923bdd9550f561abc002997110b21dec7fe90110dfe653ca458fa3131a259c394825332d23b3a4c6d48b1f4601cc37f88bd28ae125c2d887fd06a654741298ecf09f654423bdd955202a65c43d586af1e5208c4b5f8f2084633f0c36f948b1f3a01cc38681f908ce20942d195d111fe22f4a2b9979290a522438b85b11ff61ff41a982310ef626347504f29a9163ca43d68fa6ad7f1eb4cbb548b904e1c7cb5f4f298f5a088442c994f0dfe1abc00299771e5252142d887fd06a665eca8e825332fa65fca4593f512d2658c27d8610b2ff65a4760597db2d23aca794cf29121965ee45f8f29a7ea3ca2cbcc8270ff21fec2d8837f290a3e72cbbc7ab0d5e001441392c10676577c36786b10de20f4c3fc837f0b6265a4cbb8fc31d923fe47ce803b290a24349fa82b728b2148c77459779daa3e9c1298276b2c7658c3945975809a0ceccb9c28702d165c63d68ff69dcb3fbc87f8ee49fb71bd47ed5955a0861eac3d69954b2d313ec05a59639daa094c7d359558fce507442c99689e53404c7e6948b1e514b0602b92c0aedb20147ed8ff2a83b400c40290129f7f263447f435b849e0d6a772c5231dc91abe255941d32aa5db4a1886af1f7e1e9ccb94fbfb2c612e42598fbeb2c73b142568ec08d5f5074255976d28621abccaa8ec31f7a13147e7995f8f4e3f72bb6d955000a5db488f82b732bd5db6caa9961000a191431987a52eda1542cb0c0050c8a18cc2a582c10a91657e00286450c66657c88f854b0f3a1542cafc6450c661dbc3d5854eb2ab65547b15957900a3b42caac6af283a3d5c25f8eb8a8df51bc76284bf1f9d507625580050169410e3d58f629e773f4c7e184ad1fc11abe25580050d5e4a9c82146af8d5e5ff4255941d1f8650c479d9951800a191431996eb325e153a79dd41d2ffa3ceaa0ec6af09a2134c797cfc132b6507440688051e5e21647f287ad2025507631d846f03fa18cc4148645080e1bdca318fe7202b1eb480a4fc1904e3f04c7e941d1f9563f640688051f5221647e450438d5e3ccc76046afa086132c25584c30d5e3b143d68ed48d5f0014953405f8dea1bc435886d508ca0d448d3805f010a021c03d8eb51d7a3b1c7658ecf1d621c043cc8ecd0e6e0b2c357950f1da11abe0fc87b306ce1abcc2bc8c50461410e00297fd20863b2425592a6affb07f4375813aa83f209c38e941ead4f5524b5393d4af4f1e547ee570980c6067c4ac55cb9eda204c7a555998a165052ab2c03b021525ce414882708de63f23e5c9730f961d4a002c26100095496a398492aa37173ca7fc8272ac5001613980049f4b53fc7cd88591f46543c4028fa4aa1f209ca0e54ff88de20a432284070c7618cc0fe880b1f4a518c37a88111f4553964139856a91712c4ae8546590b23b3aa0ec71d0b961fe283bcfc910223f02806c6d5099654927d6c80525053cc62658fbe9e3b20148064edf9052657a42cc827104a0cf4bfe4277904e1fe43fd85b106a6208a002c00504ee3d8a411d599290904ee414882708de41da002cf4b000a09d478e8fad1d7a04ec760458f8a2a157e02982b7293104ee13a813b1d86205c76385cd1e62209c76f413b8e0209d412384b12b621b542588073101a3b44232870103f23aac0b7881f12d2259c4b693f5117a515c116822f092e56cc162835306aa16c433b94ff1d9a264c2af877b1d62258403e949d1256163c75680b90082) (ReplayFast.packedGroup 6 0x12b4a859864871b198c3424005800a09f63d68f7c8463107cb13413989be184a059c5590aae3c22002c00532a2560a02fd00f0aae3f72002c6af000a07f402f856732c202cc0458b7f2ffa04e411892930e42021c4b986cf0dea510c16c94f52812142c2e585e904fa3f0428e9565120624b41c68407201615747854407880e157478e4407900a3c321c6cd750afa0254616427d9f863ff47fd8f051ffe119401d851d28b21cdc381855d0f66241c5698942846304e45bf97fd0166022c02f856732c21abc1188fc31f3a00ec36d851d03f20194a2c88ff121221bc13e80a1049e3ec442c8ffd094a3fec2038707071912963cb9002880f3c147ce840507f63fec17282cb0aba37a21c6cfc30db611942b38081071a3fec39b884f0f663ffc38e950f2b310e361708ede84fb2dfcbfe80b300be159ccb08125024e3c142af8ee8846304e4059805f0ace6584357800510521b441188f9704a6186c1ac8967058a22f413e85211dc243fc2af86b11dfe25143c3427d96fe5ff4059808b00be159ccb086af000a35a428585e91f8108c602f813916fe02cc357956527ea25a430d823104b63e947ca42318d5e02cc09c805f2aca4fd44b4861b2b621bec7d387971f4104e65bf97fd08de02cc02f856732c21abc0028829104e07f411881391f8a3fe401d851f1dd6014c13e90050e321b3437a9007071a3e7c12980650abe0adc7838217024a028443493f52ba2204c791833b1f650e3609c8b7f04fa40140028087288509f609c8b7f2ffa3fe40fe827d1f3e25cc37a900710223fbc04387212812172c7d6427d8272017c1188fc50a3e3bac5bf97fd1ff202cc01d856732c21abc12992ad0abe3c1a118cb7f2ffa017c2b39961071a02cc0458b7f2ffa017c2b382310a1665840028d7f16fe02cc02f856732c2096c70c8fb310b2410a118cb7f2ffa02cc02f856732c21abc0028d691c323fe412994f51f3d02ce05982312ffa3b0c13e82991f7a1bac02f856732c21abc0028e1921fe3f5477186db0a3a0dbc48189752a7a1e4c7eb40b3846202cc7ab42658aba3c0209cc05f0ace04e2059c05f0ace658413284a50166386476540b3816611bc02f856732c2209c0fe8fdb080e2044405900720223cd438e875e880f11bc4148645080e18ec31981fd1fde3fcc378880528c63fd2059c04d000a02ca252c26500be159ccb0838d9c323fe2132c265071a12947b140b380f602ca252cf6903fa209c414846f0e321b3437a807b009a001425280b389d202ca252c4a50f2e3fda252c8110f2e404a1c6c26508de20a441381fd1d923b3438c86cd0dea0d76767880510223b44a878ec684cb017c35780050e6e09947648ec10da21bec28e835d1d5a243cac788ff120625d449687530b1e3ac41c68ebd05b24a4a1c6cec108ca07e4128884f1d7e1f1ca32435d80be3b0428e87790ace6584002840507f643fc2af86b10dea3ac4767855d10223b1c1ae9409010e3af417296b686bb172ccab426584ca0d7435886f5094a13a41c690768b1f157474c438d80be159c1ae86f504ca1de43a4863b0c66209427487af0b1e0e3423086a11095163e02f851d08ca1bec36887370ace658435788251fe6163c23c8ad91f7e3a122c7c5a31e3e6554794435d84ca0134002821b056e08c40fe8fdf009a001410d82990c7611bc0fe86331052191420394630da201ec02f851d2a7a25dc483958f02163bc4022880b2eda3b5c274897c84cb013402f87370d5e00147e186db0a3a099410d90ff05323c84774426580f61ac437a959d1ffa017c7e1851d0db6119439b856732c21abc7f6859b0db22b6447f8265109e1c1c38188151f3a3ffca938fb084cb166c41287c71d09017e02f8f39046209947e9823132bd099602f97fd1ec5017e79c805f04ca3f1c3ca8fcc84cb017c79c826516fe551476687951da9099602f8f3904ca08c4bd38fd684cb017c79c90090d5e001413288590f32402c412835d1f42094c30d881112d23fc49fa84e10ef664da1aed54906fe3c721acc25300ca1682132c05f1e72163c3cc84e10e4a1abc00283fb08023ed412d8265284a5a9c1c78f371f4235541ae83588b1f017c79c87991fe2205c7da42658e3a656202fcf3900be2dfc13286fb20121b443578005104a163c3e493f51bca23f42f484e11e96096c6b887ad1e5e00ec1b796bd0ea234c415b8ef291fb402436882310d5e07f4759825b0e52259c4b688bd10da23f47e486f512e64e1c1ad8f9691fb1b44357803b06de5af447e8ff30dea263247ec6af00765af428a825b035623f4b49895900c23b74777855f1e153b7600281fd0dea56a49eb4eb3800a3ea47d78fb711fa56a478d4de59e72017c7dd47c98df61b4435781fd12d21ca430d825b1f2a25cc37a8fb7102253d42708fae8b1f3afc4098fdb1d9d017e5bf826520121b44357800500be25a44b393f5117a21649f1858f1d823b3c1b795d11d5a1f24759458f90b24fd480486d10d5e00142c789451f2e3e8c1b795d11dba3c643e4c2b7328d163e804877927ea163c37d87370da21abc6f281f904a6019411783530f9137967cb8efd06de0204a4e8edc8b1f1b44357840507f60b1417288e51f2e0dbc01d8edd0b1e5af2672c2c511c91f269fa90090da21abc672885929ca3f2c8088465326e1f244b0405f90b211bc80486af1052)) (q (ReplayFast.packedGroup 6 0x3645354a1d960a154450e4ee3a0ce092c9134ee1a4e648bc18d92089dbf60bcc964edd92a64e64b02412b82de06640fa80f702553a66238846d2cd935566aa85870d4e210c76a44738cc6209423884731d313b5e9f096689dab263458f4e99837a3a62767c0ff21953b1e4c68acc9d7f03f48a24eb38b6a471a6b4c67d0bbd35563d98ad091fb1114ad547b391fa1ecc6b48eb30f523552759c7ad11f935a63d984c1098e12bc47e846f0f521eb49a148fd9ad21ecc47e846d05063acc25784bb26713ace237846d264a131c9a94de58cfe19943514d5588de11b46aa9323099a4c7a6aac4bb096a4ca23d9c8fd08da35a46f287b305063552742c6630cfa1a7a3d9cd6911fa0a0c3d6936d1bca12c423688fd1ad23a148b484ab003a56843cc82ef25ba4ccc2b187b29d3319fc3244e85804a35a40158e1985de04626f2c46f08da4c846b488fd05064d2426193410f5a4d326b4c01d004a12ac05888fc9aab355499384b126b1355625b84ad265d31a6ac085a691fb11b42378c6911fa34c43d397ca9a63634c25e84d309924c8a634c8fd18d21e9c6aa846f08da34c45bfc4af0976426a47ec8fd16fd3556237846d31a934c684a8c6f898e4292634c46f08da5f2a5bfc46f08da2dfc84c90a3095a42aa5bfc46f08da2dfc25c84c526412dfe237846d264e12cc9a04afdb2861a3253ac15108e211b472f81cb0836032c9f78a7495bb2bcc2a88a169383112c9cd498d8aa220ac35b86c915ba263433299092e91263656e846f24ba27044158551131a1afc35b802f004a11c436484730c9219f433f87f90fb6063c947928d23a616ec3e78afc95bb1544415898d1372270456e4b3f8cc25a5256eca9712122b44237846d0f5214024e0c9b910561adc23786c91efa3d5c7ad87971ed2155c57487db0f9e3db24dcc58712122b424c6c1bb0d6e1b24c8487db1ed52426237846d131a26e44848f5d1ea612b42cd49b988de3d5c25884ad15ba3d8a484c909131a11c423989b913821a4c34c8648938311bc4e08add0af926e623884730d2a1a6c3244909931a11bc92e8909095e166c93b498d937211bc2368f51249a48f47a684b5152e49022a8c551095611bc236898d15ba2cfc91e9243097e2dfc82a4b3f8aa22cfc258898d15ba12ac259905d16ff009400e80ae967f15444c68add095611bc012801d24a6132c057905695bb1ea43d5926a938313042569250931b15444c687a912112636237846d131a48f425b9242931b12b42619252921311bc236924d095a497247ec8fd08de11b448449458996611a484c909212a12d484b4909898212bc85048fd899223f22ced3d32d3d15464848551138116662cc88da8aa326342a8859b928a3d647ad8a9724d515462a8801d038600ac568859d01de263456e89bd01aa161c87045518d9220ac35b87db0aa2166c57fc7cf24e525de22581f09213263432f89e312ee2424568846d12a6227c9cc97052d9e032c3a48a418b0615324bbc55112ee254c44f93992e0a148cb674977931a197c4f14909931a29042a8895312ee2b722a8c98d08da48fc2a8898d1372270432f9705113e254c4f145519392032c48487a101aa2b442c1855093c71a3434585fb167d15464c689b9138215440e1882b0cd91546238846d0aa2278c4cf892114831a342fd8adc93c7107cafc8adc937326e4484846d0d2a1a6c7a88f4d276126e6236923e8b3b16042ce498d95a226344dc8a4108da278c57f8f51249a3d3454bc6990d264ec24f1c82b0d6e1b243ed89e293df228449985a693c711b43e79248937326e42b58ae92c62279a4dcca410cbe26e44a989e316fd26e62b3846d113e5c1406593992d9e1d242a68ae6931b2b44520898d0ace27bc54b8aff0cbe2dfc4a993992d9e11b444f970501961d242a68c690ace11b444f970501964e64b6787490a9a26e2634c57315ad2dfe2f48689167f19cc5744a978ace167456e49ef931a2b444bb895313c7278c52085e90cbe58c44f786890ce6279a4f1c5670b3a58c44f14a418ace11bc236850114822a5c364882b0d6e1f6c23687cf167e166c3d4936e967f1ea499f4a97803a070c01585670b3a03bc23689bd15ba03544c690dc948329044e0c9c129962bfa2cec6610b3927064e0800f152d2b6629092449483159c2368b3f1482254c44f939915b25c149d096cf01961d242a687cf15b92cfe3378675167e5a6c23798dd0312292259fc6730ce22bb2520c65f0d1217ec5204ad9883e227c9cc98092e092b4e5698ad70af226ea569c5730ad626e2520c9bd0ae62ba24c6c51f0a3a5f1a4bbc89f27324e9c2d193a092e71f140a497ba928b1a747bc892d8d3a1a4434b8f7d27611676238846d2d2a152c3a480cb2f8d166e2cd859d2f752426236924c91fb11bc23684cf097a4c7a42cc557080d1f2659f81188f670b2c542447f8b4611fa1bbc0492ee10dc61bb83708f0f05540a78c6e8ef73534634815117b11d7e03c897c8e33048404e470780c2049426880a08db3018c36c4555917a515c2aa822e8e071b5c39446d98072067c12a80a28d5f02ec09092a886df1b6c1b7457d8afa49b492f84b724a116d62da91c50b72496a2dac5b70b6a4742342c6852322166c8cf46858b3e1674924458fa29e48222bec57d24c212ec927457d899a12d492944a595de29040838a86880f) (q (ReplayFast.packedGroup 6 0x17a408f80250056159c2a8860b003a11cc08b8794803b159c00e847108da00ac56e856d1426500c59f876f01d926b64c28b19023e26cc4d789ac8aa3261458c89b1141a2b042a8856d159a2af4b0c93c0936326144848b18930b27b408f8ab9136228a44e789fb163e0f0432898ef1309273e778866f139e257447d8ee713f5273e344868d0c9e159c74c8ae6938749944e1924e936b19447d349b195c226c44f68653136a4e024ded0f312a526ee20683b308a9263620994c08f2b26ec5568a1688df35543ca846f131a166c7ab8f690aae2bca4dccd55131a166c4dc8af29363047c55c49ab8c6618ec352402f805e00940c7926b23a626e47cc8a3c8f670254097464b8882192a35fc3c5230515d691292870596450a08fc2f7023d110eb3d8686823f1afc08f8b190aea1ecc329844312a6227c4d589b10836397c4de49ab823e2c64329844312a6227cb398a788887047c58c84430ace278a3d9c9d5139e26acb4089e68d93227c4a999268d7f15d451446b78836397a325c3c5256515d6786864b023e1ecc58c84430d6e15d435f46b78d6e1b243ed8acd158e27b457f4575888a108c221802b0b065da431685748c97047c2118443005618542c197690c5a192c22186bf8f5a1afa50ec7cf3229280e2fe967c93eb601c125825925d9217677192129063050c20446bf85e21afa401c25b04ae41d2362c7ad25191afe35f86c50d921adcc19879508de4a2492e8a852289192e222857585e25d3a221c8030aea047c58c847108da110c2a5854d0c9619a433387491eba28742fd868912a6227c9cc8831144629d44fa44439006280c08f8b190aea648c238846d003a00ac07698b70e92110c79a860f0cde17a442e86b7004a1b240158681022e1f6c5858b1f15f229243e7857301fa45d2501c46f004a11b428085030e6621d24e1c563226d26ee3ca8fcd1fb126e63ca846f24ba155c94449b5913e254c4c2cf5d0d1120c641896cf083a280a401c98515a215d400e846d005603b42a689c9023e2c64012801d0af63f6c40149858aea2614568485d9362270c20e865110ba20c24c2c47108da62dc2118669023e2c6401281db2a9a200c2bd856f1375200e237846d130a1e6c7dd47778c0e1a222bac11f1632200c2ba88030d7e1adc3bb87350eee0a0c23689b914ae4cac2379345100642bc25989b494af1e7c3bbc8030d8a1adc0178025003a00ac531877705f20bc4786965501e202c4ad29207130a295c5828ad694c726e4401846f08da4d14995935f096226d655e8a6b003a00ac0789111136926e63ca874914c626e442287ae9373298c4018025003a26e417c80b11309298e40186bf0d6e0be439a480390061adc2378025003a11b455485050e66086c9038a6305e21ea4a1c90b104964b92554c01d004a0be40564803823e2b4c58c44439006110a4dccabd14d61d44566444388de110c4dc87ad1fb926e622189b90f5a3c3a4dccaf90ac61e547b444438f2a11bc2218fe31f9e200c781856315f1200e36286b70d7e1b24015880288871b1435b86bf0d9200ac57c844310070bc43e444438f2a02cc7e0411f823e211c76a411f9aaa047c34b86650cc6009401582f102323efc5148b0b1f8e3f420cbc4b709a2425208fc9b90cfa3b541c6811f032e0f14c4441978d7e1b243fc8aa9251d047e4dc867d1daa109423986bf0d92118c221844110062aa40178025032e1afca09802b023e1e5423791d124b64a1c8a18dd7244926e64dc86a49fb70be40584fd98f2a11bc92791351fab157492b4fd188de27ec0a8980123252b865708b0a9f8f1e547e38fcd8ab23f262ab913e9f8f44dc3ca856324c93f0e2b18f029f831e542378fd704ca3f3a542c563147a2a1407d89ba9f7f26345794fbd8cae162c0aa96349f5f11240f849bf908605b4bb447958f2a26fa570c15113f5284e509855115c12b5e881824d221d26fe7d78b191aaa166c4e48ae70ada2be24d7c4111aaa154448489c3136a11cc30589af13565e6c4df45178b16054428b88da8aeb3ef456b857515813ef62b5856f15793eee9969347096642c27d7c7970f2a2b9c7d7856b15f13ebe3cc926a9ebb19cc57c4aed9dd216523cac47108da1e543cc878d316d1e567d78e990f2a3d72574c51f0a3a439a556caed15d2279c51e8aad078205cc7d14fb7887261da7dac43708ad2c4e91f98eb24c52aa655487f116253ecec2b89149f6317ec3464faf963e15445144fad887e3eae9df81e89f5306948c44fa7882650f27d2d903272a5a927d1c41132813e7e3298411327d2616237846d1f3e261425884bf212d3e7e237846d263e25149a14f9b9cbe054488e4f9995da05cc4f34f978c1e49da3d9c4ab0c2a1eca296c52d08a93d76b8193c093db181c2fd89ec9ea757ec4a94f4d8ca6266279cc2eb2e9d3cde3b596469e6b06ec33493b09e5f0f142314f29829e06ba791c43f30593c869c997bc9e1b2114b23876d324619ac2188f0c9e3f575c3d188409e3319ac218964702da3c6278ec42f2c113a663338e989e331db4b8e4f0d80565c72785ce4b2c3a16a2784c7d5233d3c1e34291969e0b2114780c76d2cc13bfe21881de869710841a54efd8f9e3bce20996289de320940dd866b27610d2e18283c506950fa620983e89ddf0c141e28441071d3baeb4f8ee9924e1a32582ca0d157a) (ReplayFast.packedGroup 6 0x92c03296e3045d28f605e8051003928a69cd83ed03b9288ebb19672942f198c33f843103b6576cb4b94eb03e202f400e4a13829e0eccbb181c8941b010c39495b712d2055487a49fb83321e524f6c08128311c6603080350e31279e9349143024a41924f1c1292706073a4eac64d0d111f3624180e70a950fa620995f9274a0fa236fc6df08ca515410687cd0e99273e38d82db06e208fa4e4c6d50df6148c8ed473d8e7a0304289401d803a4e724dcc01d2f1d26ce00e98da93630074be64291803a0a424d7c01d317526b600e9784930b0074c4d4981803a5e8a4bec01d1bc124b600e94ba92530074bbf491d803a5e32084c01d0211100e00e8402838300740e0473b803a1cea3c1c01d0f05061e00e818692130074b484857803a5a723a5c01d2d1d1ce600e948c8d9b00743664031803a00c2376c70100ca095401c86ed045e1ce41d780a28e731b5c87b88688ddb019436b8255007222fc461942f10da08341dd80a28c8b0af4a4c4641a82a1aec289461f80ca23541144397872e45fc2ac934a872f155c2ae916e86bb544491642c7824a51d202bc057229909de13096a284cb09d47f2410f89da5b1430885390a5e1722080c10120ae12bc82a4101899212f491e40019efa00041ae87390202043c3d6827732ce09dc1fd8401071e507c1638265072e3f9c2618fca872f0e5c261996c872f0994cb542c784ee0fec200838f283e654a13bc40128de1c9448494ef009e0feca29838f32a6209c3fd86b128cd043e080873906ba1c940008f7d000a043c142827705f2200213bc61f000a1a747ad8f431e7e3d2c36b880d1eea0e5c7ab96af04ee1c5c7b4410f80020d743a58101820200041fd8401021e000432286411efa0d7439c86ed058e215ca8d995290af001420083f5068e3cb46068eb903323c52376c00508020fd41a394f50e4a209c41287ad0fba099437646458c823df4000835d29ea1c94002882707ea2094200891d0c8a0d249ec87ad0fb61bb637694c9000a3d5c79f8eb91ea23d6c7b3803910ad247603c826b12f91916000835d104a1f7cae5464182023df4000835d29ea19043d6946e8c830fec200810f80f209ac8e0810e82033df4000835d0e7253d40ff8725080a1914200864105b60b643d6892900f209acbf4897d123a03240808908925351bc39280051eae3da477b94c90ac60bbc6b5491d800a0fd4200807904d625f41a3891d1e963cfc18c8f148203007424a804f0201247670b8f571ed2158c77b481f8cae58d23f5c04f090d043e087839304790d961b28f3e8f2b00e403180a28f0f001479f474b9ae6187e002874b0c3e3e023a5c00504ae09447bf473986ba00047b088171e95187e12b824d1f290d967a5831b1ed90c760d593b8858f00141638f811f220c7478b42c7a8da0c6c18f8f1a851758c473b422980ca5b6a000cf7d0f5a0002059c2d92dad00067be800506ba000436b86d10f0d00060008f7d01660b1c1ae822b04523d0c1a9800505160d944b48967285e515c23087390c3e3e4a39cc00529ca1ff42d894851f12187e01c942d04190d96380872885170d7405982c7000208ac7a1870105160d864b4872885170d941b0835d01663d0c38081f9051625821b2c2c7159d0d86059835d000208ac3f5822885173df405982c706ba000411582291e860d841b2839b103e209473e8d7308c23944209845311e223cc9cc828b05ea36b2145c28b0e96187c448422b800a094c12c8f7e845300041ae82c71efa02cc3cb800504563e3c7d0870100ca08a2115c00106ba0b1c7be80050df61ce4032822f045622f44b3861b0f0f1e8c7c6473981663d0a115c6fb045308bc45e89670e05000600e878706ba0b1c7be80b30f2e001440f8ec51d7a3b3475d8eab0e021b5c12687032d5e25a44b38ec327ea50bc45e897900d63ac40408795019602f448e800100de08340488eb52ac23b44114822b1c7a0b14a4d81890f46129c76586c130ca24a402a8ec084531054114836505fe1dfc39c87372b8124760028ebb049a1c043818969285e1e5404086d72ae216823cac0051d763ab410587a31d951e1e1ae82c70166001413f8f431e7e09346b9406b859601ac2d0435d8f0e3d8a163c7871ec65444163826506ba13442618ec086bb3cc476242c7a8de0d742688f2484cb209c41298a681673df43cb87870f2a53d40598fe11ff624747e940b38f0e53d41348795000a02cc9038fcf1fc635cc12c8ec5125a3f0c73940b38f0e53d4134879504ca0b1c4c0957b016639ca4c0c0051ce6155c7c78ecd1dda049c7c142c7800a191431d86330c823b0c16382591ae50996739892d016609947eb492d80f2568c4c0491d8aae39ca3cac79529ea2426cb28f3a8f2b53d43ca804f32991e56a378fe11d9212e47e947878f523df23bdc04b28a5116e2b9845a8b3710e420886532f3e073a0e5c1510395074620f80d903a10a9e10382a68aa3470c8298199231d11ce843908d096e4222238c47117ba0ed45ec447187760f046a3446f8f0e1dea236d74d2e52210208fc01929c100be2dd925080571044c9d40259266247200ec9851632355400e81bb1212166c49689c9004a2b042b68abd1d323b1a012c985163200740dd8d55125a182c012882508e62a5c01740259aaa11bc54b89b8803b261458c8d550b3626b44c28b191aaa)))) (q (q (ReplayFast.packedGroup 6 0x40608084bd096a260c82c400b8126029c57183530d8a24bc22484470015075600d802901da26a4078400badc20fb43ee800b0d72006c01186cb0fb61f840ea80af059707fc00d81fd00520a143d5879f0f524a64b2380ec83ab07fc0fe81d50e660a120eac2830052006c016816527be03c4b7083ed048e07fc0b685830f2e210c00781d528820b2c90a921d102e487a165c4ab0b1e498493d857305962a0a2c7c6d700d648d440b927083ab07f42c7400b87da091c35c81ff0036008c36581fd00521f6c3f0831313e203b407881d50a2a27fca33954d095613fc27484fb02da1e5c421860f0b62002c8ff88232409002e0058823146a44d2005d21f242e486490d92210dae002c4ad4a35904648f492b92530dc601aa4ffc029003603c40ff81fd050a1dac3d493f693e3006c01693df02c91f76b7086b900361b2c10181fd00520d1c3ee965701da435c86d90cb21a20c64525492f8d8a2b8c35c801b04021b2c01489f101da3b6c76c892e93e307fc049820307221ae43658fb903761ae400d82010046080c0148985081210c4a5546c5803600a457190eb01da03c44ff80290036024c0118ae321d603b44d88f6d149e48dc36289f1088e5b848a08a4b076a627451a4a4b946203ec53d49f18d8a00a400d802313623db452781fd241e48dc7b581ff0402080c1c7840902de074c8cf831914ce2a3454c8a31087261dcc3788f10c2e56d2362c0290036008c4d88f6d149e07f490792371ed6080410184490812074c8cf8319151a0f044eb4093814e091c57186b903fe006c10086cb040600a41a983c7012603b40dd89f114961f747b692230d8a5a34224840903a6467c140827f24fa418c3808065045e230c436855324e6297ca75860e94bf0bbc79646c5814e1ae436583c714961f744f882ef2dc2450413f9063024a1b149334a4b803600a41a98ae3014e0f1c04980ed005a0c5a4f8c01b00520d4c57180a7078e024c07680f10f8a27c44ffc43130d527c605383c713a7274c7788a9893a71f4458d409393fe4f7c35c86cb0fba43ac4f88a4b13a6024c13f9016949707f486b801b005a0c7c0b490d093e3275c3e889f093ff07f486b86b9003600b4365816321a2010c4e9831f0fc243aa4e9c1ff21b207f486b8247050209fc87290170dae1c04032973890b3299c4e9814f1401029e57181ff0036008c0fe8029014e292c4ff80ed21ae216486c49ff95c6029c4ff8a4b0036080401180291e760bec22389d3015a02547688eb9130927fe52582091d9a292c0ff802303fa27fa527c1bb1dd9029e53080a715c608240ff802303fa3b344ffc875305d08260ff81fd21ae436412490da814f2b8c0ff801b004607f405390d721b2082442cc24d0496439480b90f11f0e1eac3cf879321be437487090e710b243a2104cae3014e3b6476d8ee307361b0435c86cb0406293422381090412109452993df13fe43bc51188430ca6296a104cee3149a111c57180a71db60e6c10483c51d8e294a104cae3014e293c52f86b90d961f743e890ea814f3b8c1cd8ae30d7207fc00d82010d9607f401480ed1e763cfc1f681d3086210a40538a53149a297c5278f4b04121f743e89223298e11643d687970f5223dc93382e524fa21fc07b812909a20d627a5ca4f14be1ae436581fd0fba1f4490740a7804607f47a580a712fe413a053c1fd03fe47fc12980a724153d2e00d802901da3cec79f84290862081c5468a990736116447993992e0e2a4a79fc01b005203b479d81bb0d821ae40ff80230d96080c0fe8a6105f6111c0848f3f1e86092c4bf8eb89e7706ec35c81ff0036080401186cb040607f479d4ee395c61ae40ff801b0402008c365820303fa00a41628ee301da06ecaaa8f3b8882108c1e28409015a209479f8f431d721f741258f6d149e1f4452f4ee39db63b6477182fa9e6b03ec798c0ff14753cb6011802902313c9607d8a889e1719d433d8e9495c729dc06b80d3019628947858ae29e3705cc8904f17a25a0a8489e4f15a5221162787c44928ee0e42786c1a320b53c2e00d802d0cd2268a781c76b27be283a778c7cf15253bb6220842327913b3612381ff0036008c0fe8ecc9dc7110476ac45f27913b4612383d69d9b02b4c964ec78052008c00d8201130a03b40ff81fd21b6435c86c8ed9078e4f24056842b202e092c52f8a4b2eca27fa762c23323053b0e06b80d518f93b065bf90949d6b007c00a80ee9063395c9d342b1888a19fcc2099392dfa06f441284252ca6211c23182b1106120fe2f7883e9d5b5b340f34eab860a58ca74cc65d01aa643270bc8210cae221a6f0d239245e202c9184dd788725e74bde4761889653aa14ac2950ec135aeba185732fd535563278579327d30360b985f505552f663a88ae0967f112c55e4b1f8dce4ffa58cd67b025d2c2e2fa868895cf108c33295db15ce076a582c67113a92bfe2bc868c95f3164c0c085e095e717d4b884ae7b27228f4b7e4ae18826589422b4a63acd6298cb874add8bd6162c3438ad7ab0216a2569c60107826502568c149113e4e9a44dc1b311361152566c67f12912b1ebbc813095834e4c9bf4abd8cfe53ac00e81f0957310e4556d87303cd2aa61e084131f492a5e215883c950b1044c384a79aafa397a53ac65902b23c2a535c1732f05298e49988ac94af0df4ba34a498072) (q (ReplayFast.packedGroup 6 0x21fc54449b7842a1b142258a448d5b19cca1f44a5882210e433a8f9f08ae048cbcb4365814e2c5210ac21505d6029c509801b005203b40fe8a1f001e2a5453980d321ae0bbc1038a5a842b03bc053882503fe006c1008203005208540de8365019603b4252842f081210cc2248b0d150e003c5518a5b15620f3cbda436581de029c4db800b06ca1ab44eb867301fe29fc5028a7d086a28e24ebcaab14de285455084350ca64e22356ca8701fe2bba1b2c9b7004600a435683650232432a356c9b7004607f4014876b023244f489690cb054229da10ac82b03fa5b8410a8247094a26dc4eb83650a2a1dac1ad912d227a3c5c10597570d59275e10a84a52dc20d6c86544a5803600a417a80ec842b03bc05389d7019608543d487ad144a12945298a2b08722b22252d6e103fe07f4bb99775094a15cc555859b1475275e07782fb136f08040fe842f0eda0b0a077c0a7104a006c1008203005210944eb992305e25b8458782f701de0d9417c8ed9219610244db845d0412296c5268a9914552c3e4229923084a19ac7809768961b2ad45128a9f0ca6643254cc57915312a2658a8af515122c1e2b997d69593296c5158d6b14b129a607f8f4c9473194c208943f271215cc5374a1394ee2894b408af4941328240698a68937f10c43358f1e90b3105cb8040a78052198c05384312c3226fa1b2ca3906c9058e2238398822b104450940a7822a5864564801b005a07f40058b0d160e058c05383d121b6463c42c80d33152035c7814b0dac32002c42186630036008c01483ed27ee1e94352867f022e113494c82ef01592c1e4218663104a006c1008023005210ac4d693f70c7a1e9435241159592006c01180292ca60bc44eb87a5022a0be405692989603117489849d7837a20944eb4ac9803600a4b0c80ec954b48fc4a292609533281c07d93be952324bc5304a5fa0f2093485245d98cc652422c7c41f0ca264ac18f986e805700ac5128a5f16362a642c785d9159229da2ecca9f03fe07f454883ed308a1764536458f9636163c5124a99963628942c78b1b14be2c0451245d9886a17640c48aa494bf0e6c5128a5f08b12a063ac889f07c255ba536c65f0822115c54c986e9473034c06a8a6c936f2a0451c80fb136d2c062138a908b1f28042c797ba95e3080c0fe955a95c7162c53a4ad1878e3b1254cc7c511e62b441a64a91840607f44b9c34912e60d1a015ca2500561b2c36087f916362c3c54c81ff04060e6c1da839115222a6a54cc65f040207f45648a7715c6227c9cc97052d9e251c065874915322a6a571c41103fe080c44a88f308aa10cc1c8839913ee05bc1e585f90362271454d8095078e2982564c65f14462712015c6cb0d821fe45128411040607f458d8b0f154a2a7c32f84350fe200acc868231150623cc3e287d1113e2a6c9d38149069e109c53b82a124212a7e1d48aa49533109c1614a93849a3af2548c3ed30712a3e9f6988a8bab182c35341798baa0f840bc4a8d85fe05e2541d86908a929e62fc87f1103120fe0bb883e94cf104453c4a5f91e6227c4fb97b9160d293e2fd89d494974e64b334a31887210d45194985803608040118029277610cc1f0898502f228c251ac6750c0e19443444a198bf20e224f8c0d3039127a62fe89d493972064b0d84588b1f163c4e589e88b1f163c4f88a92941f19ac77f49d988aa586c40d40a7814e2a2c54f83b313b1281e33a97bc94031f4477849ff8986476a4ebc445084a4f224e5c9d702b2272a4f8c14f143127760ff8023005a080c0c798490325276e1fa81da8fc7006c01681690d721b2c3f189dd15922a3c56181551e11274e33f802300522e6c0f8844b023126a621680f083a7074c52249838cc2582a497d9451ade487c125920a8fbb07fc0fe9213244e09343d592808f931f1419245d9887229122ead605274a26ea2c7c15102aa281a1c4c67902e62ae21b2ca0101ae283a10ac01b005203b4b81821485973d1cba141d5a4ea16ec8e341d3938a5d0c57a4101882e5282053c0a707420e744ed40a793ae0e9c54640938b021a9a005c01b004600a457180a70126002c3e2810103a626c407690db0506204c87241d39536002c3e2809315c6006c01681fd00520c4c1c480ed01e20b2c2c78ee103a60fb40b481d483a707f43e28365037607fc1018391071e1b149e485d50bb206ec3e283f503a6150c34287d11601163e0ff801b005a080c0b481d507da0e442e7838e8597024c01680230596163c0c746c58376209421893c88b1f080c0ff8f0e8597024c00581fd03fe080c1c794a508920b2a1c4d0d70636436a1adcf35071228ba165d6e105963c941ad438981fa2a0a1adc1fd0126002c0ff8203294a5b841658f31145d0b2e898831b2259040600587c50126029c0ff820303fa04041c794a5089263ccb7082cb13a504060fe80a703fe024c142800b048e2b8c01183530202435c86c90db202e1b8418d8039041a22d445d88bd10da54741ad90df21da0e24ab090e309565a4a080c0a70126002c0fe81ff050a1f1400d8023005203b407889b10cd21ccc0fe81ff050a1f1410187ab05de1e7c3d4883902020e4422496e113ce202491d41018b1e1b1c36086b90d9600a4ab087c924ba558435c81010d8a29ecbaf8a908d8b1f140fe8ee10fa2173c586849115e1163e54787d11591) (ReplayFast.packedGroup 6 0x33a107c4ab0169033e058833124fe033c129820e819f016c37b827304363dc410e8a2b08ba43fc8769533251602c4198927f2342033c107d06502b713d4a8840cf8da6033c4b7808e819f06641ea837923a102c6198927f24ea083c91c815b066249fc067925b041e48e441b9275016241948d080370dae0964488922500ca154c4348867285e22f4106822f06260d4c1e88461251d2446198927f0162419412c86d7019e496c1079239106e468493a81a709a600dcabf826923a22f7c949806309b20b64444c9e72a2d20de38086fb244a4a1c043836b84d2510a107c331106e49fa067d275066249fc75d833124fe468493a80b120ca033c0add21100b654cc5b340cf8736019c37f848f034e134c01b8f6f1ee61b5c12c80a310d2219c947942f28ae1184106947f10e60c4c2da836b244a09a41be83ce816349d4198927f2342013c6b592110dae39d4058925b0dfe205c91c928f04fe3b34230890d12222454444942f29aa231406791d12ae60f549128353049a5472067c04303ee04d4038819d0b6e50ec87d835301720f3c189820f02b60a6406781c301da43b2766c33124fe3b1e37f804f10e643f48e840b1816249d275ed4f5244902c6198927f009e137c0584e75809e0cc493f84ab0976496c058c07b1d7a02c26b5c33124fe49d475d80b716cf20449454b35a96e27b24a5c4db106d250e26c8350925753d492d486fb01a1d4a3c8d1e1250d0b1e25c82c6813f018404f886728ae56bc8f092252a264a1a3c4d4070f2243b490192868c3f450c030808b010e1eac92d85b524d2279c25e85592a4a027a2f1d275228664c487681210c3e178c2da8b348c3f1374a9743318f524a3a18cc7ab24d10a7614e9065049600e4374801500fa02048e8925b2d8e49d4279848a853f06e493f829d20ca092c14f828124720c6425584b9099e496c93a93cb29e223a42e685b1250e4684a6d91d0863306e493f829d20ca0a7c14092390662092c01c8065014621a4433942f28ae4adc945831923424f6426e925b1256522405e8788863306e493f829f050248e414e9065007201941258331014621a4a178319041a1b743cf9282866306ac0d2927511d2468214fc1b924fe0a74832824b00ca0a7c19884dd24b6187c2d89485122a231443795751e4e0b143e5d49d21d9187e0dc927f053a419412580390662137492d84f324ea5b1c8e8829f0c3e468409e80651ee23dd43e588671e4e028c8768d6b29f2528c0c9844927911f2e0dc927f053a419412580390662137492d84f324ea5b1c4a591d08f13155c87692872c9a1e24941461f837249fc14e9065049649d4032956d10ce515ca4485570c371e4c9434331837249fc14e906504960a7c3748b65024e636487642cfac264a2a14fc6e90972133c92d92ab24e90a7603a82831f0d06e619890ed00aa06e48328075053a12ac26680b124ea09fca77834324710a7603a8055049a1c0436b872912ce476492d84df015d06e619890ed017a06e4941824d0dae03dc7b78f730072134430d835912d2259c162942f117a0244106829f053a0b3cb57925b01025272198c0f71ede3dcc198906500ca134409395290c3d0cc6198824d24b601cc36b895b0f8f4a1c3cb928e8efb09fc91c881724ea11e6a77834390264a2a198c04f049a2d9c26f92870eaa58ac9414011848e11e48d0801125165a84af38343066248e473a815d84b64192008c0450df61b5423287cf0f8e20443e88813128649d491c81f9002248940ae93f323a20664a06906488f356a4aef928b0676204c91c40078a3a1cdc37d84c30daa11942ab877d290e042c95c8479121a001c02292110f964684ad4928a8efb155c39b877d11fd09ae8d49287247209ac12b9211009a4f3c941883709ea13ec92592690a3a204c94595a9237e0d0c19891a11cea011414c810b27e22aaa41bc81724e90ce693a8f711eea205c408928f24724a2c05b9211049a489476392af106e0ce43ef4ec78e4a1eb42804ec58f5a4a3a75ec27f1d77205c91c4d6f947a46826b5c1a70342468451e91d08c57196c286862a9a770054a0c4b7f886263a2306c649296e1a443064b0f803200540c947558a421b7410597570ea92c362ca892715e52be6208943c95eb104447888f32726227c9bf819d03992bbe8d78199211529a62b98a688f9b19a43e6483f887a20fa13bc00504ed072e32c81ca83a319740e84057800a015a23fc04508fd2b2625e8b7e9563096cb844aab8da254f24a2c4c312892a8e33a91e484cf00141334aa1809643f250bc68115f11b163628a168d7f110435f475f84de1d7a489c4b712250c7e18f993488070fe4201473d8a6e1cf254cc7632e792a560028eba951300147c542a5882a0a92543c0492f2929fec2093b691ab019446a4a77ae966062539c4371e89296e3779758936710a44d94a538572638251dc6772f7d28e620e96f4945700149064a1fb2b6452a50ac0052541284e002907c880710142014a05876a58024dbc6511b2114b6296868886cb10e469d40ef904a5e42053c9c5014e03bc55a40a7814e0d9210ac39d05fe5fea053c2150d8a10cc9ef80cb014e35ac57a40a7936e029c2b98af493af4f0c91240a7842a10c433581ff03fa00a405397692a021ea43d682f52eea2982053c21527be032c3628433014e4e3c53b987711ee))) (q (ReplayFast.packedGroup 6 0x450c03f815a82d714e429e80b1244a00dc02c815b0042268c0b240b180b602c4240816b006e06e41109210837306e4436896d04a61c0402d84ab0e0502c6129805b006e59bc945881124ea136c276958324b649a4058921083730194129805b0956022c01b822d242200e411480a3037213b493a81a123a207dc09e80590a7a14e44d1944a837349a40dc89e6845b05ac01b86f7044309cc960416b84a6016c255803724721bb4908816b044243b415b821f068505ae01b8867117a3bec40991d1251604f4b37821f271e05aa110c03500ca12ac79396930441033e04380ce844349a427692748417098c960415b806e01647b8815b04b6096491c8a152421056e067925b0dfe016c0ad928705b6510c1b582612472484440b803924ea13b493482c722863e0c09387ca82b7033c92d86ff0116016c2558725006e01647b8815b24ea142440b923904d22854908820b21da08848e881a110e651cc3ca422183fe00dc02c813d28220df411e82c5123a1abc8a1420b82b649d401b853d03ef59bc5b3415b80ce016c276926912b61c1436890ed2e9a4a0a067c1ff00b612ac01b8f7109b6136493a9269019e4a1c37d82772422096401c870312da21b4383914305b24a4c134923903561b6404791d1147a43b209ac2472885033e067836b2471033e4a5805b806e4f649458813019e48e409a805b04d2489202dd239006e4f64945820f026a09fc83280650e02088402d803700b23dc47ba88972c564a0c0fb815b0a7a14bc29c8141027a43b430691d10416593492d85551169088609a80371ee23dd413f906509a612fc268927524b649a40ad8897028214bc29c860c826b02d48328135244a088425f892a844304d491281ff00b600dc9ec928b00b2088444b848b2c5635b435886b30c2a19843e787d31ae226bc6a44221806e4f64107928a826b00dc9ec928b026a083e4089274826b04d405a9065006e01647b88f75112e122c358820f097e134492d92692a12129a107c03700b258ac9418897016a4194032870100b63dc47ba8bdf03ee056c29e852f0a720504876860d0416496c45a8555027a47420fbd06500ca1c0401c805b006e4f6494586d324d206e44444135816a419402d8037004204d492d808102b649a44f398f882b701648c0889702ca0cdc29e853903b904d601080650e0200e402d803727b24a2c36984bf17be02c49348135228601f48e88555116a570c8c0413593261e6494340b18e0200e445c405b806e091c058923900b6484412c824d20ca1d7c912405b8dee4b0201bc33124fe00dc91c813500b602c612b80ce80b700dc91c833124fe0d0c09a805b24b600dc91c80b1066249fc8d094ef20ca54bc25f8ee5116e484209ac05b24b600dc91c80b1066249fc8d084ab09ea13b4832926904b6019c772886728ae56cc2ab87c6821f1e5c943405b8162136c02d80cfaa5e4842059d96723a1016e058803724720cc493f805b08f2419202dc05b006e48e4198927f0166489411086ec816702c426d94f480b700dc91c80b1066249fc8d08f710dfe1c0437d925b244a4a1c26d82772a824f548d482db242247442d89065280a51340318199026a0d4cb774037866249fc01b80438dfe20dc92d403781620cc493f91a11ee23dd4067922504d2043c8328043006e484402d86f7253a09dc50a90ff0436496c03f808321da0ab425f914323a2273c09081990f21010e05880cf244a09a40879065066249fc36b8259016643b41079443250e056c02184db09da496c934806712b5056e198927f016209a4087906504b246840ad84d1111e49a4a17853d2c265b149454043819e489413480b1021e41941079443250e0cc493f8259016643b4a9892830e6e1b5c8d0804303ee29543818969285e2584b09820d0f624a2c1899728841f0cc493f82592342010c058807f010e020c8a1925b23a212fc16389fb24d221a4276942f273e0b3a087c04f09ea4772059c0cf244a09a405891a1021e4a2ca779065041e23544fd954b23a2450cc1180b2841f0cc493f91a102b613444479269285e14ea087c0cf244a09a4198927f2342584c45a888d021e056c107906482b712ac13484bf24b655fcaa493d52d564742087d1a12c2622ec43680cf244a056c83289fb251e47442309572819f0cc493f91a1019e4844126857502b641940328361002e005402a90ed021e4a2cb0988b5117622f4436822d2a960b1408c9142821f0d8402a90ed019e4844198927f049a15d40ad906500ca02c48d08f711eea235479389fb24d2043c8e848d5866249fc36b896e86c3033c908833124fe09342ba815b20ca01948d0804301623dbc7b9891121da0d8494586f30916136c276925b24d21c1416388d51e4d0d86198927f049a1b5c1b091a09223033c908833124fe09342ba815b20ca1b5c8d0891125160d86b09942f06c12446198927f049a468402180b10de61234245853d09b649a492d88b983720b1c8a1415b82b602c22bac0cf24220884117d4e920c90886255833124fe093411080b100ca12fc268925b24d208bc00b801500aa5acc876853b116a22f411682c5023215d229dc0b1041614ec941422f9e824a0c11782a121da154e29e95a6845f3d04941833124fe09348d080430442024445a88b9117a25d41168799250e15d455589430a2a1ac424440cf9e66) (q (ReplayFast.packedGroup 6 0x21b402d403780224194003833124fe0074925806128f24684aa5895921da06ac0d080512472567c8e8403380c650242e691d08023001c00e924b066249fc36a80a525063b14934851d00221ca44ff890f12ce00cc022804721da22f48d09211056e09d487c8aa10676474491c8efb2b264892008c33124fe1c0437d80372449001e003928300ae0044832405780ae4894123833124fe3dc47ba825b04b248e406d92108023001c9418057244a019c0089287048e0cc493f801d249601e4048921104ae48e419c84e909f6496c934897f0aae43b40e2806d11fe450ca2b82d92b66295c03891d08123001c04840578662015c93f4011866249fc008922500af094c1269065279e4842008c247066249fc7b88f750216036c8d4921104b24192003c24700ce0074925833124fe1b54003922504a609341289065242248e419c804d016e13a427d89652516496c93491430a3a244c036890d21da4fd415b94c308fe0cec8d04007848e019c00e924b066249fc008921104b2419419c91a909d213ec943925b000e49a2008c0670216091c00e924b066249fc36a8f7100ae510c9438737142a014c876836f0a4623fc4818905120e515c4ba888b2a7a1d4c14c8011021e496a085c33124fe48e4135815c80af091c198927f003a492c7b88f75003e005403f8079010e450c832925b04b648e494e810b056e0ab487689cf00ae0dba085d29d042e086c19486b10d660b5c11f829706e1036e37882b92caa086400b8015066a0ca412182d70d760a5c1b8823c819f0074925833124fe1b5406e855f0c8a25649088051141a4682033cec500cd027e198809f24fd019e033928e813f1c0475e406780ce419400e924b066249fc01d80cf27ea5af4934851f21da042c94180db0a2a403436a8135250e1bec394896d10da1c1c8a1809f0abe484204fd42f003a492c198927f0daa08343e9928b106a027a06dc33124fe091c06d4135803a492c03390650076033c9fa833124fe49a4085878b25050476a8680f081b709641609210819f019c832833124fe3dc47ba88bf121a033c123825b04a6096491c9225242253d492d810f250e04d406d801f002a588494e874306e1043e7b8955122860b6403f9585142903760328063244a55fc8e840cf819e4a3a06dc33124fe0b1416d88e52449010e198804324fd033e4b4801d24960cc493f86d50e521bec08740b98d3a4a3a04fd3f5285e4ae4a2a8515053253da033c01d24960cc493f8067244a46a4943809f2fd243b402089c901634a0c052c7a3251d027e12380b480d70c2cb314067866249fc03382512a2248e2033c067242201ac048d3cf250501ae033921100d6496c03ec275254d01ae00e924b066249fc38086d50e5225a49fa836f21da259ca2b88bd00ce484403995752b6647648a180ff04ea2d92033c33124fe1c0400e924b049a019c198927f049a00749258047285e024414c86d5041a4fd4b7696bd0e0207e4045846500d64a0c03e810b0e9a148c3a886df0b1a0c043db888302622e72035c33124fe0934380801d24961b543c687a5250e49a4b6c806b21da25ec8a1407d8a2a0cc493f801d24964a0c085852324d243b43d6964701e5019e4b495b080b725b4ad840578d564a1a01bd1a9250d007601b927f003a419427b80b5006e49fc00e828320c900de00e9065006e01f45508057014a489202bc057003a419402d84f524ea16d48e8809f122a231403e8067242212ac92d8037049a3bec411881124720d4c945833f07a5029600e9065006e0164ac9409f80fa0074832805b09ea49d425580571d8e496a03ec01d0efa4192033c03700ce4a2cb37821f068a4e3c0b3406780b6007483284f5041d015e00e90652abe137c02d927e803b029493f805723a2007492d80852869007601b80a524fe019c90892c724723dc402c805723a2099c912824f00ca07e44749275035607f40a48f6f1ee6119c25e807d228628f400e90ed017200d40478853063a576443488670b6621c445e951d06ae0d54181952f2b0613bc28a9269024e036c06e841b05120faa03ec0672422029493f8f71006e016402b91d104ce489438692c72472093cc9887ab21da49a401a82c680af00dc052927f11d249d40339211258e48e40d58f7102de01f492d8991244a015c03f85e280fb00dc052927f11d2019c90892c724ea48e426e93d9102a4a2a033c0a524fe019c92d84dd257e489403e829d284d01f68a180a524fe0c6401b80a524fe019c92d92bf244a092c01c88e924ea133c956861a80cf00e401b80a524fe23a493a808b097a019c1258255244a48e4a9b811d22861eac8e8926913ce068430f809e80cf00dc052927f11d249d425e8067091e00e403e9225016247442da81a10146219ca2b84932a6e450c2ac878924d102c603e9225006e029493f88e924ea12f401c808b023a020c91c81ab01624a2c9ec84ef24d254dc8a189e7013d01f601b80a524fe1ba402c807d24d213bc245407d807200dc052927f11d249d4b63870d23a20b1c8a1807d053d02c637080392d0a0c6c12a95b8814b00dc02d80a52cde4a2c05884ed041d02c605292690372560c90840a581624894067925b00b612ac0458037090205ac93481b92422056c105807f010648e48a189e723a2244ca3980a4837302c491280cf24b61bfc12c8039058e) (ReplayFast.packedGroup 6 0x221a116c5fd2c0a207c4cf8621124227a2114c3a9075e0e8c605408f88265cecbfc406180c2023a0bec05102fa0592111c67f044305ac0f8421f90560c4c3e887df246d086606b828911a228e210bc431318d083e144973f11de28e2064c2930191082e1fb93cc841301cc7d994888407458c2ac93068017002c51e420180162cfa0ffc00b157907f60058ae683ef002c4dc413b801604ea0e9c00b1365071600589ae8373002cc73419380161efa0c3c00b130105ae005897c82bb002c496415b801624a209ac00b1239043e0058782821b002c0c3410b8016242206ec00b10ad036e005874a819f002c4b140bb80161b32018c00b006101be03795208173143451d40b78c5a07c2059c66728c102c63f88006814f181ca1e40a5a5360294975824b2171029612c824d2101028e3d4879f2c8d02861038326813f10ac3f040918aba4512047cae921b901a606c97b12d3d01865898ae915b1016e940824d244d015e12492ec808b4c5c96d824d256100e64fa9807253e094c967402d8f5224ba015c573287d00a61e097148047194422d401b81fa4e5a005c02305ee0bc44e286c70d821ae40ff801b0d9600a401698330072002c02280ed0056015c504975d2dc9015e76c805b08ba0822015c00b03fe28b451789fd005628ca022c9c5004600b436586b90d8e0bc436098330072108c1ad81ff03fa44bc896804504922c0201cc2f914c100b601182f914c2271401182f7001611140de82f905e207fc00d8029005a03b402d8a092dca088c7a193c908be605a016c445037a07fc00d8423279218ec3c38f4303e2092c87e8eb88057034c11190d880472ad402b802b0ca200b44e281fd0826484c01c82f505d601845128023149a10dcc37858f32561f1454d814915e1008e01c82f5005a07f4015921303fe489c4e2801b004621743ee824d24d64a042b9879f21e23e1c942925d080e4932030c1fd03fe3df47bc84130ca2006c011842d279210cc22b88f91242116c0348a58807300ac02b84130ca200b44e2800b0072023c21a845715c223cc47c892108b60182047c1fd03fe006c011806914a101863a481ff244e104c00d81fd14de01841af91d321fa217452c4069815a217201cc9c5001600b40fe802b00ae484c0ff9227003600a40348a2501da43bc50484350b1e2a6c01c839b14d901a617789c5001600b40fe802b00ae484c0ff92271efa3ddc7bc84130ca22084034808f00720e6c0488a7b151610dc144917b06aa517a048c01b0402008c10181fd005210a44d683490866625a01cc24708b248ec47c827f05022484833928100721c0436b820d285e25a4381857b0c061a32047ca65086e61bc3e78a7080d30bbc4e2800b005a07f4015805724261944034839d0636629453e4069ac6e1162015c02b1629019e1df8efc805b00ac053884a8057029c58d89c5014e2ad4209802b005a0194033800b14622a7c22888f1272628c40e94067814e00ac03289c50d8e1b0435c801b00461b2c17a82eb015a60cc033835b2289019e0ff81fd0f522a42032c66500cd00b64fb80650bd2029c55a802b0cca2714016860b2d1a2a7c4e9816f00d201b613888f508b101a60d798e502925b4c3f1402d80ca19fc4e28023005a00a44e981930016112479c4065938a2ad4209806513a210e422b88f127265d0c4f24065938a029c55a802b0d72006c01186cb0052019405682f504fe002c3ed8a9f1362280491b4065938a17a40538ab5005601a475c806d0872199420983c11136414c0a496d300ca5e0400583d080db0f044c28a3e80d3025c522843908260f04bcd93bb15f6182c5614067a9221eb46f240658cca006c01481db135252ca030cf7724263decaf8928480b73b6c76a820880af029c58d40459dea3bdc9e44043889603ba01bc60b29a100ce1c38383081100761a287e0802301a405d810c800f0074925833124fe001c25584b10986132c92d926920ca0044a7a826513ad0046198927f003a492c00384cb20ca130c93484b124b6004413292108023004491c800709560074925833124fe12c492d809f0996419403d84c724ea53d4912954d2342513445a88bd23ae02ca008c33124fe00749258007099608ba003c01d24960cc493f801120ca00dc934800710d24fd4ab280b0800f0cc400e801100ce00dc285850524d2492c832803b000e49fc38391430102010c03292250e4200ca021c33100ce007400880370a0a142c83280432472492c93f8ab123a2173401d800724d21c1c8a180a31e4e069487689dd1add010e1988067003a004401b850524d2492c832803b000e49fc02180dd008a25a44b693f510da5af4ab2958f0142145494190ed019e279a022c331003a010c92580072b6249fa01bc33124fe0044832801d249600dc92d80070dfe019c28386d50e52259ca2b947f0b6202e4307403780ce0cc493f84e124ea00dc41b8eba806f019c2709275003a492c00890650076001c198927f006e22fc46193f510da403440b860124720374051403780ce138493a833124fe001c008906510224a2c01b91430102011402b90ed011e06ac0d081a7247247448d0833f2afe04f491288e5058a046400b816880af0044832833124fe55eca4e8ce52449011600e924b000e0cc4022927e806f019c2709275066249fc003801d249620449458037008b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x236a159c2b316110b3e3288a8f128d0b1e23584690a5a0f941f38850816f111405b95c68567289c1598b1d004a2c5c33889d512a624c418142b388ca11ac3358431045e19c4326836112625172117c025162d079e0aa85b2804b0094588853b03ce0b3c1af8b0908ce11a41638af7138e03f4159886083cf0b5c0f38679066e08bc159c17313f108be5848659036a0d7c232846b08ce16f4117893b104224c458e82b30b49079e58481e706b628dc2f7831886b72c242f68a4706330b3c1af8b0908ce11a4b7e993901ee05bc4308af6859f0d7c42481e7159e159c35385e906be2c2418c86a50cde19fc57b8a470ad206dc5729923059e2c7218cc66115ee15a457242d7804a2c420e8c7cf03a100964e3835f05ae17a423285ff0bb20c640128adb13c2135448b893106062b7c23f9401071a2844ae387c502920a72012c3190bb20d7c16b85e908ca11a401289eb09aa245c48d835b1436577406585270a52196c3a4965316050d6e232846901aa197429340258bb20d7c16b85e908ca11ac01286550b5624d42d381492be618341ad847e8c1b0c0c51045ab863217641af82d70bd211942348919123e135429380cb01aa57744e643198bb217fc1af82d70bd2079c23284691576277c5628655004a2b2c18c8303141624d42d595dc804b19541af82d70bd2119423584692ca60e343a487c5004917660f385ff0c1a176455d460d8bfe15dc2b88ad48bff19841af85e38cfa212429cc5850d4911fe32c835f05ae17a4232846b0b4e16940a887c5071a27ca181c46508d60c0a16bc2d7156e11940f385390a2a11fc4249277249a09142439281009e134c83345d98ada2afa2cfc36729ad14e6424867d03ce119493b924d0d461a9c29c8485112e2b6c37991a30b3e4a322d5c91f0b1b032c29343eb8cc6211c351435f956e0b5e1f5835f08fe079c2338b110b0a17dc16b925f24a21284309871320b6134493642d786be1614330847f03ce16ac31c869316120b5c58e876b0b1a58b22d5c47f06be161433086a51086176458e422f88d6119c11743eb86be19842d5867d144e161435085e907d516ae23f85ab0bb30b5c58445ab8b560d7a2d9c7d3053916ae2d58843163916b604b889a8b573cdc58e435f86be2b9216bc5ff05ad01b603698e48b1f19842c286a08b1b62e441c805529d90fae1f589f886bf0d7c5844555885a4e3406f81db01ca0802292c6630aa90d7e29d835f108614ec292435f86be14540f3846508ce4cd49a68575890e121400a91a68abf119423596050faa51aa29dc53b1611155642186a28a77079c2ff8ace89ab1194233809709a90e1e3e883b50cb63bca1afc9f90bd2079c232846708d22b3c58489c7012e15dc32a838705ae13545138b1d122e210c1af96468a4b0b5c58e44ef8ffa001a26cc4850dde1bcc41c44a7a3aa169a249c04f00f602ba012c525004a169223fc1e7159d11e669d848686bf1d241af445f874e299a1b0d63d03b5079e2c381e6863b1994216938d0016076a0f3c1e7148e0c742ec836116390e0e140827f0a150c762f48383063a27e2203c7d314e90c7618e83eb96120e1e232846b0cb205444f797b887070d8430581e7148e289c58e8b110d8a112455380b18ffa02c21b0c3610bd20c741b8c2d716110d861b883612b5a289a1b8cb092c6227e21b7c3a927750c762c3831c845f08bc49d85bc8633197c232846b06310daeb0e8e5e86b7197c232846b0f9e169218ec31d156e2c741ad8b0906d62124353436b8bd20daa18cc7cf06325c6a1b5c65f08ca11acafb87cf28d50d860f38a4686b7079c163c2c7148d0cc633f86650d490c7655b81e7148e211c331867f0d46182c15842c783fa289a0f3c2c70b02159c0f3836b138e198c0db846506c22adc572831d15ee0f9cb2983310e9224941ad891b144e14a4065800c86c3119c2348567063a0d8457b436b8872119c234831d15ee0b1c2b38361938e03f4a0b9742858f079c16388430d4d0d7e48d852486b711ac234865d01aa23aa0f3c1e716390d5e2c38036868703f478a41e7863a27e40db81e706850c6e47883c106bd079e0db846b08d20d5c18d81e71156385c557841308720f04756431b82920d6c18d4357858e1194233819d033249441ab924086bf104cb52435b904206dc23584690cbe107c46d8887113a23c44ca88ab274e397ca27882f288e1f141ad81e703365a9455741e783ce10e455b435b82922a741a58aa686af137c82d43558cca1a821a4c7cf30dd0d0e584882108ca11ac23486570f9e16b219cc661281d0cde2f78b088663119c234856501fa271a18ec67b15ed0c66afa88a085af119423587cf0cae51acb8342c7858e27e2167c657059d0b1e30585e905ae24c45888679058e2504459990306322c242328ab7071a1f1414e986302920c6eaf98a268633182c16b8b110cf22c240db846b08d2385c58e43038f9e195c2d242d78c160b5c33d867915d50b5e49d85e9058e2c42167c46508d611a441087cf2bea23b2163c46b08ce05cc2de42b38f8a0e3214fc095076e06ca14ec5ab0c3216ba14bc36714910a0e1598a1284ef04d40fa42738c0e63c2135c68d2cf61d3a133c3052c5e0d3c1e395bc84cb4c5c85f824f25d9098e5de8cab190a329c64b8179876a05e2121cc35195a62f4746423f924e2162117c46908d6) (ReplayFast.packedGroup 6 0x511c71d93ab088e03ba40bc6070bf630da077ce150376399cb028e6f2cae03bc18b47c380f61f0a356c5791d0117f69c785fd1a1e2f5440b8d188bfb4e3c34086ad110660fc2fe93df0196037c08681ef01ee22341e098ef10d1223661a8c450af217ecb3e48838d5a5a349c7888d2d1a0f443408683078248ec425965727be5a5c42b80df2ba60604441488d986a311460d8c130af217ec1ce840d15f9222e2bc8c2c8d5b399c612938f1cb615e4b468e3b075e1a0c3568e15307e06047308de301fe222c73793df0196280a445c82b109648ec17a83d48d5b309471d83af06260f4491d87ad245917f6b46938f03026464c48888b111e104c44685fd1d0e1ab4748488f9d2e393c22d83a731dd2236c8c8413111a37dc6ed8673074e14b2446c41322f650f447c867312422bfc740488b987a3134339857331ed2226057945300ea07ba442c3f930821ce20c0c68108964e6c0f881810269220e08c81ee90e715cc2bc8e5290d321a4339845b149e21c63278e8690d33a0474885791f611ab62bc86ac811f0e743ea808e90cf2e9c432c56b175921861d08a8c90bb0bdc3c146f780da21143c1437386e601b43c182f1108a1bda42bc021002a05a209fc199236503be09f80ee90a7012ccb9481f804e04fcab347b1987e3a921b9c06d0cd61e0c00695c7088a06ec2128825324621147828f19042e60a423180bf2b8a10241b991608f0f30fc92f478380da207c5d996191086214c79b816d081610ac42e8e691b921e0c3c387b110ae33dc4288d228f6336ec71188511d1d1e1e63c87b11e8e1e1a42ec06d103e198c42188530b0a19fc3524857b18a5d0a429c06d103e58645d98e690b661e0c42941638476058a429ce891d2634a46e480d70ada5fb23abc3b3029e1d5a428c3b515025c4a3f9c67b0fe5213e1e0884daec65ee241bc7d3103920d61f08758846705bc11983989067112c362474f8e9e259a40fc81f1d4920bebbe97d88def1bdc5d94823987e3e5a40fce691766311c35c8e92902f15e413942a39196103421b82890546221240ac0e500611fce2079734802705eca6a801283cf0ecc30087dd0fa60554b0781e706020bfc193881d30161bf43f992b890271f4c0aa95428fc7257447d97328fbb1f4c0aa97fa87470bfc1d187588f97246cb9f47c7882e073a3dfc5852c591ede1f697a88f630ed46454795b13e5d42004d4d500111e2e1f393e68f13194434593ed2c891bde08d86f68efb096cbaa42b5855a0ad4204474b883a08ba39ec67510ca281a394c14f082e27c2360c4f30f5d01b60368ea686b302d4834406d988e1ca43638bb300da1e0c6e4878930ed01b6322878b0e521df43638bb31b9201b477388f3113e5c9465e406d889619fc0de8661058a113c0ad89490ec207c4360816f11ee23d443f82710e96163c1e085e900da06c40d781492a2a076c07383e707ea169c0a28a7f0a860f4439e922924661ea416c86db24620d6490a47918cae5f523c5c7290d8e2ecc74497311b911d2e3b080f7058a0cc42b387ab0f4a0b640979281250a489c04b8095011a1b442d046c18d821162394c74b271e1ca2186c82706191e1e62f974319611d2e363874b0f062ecc694878706351e264788d290f0f4e4cba18e928f0710e4694474b8efa1b1c5d986450aaa32f43a58e888aab19942aa477d8d8e37f421b83c127763a6a012c0973009004601280108e9b00943a64013804a004a3afc02510991d3e012884e8e974ef4bec4743885a16aa363cc470d8e1ca665e96311d3501860308b128e0f195c3ea88328e0b0a2451c4701812e5e82363c64517661b1c73482f10236212437bcd29228a03ec07e8df08dcf1dbc075962c8dc311d414e46df8a021c74a6e46d9ab4e225ca5946cd8d3a4902363c6c70c891b2e21485aa8d8f07f473446c1876638ba35cc57304e519163228ea48d5f578400346ab8fbe49ca32ac673187119165d986450ae63a4a322cc3f0c3f183c30dd2770c1b1eb492f459b874e5d4a252c4a50b3517fe07d843f012a411a2f6c6070ca20c0a2ecc6212a8508f6b2f823d010657122dec2c9006116ce33f8525297218422d5c6652bb6076c02885a78892088c05e94ea8abf595c00593de8a7719ac7824529884e0844182897286c3623c4cf43198cc21614b854273878209ca163c3d7072908beafc93ed149d009618c8025045e27e4584815106c20b1a293c80f000d1356379848486330c64117447f88726432235c8ef2c9511a60a783bb275d0ace21c93ba804b00941598b1686e31114340837111f90b2e1d984390595119e340810d03e911969d9821485670c6415943e781c2039c01843e58dce1b945bf43198bf62c22181cf530d110b1e232846b0c9a31a44ea42b3804a2c5c159864d16110ace1598a2706062c7418c8a2708d611a416383dd148e06dc33a88510cd620940dd846508ce4f7cb2b8f5f1e9e3d54a5b853509b6225a1eec68111fa11149ef965706e3002c0f842c7956e0b1c1e089f8858f0d84163431985662c42181cb11045e0c6452386810ca2271c1b88ab7088a2c24c2083030abe24c454e895302ba1a342bc8ae486c319cc57b435f8b2606040af95be86b7171c2e681f0863319d418c433789b6121a18cc1b708d211ac410865110a10b5e225813503d90b1e23584690d120b1c4a883df07ba)) (q (ReplayFast.packedGroup 6 0x1666b468598938f103c4cb459981de271c4338b990b32273c33998cb287e1a2c207895d2e562c9a4e7c2731661271e35680ef138e2736bf788d51b56624c72d49c7938e193c4e4c2731869271ec8c89c70ce6116ca1f895d081e23ec5fb937d1b45271e1398c3c938b061c507488f8092223a4dccb8516ba041c5d640ef85ee03ba385c70b170926ce2208f2e8e172eb4a228b5c852f1c2c14b49b1a16247dc0cc91b6827f04fc8f949af890614124d6c803217d12663868498935320149b34981847626024cfc7d31a49265607f8cca932718b4a8149918b2215024c2c6b527b526063fb839480d7060c035497f8ca625f63268cb890e725f407d887292fb348407f8cf092f7009c00c96dd08cd25d628080570a111df652e877d04a2609a3bed20b0492487a02bc04f29290116022805704a2095c94f426584ca1df4849825325b5015e02b92ce92e7067c81b41f7997603162228681037a07c40fb80c50b9106560ca903720a606a482d496f9e0e49cc2d1924092db06fca1149699d6a60da4b3cc0701f603fc5e74963b09e62cc0b4487381fa37da306c4d3098e425a0c4c43903110d863e297fa83135b3450340ef81de06245cc40ef81de183443997030312236c7338ca106c239ba306c2eb03122e640c4860d11b715cc730460d8d060624bf788730c1a18542c188db2d1a0bd46b383d51c7630941d5922c90e70624bf780ef10e61a344a88953113e246c7338ca11cb60f7c730492793d2249cb8d4959ad5a041c5ca48db823644dc45dc8bb12b2341a45dc0fd01fe338a41ac501009e14220c4c2eb03111e5631797268eb35cac4ae4599886a10dc5bd418981de06245a58b3717622e1421b8a848b2b12143798a5a83130bac0c444f9886a340a0c4c1890b2a129420884f9084e16647da8ceb32765f3c6708cc5060a0f1c1089155068e1f140a493811142227c49989532a86199e3108a4e8b3306242ca8653094a23cc47c889f12622484bec98d708b6032c2cc876d1a324f1c3e286671a3516662ca865311f2248422d85988867346cb838d1e83130bac2ca84110ca61d6422d895d11f63ed44a9889f27020524c6b80cb2fb213e46f6876f106a20949e387d90fae06f422b84590f2a10cc1cd818911b64aca41ac4110ca6116c4ae88fb1f6a254c9cc88ba8f2b3ed422b8459086a0e6cbf897cf042234e23acc2eb0b2a10442fe85990eda115c47988f9113e24c449097d91d024f1c3e28e910ca6635c06586678bf6293c34686210ace169423a854c8b3317f432985988bfb10dc6fb45999d220d2474b459581de259c2ca8cb90c9a64f4632459592ce13e407782eb0b2a209465c864d08b6257447d85988b2b62bc22d895d11f616522ccc459084e0e6c2cc972f08921e5418a4599875232522cacc8322f6330a2b5c667038913e607784f90b322e1c5a08b95172e19cc2ca8e4a8acb19cc286856b0ac9166607784f90b3217f45a5875912a6227c7258bb08eb319cc5278bb08bfb13e45c7459996862ea45c48e4b113e23ccaca88352fc9165644f8953149d13e62cc84f901de17f43ac865308b6254c44f8e4b0b2a307a3acc0ef09f232822fece5d19321934725889f12a617f434487d30c4229d22ccc4f91c290f7e32981b50ce65c0406a850d20420f7c2cc80f489f303bc27c85731966258c2b983b512d2227c47997e507c210dc3ac82eb1bdd25a67258595186d258e27c89418ae6389a27cc0ef09f225a44b68653094a258c4a08d1a92db194c252841119e6116c4a9889f19ea397c5e6496992d210341da896d12de5a94632496f8ce623c447c93931242293cbe98c5c92db316c6578675087219342fd852c92d3321c629993d0c9a32224a0ce4b0bf63ba21b0d5f70bf60d8227cc9410f5a13e24b3c0ef1965040621a810092c71f8c22d4961acce4fb4011495b8ca6193464d495981f6377a4a5c7d11c59250e425926a89f35a3427c4043851a010a4a0d68d07a208a491d493b9cb6385442c8ca0926b104c2088cc2925b2ec45a58b8f29962eda020c041098e2722495c1bf30f124a65958b451666053c5c5448d8d621232492cb8d246d245e21681da922b225cad381d689f308a41e8922c845313e4114891489f308a448b44ed8316060c01844e1a4ee49ac30a84f909da13ec27084ab25024934833925d0daa096c37f94fb28fd24761e8923a922f0f041da8c08922b30541dd8e04922752d470987cf1c1d24461d78d528dc31b842a640ef81de4e3c59b8ba7175a15ac1398b98921f454c59749098ce62eb2483c62f235524169cc8b99176e5c1c5d8490396b22d54b838b5a91db17ec3038b3287fb0ff4b7b4773860a0e623b1c7730ec602ea475c6510c9a2eba3bec77d04c923963ba93c728420b0a46dc3050fee0a4246ace6101fe378a468cb190d1923163e785a8865f0014197410d81be04321cec8b918360e7460948bd9c2a599c73748bb9bf65c1c70146ad8ae61ab213bc44b04ed22e61d383b31c1508b60aa822c916f42c48bc812122250436072810c911f012c507488d804e164caf148838bf63a1a40ac0df102917f62fd8e5c81df4e3c2fe867501de21a443883db0d1203ec4ae88fb1dce0bac60348718bf6181c62248698c9a21c2077c6832fea17f433a938f0376396c2bc864f0d1625444a993932732281c6f1828d184a) (q (ReplayFast.packedGroup 6 0x9c44ab887f12a624c448d889f12a2248c49d8e1516fe1f141dd89fb29fa206440e87ed0fd20bac73088d50a1a1ecc05c8565131206bc0a495b70b1a283a153c02902561e0c2fa868310963e5a095c02902560dcc2fa82a70af21a0c30f42a785ee00a4095864f054e0dcc2fa86710c9e1a0c34486c912a60f149cc832f108a0be43078b6d07864c4a153cb8f16f200a41b985f50ce21a241678953176e232c335884527be598417c80cb0e920a9c5b649ef8fe2356a07ac17501e91b261b980b1172504ae01489ef05ee28842bc812b197a17d413582f918e504ae364969f025527be0148b4b17662bcc4a9889f2d3e27ae17b8b78939317d434188451f2d26f67138a0b1d212346b4b949f2cad22f60ba81731a051e266878de31cd21ab621f8c0c80531e2401486ad13911fbe04a88d08f13219c0148e5a8c471044329867508722804344852d137a0aaa07ac095075606c2062ca4b12a500a601480f5018a188c0c08789166e5a04af48bc52d2e31323c4c0f51879188e0778bf681eb1ab413980f48b47103c2068b708257072c6e240f58d5a1e2445e80ef00521a04062844b0c460f746d58e3b17325fbc1d780d70d1a25541388e6701ea06bc0b781f501ee59f207ace3b075e5fbc346895510be4e44138895710fe254c48d80d704d62acc340844b02566394730961101ea168c40e88190fde1d32311c0ef0d0227ac1788e6f1732035c31149eb889636ac5bc8da30c0e0ebc0f8868d02de255413882ed0362025469b478981de0314178878881430eec20a80a093bf19cc73048bdad1a00a23c4cca10c0e277a014c78900522f523c4c02910ce03bc6128b3717ee1d962078d5489f75cc462644e182ce4342014c7650052219c5ae857904e6343a014c0ef0c9e219c014857909f500a634188672fea25449c98675288e00a40dd80ef0c9e0314270866b08624f7cbb480bf09f61e2445482731c7522a622394828f13257447d864f13d65fbc6d588a91cc113ee33a8b9913de2de2270c68310ce25449c98675288e254c9cc80ef0c9e16c4425926b065e1e243039277117a138430a923b09f60f1c8338095144e360a45ec95d11f6254c9cc89eb1179289e6c895e91a6d1e2672787891b4522a606b80fd2cf91dde59c80d9169d00a601487658eee19d4c8285790ec900a60778953113e28b44ae88fb12a6227c4a8939301de289c21c937f115200a463e4a2790ce254c44f80ef13b9219e17880c48ecb2f44346426790ce33720e2c825037610c4223830508120a4c741866b047608e40e280db138a061c3b2826693d710e44dd867513d6367a50dc40f1b9d28062088a1b14025a9444e81a31581286e9c08411140206a4b5249dd93ba32824fac3d72476275623883b729791dde3278776928f57944a3497b925600c2441cd2f1a4e33f44308d0290cb19cc6df4701ad3e0364bf145998ce61a1a221c60508861c02062c0c51bda03145d38599018a2194328894f13aa3a0468c843f110659fa4a7c653195921962cc80c510ca34644bd894f13ab0f74746497b818a03bc7408db71d0e19cc3a5494f974e03bc7408db714d232b2432c0c5087e27d474040c5818a15e443246238c9e188a336c6070bf62fba062ca1b01de03145c28e031b3257a46fb432f976e59145bc421981ae3142062c0c510e2186a062c5e9018a03bc50d82190d021664c308cbb088a25ec21181bb01de5ea4ba797673292030c319816908120cbc199953f32521ea43d698b484331a344a9939912a24e4c10c94451a5e591466f42198cda641410c466d8c9e1cf466c96651a3d08665b9894f1755031651380ef01e6286c2cc88fd01ee32ec10c80c51442438a062c8fd0d0619b4062827d1eb5086610c860713a908663038bed187608645984a2781de28cc2f4868d12a6227c5138a2c9467289c5e8861a944f193c39e8a269463181c6034a119422144a517c3bb1e5128b666f969f18c9286e3568599143628b4b2383dd023626e43d29178945b286c07780f3144243ba513cb4b16f223b47754a25944a035406b8c74944b2dbc59e4a219d862d2c06c8b78943721142cc4a15937244da508c745081128369c98c07187a51145ea46038c0e180c2fd8c26937b066c4de49b990e626e23eec3c10fb918ae410862a9403194c57a44698ce228021a0c41708d10cbe1a0832e87fb109c1fe470d8bd62c12104c70d0411088e2248222941717c47de44f9887213e242ec0ef10b9124e26f8492941301d443a4a07888e2b424ffc6d513fd280e2088a829403193456e49fd88723ab24fdc3af14f1056e0dd815a908310bc3b6884093f310dc21c8cf093ef10dc5c248678ca2219a4f9c607078210e432889f293eb37b444181072d5927ce209852c93df10e44f5c40f014d16664f5859890cf104c05346ad8d5a219a2ccce810b3215cc43349eb8b3215e443349d38856036c41e459993d616644e949eb8b32378a4f3c6731a4122a6208938103365a922ccc59904e622a22ccd8d113ce1664b38868b12a24e4ca228e6093cf166468748a993c230942cc8bd51152041c61e499d869e1d24b9046238f1259143a886231339279621b8bc5186a5c7c5fb49e18c9e193461749df8d1a254c44f8e5b13bb5a7c6d549d78c0e0f04c9249d5966e2f145348bf693a709cc60349d1886e61da4e7c0d72ffd) (ReplayFast.packedGroup 6 0x1894313857b078216a42d288911396207409b81530f6a1bf44ff96bd0da623fc1b181fa88af04ac4f08029089e1e0c2f98671025650f42078bf686930d245db8413089e10dc22b890511e527ee59b8bad0ce602e24f2c84b30210d261a4885d0ce210dc4f28671189a27ec75049e58ca2104c4f2488181fe22021a4c437140e19448bd88f91242116c1a48e90940f10dc4e98c4d1d2e28062b989d693f7193405c49e58be650f24e9c413143527363298af88b3315cc2cc45658ce210d42098651074e15924a7c43f2c2d2326129914690ab1834464425b87de2152127c94f049e094412d9080849f4bac12790b88c1b273430689c4939b130426684cf21352606937905f034e466a4a7d315211e094c96c4923a32e46140d0903691c742b4c5584bb21412326c8b90aa8913016424448c5a16a4dac12992e8906f02140c742a599b60a9467c47b1827a5202357c2ff0b7d15ae215986b0fae1f643b5810f13020a542b5445f886a117a30ec601106d166e2fc87b0853710d42078451053623ca190c4350b350a6e0da814f05fe0a6a152c20719990a8e3fe86af1c99072644f9911039218741514013829a004a14dc8dd113e07340e48321064a1874150829b054922e6bef88b1916252c2459c3c114311dc63b8856a8b7f0ecc9da89ba84f316fc13c97de905f237447989c68a331464a22446b88d614aa28bc58b0bde101a0fbd6fd0cfa2094178866303ed0fae2c588c480d301a417b806918960bc428b8c3483ef07dc1f5462b909243ba28bc62b11c6145a315c62b0a2f145c5fb8c07178a208c626462b83c2577461e89b90196301c59b856d0cf63eb228bd65317ee301c5e287490763106c28b406980d20bac31543a587620e94a1543b197b60ec4604462b986a3094625862b00d11d6e4e68be68c57301cb0c8c4d0cb610dc1a48c4489f722cc3154069989601a427d8c3485270fc4149976889f713ec61245b3b0f664ca27dcbf70b6613ec59b45b397ee16cc4218663166e035c417840f108620ccb238bd50eb610e4464894f11721142464c439108622e4b8a83a9076a306c6098a070fee274a45cc8f127265f4c61e45b397ee16cc3c1410b8fae042a2d9c8430cc62cdc06b85b3105f2f14177969f1146233c2078be7129e5c7c1f1985513f61d2410389228b67035c4198bd5087219e42d98fab01fa30f22d9c56d187901a66258c35180e309403488b917ed01a62d9882f0b6610dc59b88c9189a198c5e289e500d20ed43a48923a7f2304a464c8432ad62f0a2d9c8c90cfe19940dd89231bca313441285b31e324f7c10b80c10b9207ba464cbf7166e248c06b8c4d2c8e1d24b038a0d1191248e4218c4c905f248c5938bed105e2eea4e9c66313a527ee06c98532d3d22e632d88b893bb0c141a749cd813230aa4e4c007278a49cc405927c938b4ca49ac84c92159266e1eb88a907a92626c7a8d311d81253e1df8be6927711c41dc94bc9273305c1d48c1c92674bdc886851f2619248e49180d701aa2eea491cb2101b22c9a471c1fd17a922e621b8bd8913b24e4a27431186221864416417582ea05cc67f4869881e5e6a29dd8ed3052063a1a5c34b190a0554653434b829e054470e40b98c0e02e2095c86902550c4621e87f1051d04ae014808d1d121e244ae88fb02563b9c72d412b869604ac04680291d1217d41888ba71a3262541788dec8623211429d831086970234014834b1d123a343c4895327325c1c743434b811a396c7468029011a3a243388e87045e107417b8db6825702344a78029011a0d2c0958e88869702344a7834a903722e444e436d8e92592a1a5c08d12460d2c72d802913910d2e4998e5b195a1e244aa885f04e2254c9cc889f12a2238c2fa8e8d274e4e840a487c50696390c0ba87f1075e06c41b6881b04a60be46bf4939829e0eec72b49338f12254c44f8cad289e3882491c029011a3a2228cd395138d129e28f8519094d22e649c93ac87a722741e988a09047107c3a8851785121c021e9c933036a145a188c4310cd606ec41284452d320c4429f82172ed24f7c1e995c5017e54d23f6c7d529f91fa60b582768f1319c45854759886e26ea3a6c017002a03944e246d3812a617a364cb452d3e2dd2343c17502e62d4a30fc683104516869698253260516361dd8b86855322e422c408d811a0f040468029089e0aa43c1857931de5c322b2c5f50a59110e207840d1b3d0aa6046864f005204ac5d942a799be27446784211860a0f1c108834713364552095c6710bea02e63ac8688811b193c014812b0f0617d4b458b990af21a1c4aa885f04e2255c43f89511272238c05c8dab2d62359c15382a9058a110c71d81750fe20ebc4fd984303620db4c4686d3011a1682221c305078e281cb8c87e702de4eb473342a982562e642bc80b913990a9e09580b91b56385420a8b990af2193c01487830bea5a2c343895710fe5ac415383bb05520cbe1778d66855315e432785f50d0e255c43f8dab2d62035c4a9889f13ba255442f88cb1566378c144844305521d245bf87c5103220743f687e90e9902e615388250c9e00a409587830bea5a2c5cc85790d0e255442f89531262227c3b680b91cce162c19781bb16fe1f144fd85a91c76052418293ab141e1e24224950c865f3284c6181ca81731db432785f52d1615e4343895510be)))) (q (q (ReplayFast.packedGroup 6 0x23ecb918267271e08444da8d248423109cbdc8c63189e15941088c5484cf055c15589d1086e19c413342ab8556399435642ab825634341558d090ce2249c9c78c568557335420e8671045e34220abc12b055610cc9c781570d5a188c4be4157855610dc0ab4433855610dc21986ad2e1e19349c988f113a23712219c2ab086e055c09582ab0b621a0c307876b0bea612c1e0922e8557343c35681e98c9a399a0f2c43f2e1e4e4c4a888f10d5a1c343288e6513a2370a082c149087e19c42d886ad02e61864556828f07361f9c95999012305004e00982f70026041401280eb00da648c0f2812b03d22fc45518bb2820b0aac00980eb0052648c082843301d610fc01288ed0b4910ce014992307fb041433a97bd2726254422d989485570aac00943db97aa646c63242ab804a00a4c918d2f01de337c20e89e7045e349a0f4c08d17a5004e009878283cb04ac61841cf8af21cf2009c02900261e0a0e6c2892c910416328864d1d41004e082801301d603bc438843f0cea07343268bb11bae59fc2078db8839b62544fd4105802603ac21f8e670c9a17ecc4a8958802703ac0128d290026041468781030399004e33484291a1e0414077801303ba23cc47b80cb273221fc4818b070865073621b89e718ca349c20885fb287904166878437020a055e6328bd5150a349a082cd0f085661ac3e28105029b1934693410597a203bc009965711e623e40a4893112421a242ec8d26820719443268d24802710dcc3b845907822f22008c4110ca610e433a85fb149e00441ed852d0556254c08281030752227c00981ce8023194c21c867512a2254c9c9889f26fe07a49c098d702ae0534008403daac66112009c1cd007a004a075cdd5004a03ac1fe81e519e2115c17b8be888af648c6028675083a08bc5ff41e599e2191451a89512726115c42e89b903c9115e32286751b32107422b4645b246380a188c1730c0e0c422d2c9b92d5911a632880b881d7009434180eb10ba11a4077860f0c890d26215816c81d703ac51885a50d060d2430d86150b06250a1a4c6e70eca0d24328898c8ecb2d442b98ce886930d245c145a581d628c417d8247085605b43cb87ad0f521a0c3b5882b0a2a1d943738b850ae616945fe47658c36498493192650c2a1b4439b86fb095625ac3a940eb81d604ac5e58b2917d21d945fd46e796fa15cc6ef465591762df2322c11b137244e20eac1d524a111a62d8865481d72fe40468ddc804b00940758dd507fa301c34188910c8a11a417b85f50ce2320c5c296831b3111a60ae84690dcd2246210837101de320c5c28d992d0237da075c02501d6378a012c02501d6224446a8c130256385464899231c6a58c471648d598264e3c0954891804a22445c78d9f19225a047134891804a304c07580251c2a108c222812b27ce19a4433c94d2b8e527c42b983a827f04fc0d2819f23151fbe65d99328f6b4134849819b207d116e22d88168e9b469476f453f8fe22e4a012c74d01d6009209bc57301fe2c642cc4025826e009422287b5178a211429f47b5804a04dc28dd92302550096612813702563284bf78e67173210acc3587c513be398446a8a4f12a6255c498887f0ed6193428d8025019639445078583029261b42a64137826e309409b8e6f2fde1fbc07789df0f691fbe7378b992d16398446a85730fde359c17a87b59b5610741178e668a3715cc07f967c826f04dc2108683178a2cdc62688710a3619143d9c37110cd146e62286510f6630d42bc851a8f6731143e7938f0cd22fdcb6999150292596a234c445078a627cb43413782561ecc23480ef271e01b45a585f50ae603fc3f7813688d319cc095842108d20dc43da44698ce604ac341806d0bea183c3da86692b8e052423488910ae62edc4758bb1083a0faca3495f8912317d430d446996f2373c6e285730f9e11a23dac7b518f91ece09587b3271e32ca3d9c12b08421ecc65983718cd2571c1b881dc8f6b330c3a58cb88f6701b43388e971d221d2c6df474d81d61d343d9812b166e04ac329845b186a25444a9889f12360f7c62247b38f661ed4c918b988f6b1ecc3da8865b24630923dac7b314d2194c22d8953126210acc91986b1b561f14733984d10b91ece3d98673166e2edc4938bb08f6729a43d98bf705ee30923d9c65308b6255c43f80ff0ae629a43da82f70f660bd46b347b58ce6373c4938dc48e9b1d340958c3c8e9b03ac73099231d2e30f439cd6311d211b9e3fe80071bb61fc46fe46558c0e17cc6004627889e0f0449c46258c9a029a2d4c67319650fe6338865481d703ac1fc8b848b4b09cc2b98df687f303ac1fc4457845e37ea1fec12b180d0fe66fb86b9180d0d2660286b91be903ae0758b8f01d6304c4a0827281d703ac4fd864d176104de17a8c7281d704dc1a484370b4a217407786830c1e03ac0958c4508ae1c32075c66b10821f643eb8f1d0eda1d342158825037a03acbc082f502be0ff447287a90f5a0fe439c86e72cf20a4424f85091216607a2d2c85d01de19c4341860f187e273430d857b8ae632ca22bc12b12ba23ecbe7836385ea2f9a0fdc40f18f904de21b845706921454215986b0f8a04dc3268c4504e6054e2b98e90826f04dc43280b917ed04de21b840f0512274447888f311ea23e4498827110be248422d8817287a1a3461e8e910c42) (q (ReplayFast.packedGroup 6 0x24dc4094169828205a2296c64d081a27a4296895307c22374bfd468386161fa2062c0c51469055e0db81568cdb03742c1854e8ccf0ecc47d88e12c7e26ea302cc771b4904de04b8605026d193e14498528b332c1cb3d859883bf530caef81de853f2284138829e8c9745dc89385bb22d919169c287c68c4f01dc0c74189881a0ecc0c4461fa986577c0ec43ef87de643a30ec43f1171186e5718c448c331fc471d460d8ce227a432687d32b0253f2303c2cf1899180ea4b8c46880f195c203443b877618721f5c65707d5073621d81cc8bf71964c2645f588461eca2d7c5e90c190ad600282b48afb195c3f6456f8c0630a2201c43908050dc62118370808706f4021451581d6374a009c3130025023628a808c837f06fc446456b837e207a27dd6811d2d0c8e20a820706451196232843532410e7e76e870c86470e7c19144078faa5814a3485ae880710fc6f141cf8c9e073a11fc579047e1a2a1edca21174d0d8e38e9568868b392c44f89530bf6199c20343338822214214acdc52d023a42147ce4b171e5c4c6cf4267886e320a12ac4030e8d07b60f883db03d908be4c59914843359fc74841fb87ce077a0f4c7a50f5a591a0e2c21918b2335a0bbc177135a424a0bbc17718664ac20bbc25510064b3a0a6d2f90b764c2a084c67513cd036eb5a87ae81731b245d0401180220c4c1758012802300440148177320e04ac4f08c3f04ce3094344895d11f62f547db8bf6802321c405c801102ee2f5433a8c4d17ee1d2c6224011817205dc18980130d0610acc91986b06920044c83860f184a036c77c833f068a1bdc917920902ba0d8c755823900ee02143d687a9243a416c936857d0dd9036e0848439139a2f12008c42b30d60c4c00987d709f6043c14a80db0172004477c833f029a10acc3588650d063be419f831300261f5c27d810f052a036c37c876b069220ac1628c1b045e0a3c1d4922c829b111c0e2856e802316c41898013324602e41628c250212004421c84a52cfe2efa008cb21134a0044599410982ee2f5205cc607029a19d405c89f3029a02e451a8953273219441338dab143a399a05cc14d0cea0c4c0098109078207a42148ef902920e2455c816f02e202e43268ea130d6392474d833f0ad502e633a80b883d304241e0814d0872188c33a81fb12fa14b2084c14d04ce0c4c00985f51df207a433a882d0d12254c4988e6f029210a40dd882530d613ec71d8e670f8a1f5c199833f088e0714b35810907221fdc73445f584ce256c0a686750d12254c44f82671b56328435b8e668bb3111c11c8772829b05dc0a6817704ce343c4f380b88b7b0d8c623456f8fee460a2b2c4f5132513ee35886b30ee111a6a38987c88cf0b6411c85bc88b71d34c284457b1ea26246988ac918dd10ce25c9348884318bcb1141ed83da07c4a56962c87b758b402a8992827f04fc3da40ad815a6174c0942ab833625ca0bbc1770b620aac30f43638b621ff4a4b80068623468c0d29066855705dc2d8831102561eb4155890f111615cc487435f80f202b2188c313002605dc2d886830c1e30fc18882f105de1ea416c82d31002186c1af893d2e5d0d7e1ea98ad245e51442b986271abd0c460bb85b1187e1a0c30785150626004c16282f10f5a1ea43cb87a3055649b4938926f2272157437d86d10e6e212c3c0882b10dd0aae341860f0f0d099e18982f1002505de189801305e20c4c009878301de00a40bb831104ce23b433688172d026302133c6830626004c014868108964e6c0c0894903e20444133884b24ee0a3c93585830c290a3e59b85731879099e014831300261a0c215876b30d61f643eb810f052a036c133828f0c06160c2419676851f1a0c014876b0626004c215986b0fb21f5c087829501b6099c37c83491056006428a82c524de49c415587370ea625c44bc87810f5a0a3c2b785570ae6494424d8b2c84cf18542c1826686231e0c3038313002600a40bb83110d06212c93b968d005218542c1926b06be0d8c339857308d22e621b1ce471cc20fa4748435f9c9e3a84661845f1cdd0c4618980130d02112c9cd811103e225240c08607005210acc35831300261f643eb810f052a036c37c86830ed60d2441580190a2a0b143d6826724de49c439b82ab0ea625c44bc877e85571b6c36e9241286e4822147d25f04cf173c2e6861509061cac2a6957b0e4508be28a85830f4e1854936926f24e21b44b7f873710dd05de225835f0e7e04d4164846682af13ec4a7410388361c02009c10302ae004c075802502ee0a3c5ea826712a208ba147c3c50882619a133d3932e6e2cda130c967164505de08180130b6200940c88bd50b621a0c3078c3f238e05dc60d422f8e1a19c42d88c3f0d12194462142119f5241220f2d4cf0111041621089b28207004c0ab80eb004a17d421085b1020610fc0b986ad0c320a3c3f381e508820c141e281050c961afc08f8083031e06fc1a38005056a098475141e582061ab432683111c91040e09585f53246040c3c48953126234bc33883db1a4e08bc1f5841d02925e0466f415781d6004c0ab81e50b6230fc108864d18890846338868912ba23ec4e897cf06c62fda0f2cc2502af004c075802502ae0aac21b82110d5a5c3c9c988f12e4626dc17a81e48423055c15584370bea04ac33881030f12254c4ae889f1262) (ReplayFast.packedGroup 6 0xe7e1eb847108de463a1cec08500ee14121a2d2d10b6e478a1a1d30f049a4b52197d2a510b64a8a193c5050d3a141a188c31124750c9608882228647419c18ac19923450c0e305867d06710c060a891951e26054432c85f10b1619e40db83d3094e072a167c67902e617c45358a6310122ab2165c4872b4e013c80d42a9904e20a405d42a7854e319c06b8c6c854f034c06a8d32854b1994b69402f8b6a00bc003429580223302139c27319ea1f3c67d42738fa2267a135c67b068508fe2938de0846741a40a9422d90aa16bc11689c5098a4cba116c4d131c5086600882a483f70044bf341e7802239ea0e7c1cf1b0e1f446a641cf8f9e1f4c6a841af881a11920c4c0111d51054e0088d8e826f0044696412b80223732080c5ef02025c1a084c5ef020351a41f540ef802238ca007c011001d03ae5cd81f107da5d9a062c6650cfe52cc3db81da81430044726408d802261d2035c0111c0100ae0088bb4804b210c79b402380223a52009ce6d00230044011802500262e3c6488e272d020bac6cf402590e20092014c60f232d0096012802b00d600a442e83cb166e37ac5fb406b989a2edc0758aec805700940118cc300462f142d485ec80532c343034025805201ac0158653011a00941ce80a114462fdc0808da28143194c59b8101172500ae035802b0053146c0119923005100ae329808d004a02843c1968d018a129401540c5966e188c5ae40a18ce22c3459b968317ed0236175801280d701ac0118bc5169632842bd827280d7008c28d8bc480572f5466f83b3144500960118ca1173236ac4ef9682804700940118011171e389c2b9808d04e63852011c025005601ac1d98137014208b40118e9081433a5c3398ea131de27a2035c025025610c4c3587c5018a00ac2068871021201ac34680a10ae63a440aa862113d102865d8890913d101ae012812b014210c4c3587c5002600ac20683b30cd2254c4ae88dd11f6115407783e1062a5fec089814900d504261d98d270212055429640a188620094095986b0f8a00ac1b982190142054c5024023b1de008a09bcbb1045a2eda077c0110551031601580250cea0ecc20696a511f224844f4801305d637145d882cb1d21029e04a906a80d701ac0fd40a184322ec2015c02b01420b3c36385f5004a194408480c517a20c0a050c02b17322584730402b805602361788012805700ac46d8025025639bcbf7843130d61f1400982eb1b561a344a988dd011a38ec191832e811b00940958e6f2fde0eec218986b0f8a1a344aa885f10321f9c00982eb1b5600ac00984470d1a2554138895311ba105401293df2cae032c0a4826b064a06bc6b382fd046500ae0128189173100960088c13166e009461e83b50ae6116447c892110e21a32012c01305e23092009c0a1014e02340158013004a320c1e58e028143028428d808c814f02340508013025600941898136814300ac6fb8de3011a1ae45c2408d980e00ae00980250142023411680ef00560b3c42e8295197100ae0098025011a028409580a701de004c012808d0832028411686511cce00ac74840ef811a02840778013004a08b41e58cb881df004c012808d014204ac07780a786e2029a046c08d039e02840958013004a0c4c09b81e710ba648c66184fb1b9d079e586860d197104de22286690846219c9f340eb8ae63a5a046c1cf014202340098025062603ac0b3813723461eb43cb87a90f4646548ce9199233615cc36886fb0e6e5f6c3a9413782aa053c65c40eb839e0284009802501d60284046812b00260094218876b30d621c43e2823f02aa086409b840d0eb2199c47988f5131e24dc46e827103cd04de326812b13be39844f48599026e254c0658e511262160c370423f9cce3a4421b840d140108660aa85ea839f03bc05081898a362eda075ce970ce603aa077c0a10026009448480ee81d739bc0758ea081df2e645d880eb886e0862050c0a1178a004c0128345188900a6c5f8029178a30d459b83f9047d02860098025014203ac622839f2c0a311c4d085f511f630944e8938f17ed03ae0508013004a00a4053c2cf06e5028600980250142103461e8c450c9a2cdc015c673086e00aa050c02506263134612831711a25b74ae240138026029c6784013814e004c0508bd501d633f2050c0a1014e2d746328d2f01de2f54329851b19be4e2c68740ef90ba19c405080a716ba3194697865301de3464c918d0f0be627e457c40ef8ca619c42bc868b12a2254c44f891b1a4e0f7c69040a1814e004c5ea8cfd014234bc075c22d1a4d02860538bd50256004c67e8a4301d610c428d986b1a1e2f443e2938f2cae4f7c4fc82a708860ecc4eb8cdf0292032c47888f50b7e20bc193889b0b5a272c53980a111a6217c18086dd024a2074a5886fd0e061cdc3a740eb96ba029e05380ef07fa03ac7018dfb045a301a077c0a717622edc0098b37045a2e3a053c1cf014e03bcc91897f0cea21c4c4a868901d61f8c6f140ef839e648c0538b4b1732188c59b40a7814e073cc918011080621c4077864d0b4903be6228dfb1cce062471640a7839e648c008876b16fe1f1407784030cea029a10cc40d0c49029e59b8bb1173219342d180a681df100c42e80ef2f0205242f58bb1187e08620e7c12b186a301c0e78b368bd71934386858b0bd62b5a310c6670c42))) (q (ReplayFast.packedGroup 6 0x1f141ee832c818f031c20443dd81ee003c1a0c75907a20d043c1808d0ffa183c2fc931086831a0446881ee865b17ac33386730e02103cb2b800f02921abc33842999d860a642da42ff8d0227020e4c1c903121d4c17b832d03c20f74015992305e20bfa196d92300560cb435f86c70bde2164451887f08ca273c1e2432d838600acc91832d0c9a16d442c8ec30cba228c450891f11be0d043e2883b0e9258ec2df432d81de648c0e1829901e6053c27042ff8bd61a2433886730cea1bb414480d7082a591caeb965705fe0e843a487c50292590a0f0c1e103120bc4015832d02e20282196c0a1087a1ae40f1832d01f60ff235cc8af10fe008cc9183d300d6273c17b812a83c30784329c7530eb22472147c295051e1a2a0f0c1e10392194c35c86fb0e02003c36389bb11e24e4cbe984648ca7004c015800f01de10347858320839321140c441b5836a103406981c88ca31944329481988925cbc0f8817f11091ece007885a8da322f4a4b44339032207c2198829214506668e28199232505d63d981751c7d13ee3e98cb687b71ad4cae43b987b60eec1dc85ac87b716a41e1862485330a6436880d909f50a6606b80d30a4d061e14c818707b515fe28f958f1f0a15fa438c6011ced1b8e371820c90df3b0c30280d3192d21aeac586a28d1b1f7c0b38929171a46c21acc24706b1194631086510d1a218435c486581322192433c0bf00611da642587370ed1219604b85ac90bb0544311485b8c4214b435c83a30d19215625280d508e11e1e21b878690a3109cc378ae10f8a267241ecea114ce330a417d1fd217e06648de482d905a40c48ac824b22a120b64169027049a4092416c2591191094e12992df04964af2129c25904a64a523a0c7410a9d20a640f84b72165209e90392e1306241ea40fc8190866133425a90a4886713442678432903b4c3498b84d12125206647198ab09a612f49a148178c5e455a409c3c30782359a401c3c112210b1e3b982c69003109c4ee47ed869e0c141ea47e9806e122a2d0c5a121111f9e25c97c08f030e94a5f8c0a873f059c1cf41978f022a944a281968fc7472c82f819923351f668e4819923311f5e6ae8c6d109e35da3eacc6b1ac258c473747c78ffa001c3dbc9ef1b151ed697993050a3e442a3d9c17502e234523c4c789077a0eac71b47899aba0e9c6ab4787887233120d5c1ab238d069e49187870332069c8e34787a0b6067482040678cae019a1b2c3652ed51e065528781098a12b48524781a13612e4991477f87022722318c6312b991dc631892cc806700ccb27475788221d5a3b2c15111651d363318a968df3023498e46e780aa573a30cc6191cd11aae74989bd1d2d07460a881d08b4b104456945398be214e214fc14f053e4e9a2afc4b9098a4c04a9692f68a730ecc0aa83888a2b19f442484638cc214e2221c7d10f9e366a1eec00d05290f16178806a86e33b7cb5494c885e7110c37c85a50dce02540078515029e0edc8c79053050e37fa119ca25046508f64dc91448467034c63f4121a0be439c090913c84230aa432441fd887e03ec4589736834b154482081a5230906a60fe8211035606a481a41fda08a47b40d39186830f28840b5c0d31959050e7888eb703323caa061c401000a0d1a05bd6573246108c3358845107a5a5c9ef98ed2a0d00360fe802b03fa030c2118445001a1a040f8810d03ba18cc0eb837100d2610447e83dd2d1a02840c4868b10c203bc17980b7307a054c04a82e9047a609403540c3801a07f41b883dd07a604ac01195e9031102de0dd8187018654fa03fc5a501fe1152006c76505e2050cae2844503e218b400680bd023201fc7778857016d050e211818502860be4c1e4143884611140c281bb078a618431d862d001a571c028816b017e10240a184632e5e00cc0bf881503fa0be43d494c304650f160bf81850f1601a40fe855f0e9a652440a94e70c1e06541e286aa8e9b06142af817f0f1601a40fe84230016077431986ab0e9a061a3b2c1fd05451aae307859b0e6e1aaa3acc0130ea60ed40774753801e00aa3a7c3c100251d36061972e8e9757f443595388e7f131439f4011802232d23a3c0111b2d01a6008806885470044151473f80225b5239ec01111491cde0088e9c8e1b00449f2470380225e4a380c0112edd1bf60088bf28df700445c846f980222e02376c01119d91b9e0088c028dc3004465f46db802239fa368c011174515fe008857e8d93004464946c78022382235fc0111c811ae60088e388d5b0044620468d8022398a345c0111d3d1a260088c608ceb004468b467380223402338c01119f1199e0088d0a8ca700446104651802239aa326c0111b3918960088c0e8c470044714462180223842306c0111c61181e0088c4a8beb00445e045f3802231222f7c0111b4117b60088dca8bd7004466d45bf802236f22dac0111b6516be0088dc08b5b00445f145a98022353a2d2c0111a81168e0088d348b330044666457b802235622bcc0111ac515ce0088d8c8a5b004464e4527802232a228dc011191913ee0088b46894f00446c244a5802231c2238c0111af511960088e4488ab00446c04443802232021fec0111be50fe60088d1c87d7004471243df802234aa1e9c0111d150d1620d89f08687319465e990317890cbe1978343068a09348f785b725f5) (q (ReplayFast.packedGroup 6 0x112c0f6408d835e20ac0464361861a0bbc00780830b06112c1ea81ed801a0bac17f81ec86b70c3400780830b06112c07380e9161e07b2046c75901190c3600780830b060c340c0848301ce140c305829486831f7c39b83b9002246c2190c00f01060c342c189af03010c36024818086170aa4be842ffae962c3c07642378f0a1cb411b421793220372089c00d0529003e25582f105de02d417683d50616085c255800f05fe044ca1382ef05e20f5417680b5103a0c34425882b035d0c36340844b0cc20d6c350421785de0bc41ea82ed095602d410b830b8b0a1eb4015886521250bfe17782f107aa0bb43fe82ff0b0a1eb437c42ff85e20bbc25580b5001e044ca0c82ed07aa085e10b87a92126157c986421788e61f9c10b92f8801f112c17f94eb005606bc41582f105de1d64046800f079d023604689e485db0bb41e183bf075a3052176c80320e10b8e092812320310ac6215816d908605b204dc09b010508d628484330105088604287fe83eb166c30341d58f6a441c28e9108830b24fc067c82b035e1124218866b037a1d4cc35816d2d12555c0ea8857030a283cbc081f5044211b406787bd061a0e4c1cc823508f508863b587ad317107d60c280150042555c2248431037a18e429a853104ee07d4ba2808100ea0c343f083e5032f14140cb808283ab1d4c218986b2d1220ac0d784490c0e20940ea86390a220bb4a8f8221141e0ac44b6813d061607d41cc82e30231088622480e704410bb6415968d035d0ac6507843130d65a243b5816d00624604447854d0f4e160c0418615282a115a0eac76b086261ac33581bd0ea620940ea868112561eec1f3912b0fc107563a9843130d65a241b9860f0b36547c468940903a90a3e22b8082851711dc04140b7816e0a3a10bc4d109724bea06ac609010703540418e50841f206c72f41e78ab2495a041c21703ce020c651820f108e0a2c5cf8e7702a21adc8108dad2e0639c2145c083194601a46138b2d2e065c4c5f54217842e228413882ed0106328c6158e7710e22e7c6b981512fc1085e0f3820f2ca61d240418ca32c32648c6d68de7076239c2107cc2b01060a2c6514209b1320822041c20f0cd2085c0f385e30105083e10b82f11bce079c42482b105ee39c473e8b9f1b5a083c73942b18cca07a435396390c21085e72880d581aa085c0f38de7173e10dc1908ca3056258644218dad0692034c70d875718550c860f380d5004a0ac206acb9f01aa328c03483c1042e079c6f38e71064239f41b08dad081e035c4e388f7119e210c1b69646864320ac15840d5973e39c4bec88a310fe035410b8de72ffe39ca158c2171bce39f473b84372ed5085e10b82b11ce61fcc5cf42178106344461582171cfa5a3473b83e91c79040eb8f83e30205085e0f38d111066085c65142b19b5a2e7c1588d110642386c21c8c2b068226ea190c2b11a220a340008427042e328c0dd88a9185638f41b08e7d082659641904361ac32079a1a0c8f127260d0210bc21718550a2e1458e7c86835f4c73942b1856236b465181bd18560d0473e804305fa0e8c70d9799029e0ecc32e84591ce223cc9e388dd06c10e8e000844f27560e8a1a0c0010cbe5e6470d93ab1c7a0d041d38a671ced0ac60f385551b590a6e1e3852884130a6c9bb820926f50a6e14d880510224dc214dd379100e4db2104c80b26dd020e6158083194608247288217909e39da104c083194639e461585f903ce082470d814f082e0eec10b8d1102e66214517883107c2225473e88dd0f920e3210bcc2b0412386c1dd80831946053c73c85f903ce0ac4c9c82171cf908260f3829b10920412041c29b08a239440f386652b8e00341a982f9173e39e461585f91a2205cc0a48d73016a0f0c04a86d3310a4104449843f29460214041939320ae41448a4820888a339e42288e7d1856079c5548d110d96386c0bc8e7688a339e40f384310b5634446159789116510f61f996cb27ed10960e2877716ad10267618ca701a636c21fec1a700d10aae2a882ab03490eae1d58e04876f08ec17d415982b20ef41db862082b315e41d985a8802300442fa862502b21ab2008c01110ba146a1fcd0d521c6067486843eb8b6e49620fbc1f705610e8e71e8c2b1ca2328c22f8e76868310d471e432d8fbe272214dc4ef1cf21fc471e4295852a0284015800f01de0e8c345428f884a616a10bc16f106108564218e8483f71994a5981db306e01d40f941af835e181a0f0c70d0e7a078422888f3113e0a3a0f0c1fb0a5a105c31041c981e60722020d0db246248bc91a9233008248a20e4c29921b506be015818903920784196829b0cd606bc42087c5042a003c1a041af80260f741d9800f07a202840d78217226106be218986b0f8a06bc0aa868a87bb003c077429b865a072400783dd01de004c14d86c90bde034c08a429b852a004c21a83b30536299c2d743dd8026003c077800f07660bd417583cd0e8e5eda1a0c34105d65b7418b42158cce19cc3809657001e05243388215276626ea196c1890392078419683eb07f20f74007867087f31db41f58b7f01ee0c4c3e296570682052433381af0ce50fae00783d1001e03dc17a82eb05e603fc1f582a307f21a040f7846508aa593cc0d432d831207240f0832d001e1c0c1e88167231e0044310851b0c461c34533432d937e) (ReplayFast.packedGroup 6 0x8cc2d14279812a1bf42fa8233afba5ebcb9241e3839a0c4c05b82f705f2160c05a81e3209e577c008903e83c7026404b85ac839b1d4c077416b85ee02dcc9182f90bda15cc1e285f3012a05ac00683df01f61d4c3068207082a239c09488632fb905ae2f986e101a609e205bc1cd05ee05ac05b8ec301e61d4c00884e0839b0bdc0b580b71d86212417b895e816f07343a983c5084600340b582f705e20be4c4180b70ada03fc1f1811b087e19ec89691371e463eac3d580d7227609642d140b780d207343a983c502d60bc417c823301f602dc0f1809508a9078e0068129025e032c2b3994910a6258c94c40b7878a03ec21f82f710f221ec9c988cb03c605c414c8441016e04ac3828188853306bc38285ee84670f8c0e6c00d05ee0bc417c88492bba533403481cd038a0d820e6c23300d20bdcaee982931da0bc400697ab0cca0be40e68095012e332c1ab8373031e3c6a119c23300d20bdc178800d2bba5eac0b582f90ada03fc0e691370b0e025a119c06905f20bdcaee94cd31da0bc400697ab02d608cc14c8cc519a6028cb5c8cef0f9621ea14cc0fd0a12350a119c84900d20be417b95dd299a0bc469f81c5812a419a051d5f3071a028c18b9421067e53220b5c34505e205ac006811b046603fc03482f705f235fc04a81cd038a19d20e6c5052bb9071603482f904660d140b58d7f012a03fca2288af10fe04a406595dd07a505ae17c8d7f05f20bdc119834501fe01a404a8299109205ac178811b039a071433d85ff0ace12d403490230baa0a1c74486271e3507360b5834505e2046c17b80f31d9e08ca0b5c2f7046601a414c993902de0be417883452dfa242c424809501e603fc80b816b039a228c450887f04e204bc2b386a70bd21b4a0e6c2f703ee36d40e68c7d00d2397c204416b85f20bc417b823300d20a64b7e890b01e602540b59016868b01a411982f705e20be436d8d751b5e02541a280f3194a106c06984d71a265bf44859016868b35d400695dd0236344c07d8508853316d414c852704f3106c1ee814f040e193c1a2423385ee0bc417c83c51a7a08cc63f800d2bba339c08d8de901fa09e4284c0950a0b53348114233838608ca26bc0fb0252278c43c86171e41134e5d38b7916962e144118bb684670bdc178823301e618ac1e244d18c1602d41f287a920b908563058214883f106cb2e4109821257e20e6c41f083a31f20dbc677036e253c083861d115622bc44388d70ac20732267cedf2bde5322266c0d90ea214aa265c68512dd0fae93983eb239d130e261925324da115c92144c9899212bc25c925e899349041f4923e898f0e4c93044c5a4ee493425c92808987130c23b84b92479130e928845f2481130631789072bd635a225fce8d27763a1a255c4ab2aed125e25584968107135c04144bd8992020a25dc4cb010512e626380828133026404144b78aee020a25ac571010512ce2b480828963131404144af8986020a256c4cf010512462fb8082891312fc041447b897a020a23bc4bb010511ce25c808288df12dc041446d896a020a232c4b30105117e258808288af12bc0414451895a020a219c4d30105105e268808287d3133404143e58e4e020a0c3ca21030d0f8e0068136847f17a411f41578cf6055a149c28d05250f862798244879f130c2bf43bf80761cfa192c3250ec10ac6158875281870fd406143bd8e9a1d4a148c2a90521064e1548192874f0ef41d983a71a890e961d2878117b90ec633294b30096268a1d6c613323e08b21d1c6e909110e4e2608082813f4fdc04f883886ef1bdc3c1966100d900be0178eb286db2844324436186c22654662436181f603f469f435b8cfa21aa04bc097010509e61ad8069001a19945ea82f10bc609841b9827918890d6e60d8069271e0be42118849020a620c00682f104c2046c5fb8be71826081c896423384663b0c6c943418d521fa2043c721010e19f4a044187830e36da171d85905c640a4866432187821632186c6d12089069603b981d29e6063a0cec19500d1066e0ce819b03490c2e1eb881907a906a6b4494148347068c650419d83522bbc0ce81a1207108b6116850b01050a7ec2282ec83470544733419b8336068c0cf903a852b1484be442778cc61d4a108c4910105056e63e85a30c9a17b414f86fc828b10e444d41358f9e252a089c53f176502363ef846f039e46c2007c2f1001e044c33f808d0ea60f42089c00f022614dc2a3876f08964e6c0f88a7f05fe002c4ed400f822614dc2a3800f010606f434081350e56126c19041358ece0c2c06e411385e2044c0a2867f026a112c0f882eb05fd04d60a2867f022604d4abc800f0106160ca5c8acd2b5a056c3ef940909d2139c1e882290d620bbc87f906903c3073c91b414582265eb4046411385de003c0418135093a160c43a814503c2084408982948423126c34081bd0cc2182c50b83770a1609dc24085350ba6084214ac1af1056212c32941e1828a003c0418135093a139c50b83e703c20c6414a41ed82ce0d020f0c6810302163c074802b0ea607843d94145826a1a0422598a0826b0c34177800f0106160c225835b06c207b4046867f0cc253aca5c87fd03e2044409a8a090016051417580ec828b112c0f88145001e020c2c181bd02b6076c3ef83f5061e29fc2a1850f032e1cac39780ba83db))))) (q (q (q (ReplayFast.packedGroup 6 0x2be1c984bd216101363a9866104ee1a6434b8291009a1fac146404d816a0f1c2e585cd00f6553405792b3009a0fb4384429185860a4213bc7530cc201a413b8245090a225c3f598c90de61dfc0d342778ea609dc0e84233a0ba08cc82d42778ea60c6434d82770666493218cc75306321a9a199d277097a419a18cc7a903a10b0e93584b120cd0a46926926b048a1fac940841720cd0a36926926b08a2497213bc753058609dc18286350c5a18bc26090d30306177414682cd07161fdc3fa8b1f2cea0a44a9141d1898a1a6c26481d0851b18b4317828c825b04b418c924308a2494a18cc4af08de48f218bc46521250bde915922908be48c2161c6650ea50a36a4985dc84274a44a2d4137812e06c2011c013026e00ac3ac826b004507a61e49768825b493c91f845f24c104ae8588465268d010e3dc972880370bcc59b801b17aa181c0218c4d02562fdc0968c130d962f14bd987cf188904b60088043189a30941da81e908b104ae0088043189a0bcc6128069271e2f149e88c1305362f9c0f497ce808704ac00d8bd5025a301c088831705ee00446128b3705e6181c41280f70cfe06f4034831917ee010c9d5828d0eea10bc3418c1301d20ed416197c504261d6a18cc2f70256006c5ea8b3705e6112430386c5178a03dc4cc8659188904b60088c25166e0bdc00d8bd505e6112430386c5178a104409580f71f6a23dc43f812d01a658645fb431780362f5417984490c0e1b145e2867f062e01a217bc01b17aa0bcc22486070d8a2f1433f806905ee0c5e42182b1016e5c5c0598c13188e17a43e2861a85ef2cdc25a8c3c85e7306c0e4c011184a2cdc21a860700d20ea40e49619056200945fb8c13178a0ccc62241c980223094626841303d2114a095c12b0392181c00d8bd50cfe118c03441c98c0e006c5ea8011184a01a41798bf7271e2f142088761180e265c47993991086072462642f38c0e210c6268011184a103c303801b17aa1d84603899703d323cc9cc81c9ae0e3112095c60700362f5433f8011184a4e6c22483a91835006e0088c250256181c421801a825704ac5fb8011184a01a4b81801b989a30f433d801b166d04ae61e8011184a1fcc59b40a38aae15648b1407f8b1201ae05185870b0601ac03f81e90ea60bdc034407f8b0e1d4c035802b0b0601a40ac812b03920bac3d2923305e6436cc0a8eb5056e52741b8807f22610bce17980690056215404a905309e2242c91491310a4603fc36d412b80d6161c3a983d680d7161c2c182f50146159c177802b0eb20f4c0958013004601ac06b888085af0bac16b818114ed02360b3808c85ef1d3c08cc3d72fed02f62c383d713aa48b2007c0bd001e0462178c28b20a9003e0078116853335843e78d6485130e941448d530742351a144d4bf075509e685f84b9213d08ce25c90548433001c6f0880f101a49b20f5c0c103d5081e93084bb247d07b60f682068217042c1de4215a26a122489d4207a0aa417422f905683ef1f043fc41ed83da490c232925283db122425d923c83d714c4289409d813a51f403741e3802a122a0efc3792a7d074692184c724d906de3688006834348d4830819f2399055e85e936108e64d42082c151021102e6829922f0342470a05bc5870429004600882f1017202dc5c240b98146004401582f105f22eb45b68bb72ca607dcc91879f0f4a046c4dc8ba707ca12cc8b940b78146004417b80b9020a2de405b8ba7002200ac330879f0f56028c42486a51326642cb1641058172028c00882f716f202dc5d382f1002200ac18c89b90236161417c8b6d0146212417b85150c622ecc05a8b3702b6084404d882d252640b205bc289083a00ac32d84b30a1a1d4405b8b4b2bba032c23540b980222eb205bc7510cb6107c47784cc81470044015884905e20be405b866f0cfa19fc5d980a3324602e45d68b6d16ba2e145db8b3713722ec421f882102e607ac2c58657115606dc4988b930afa04145c740b9802227aa051c0a3002200ac03480b70cfa2ecc33f82f116ba05cc015867d17662eb45d38b85176e055c5d840a380220bdc5bc8011005602dc33f8b5d002200ac03480b70cfa2ecc17b82f105f22e1405c95dd31da53340518b6c8173621c455889f01721adc5a5416b833659bc11640b7816e004401588490b0e0bdc17894b902d5055e2c58156839b349c5ad8b57167207445a7416b80561a9433284d2816f004401588490b0e529a008c16b016e004418c82f1137105ae05b801106320bc408d88492289056e88f92c905824ff207dc5f90da5029e66187291b9d004605b80110cd2571c17b8011039a02dc17c816b0292029c2d686fd040e0f1420c93e701965f7446687d10c51029e0e680b73246029c189856f0e6e1f7c30a9272814f004400681cd06260bc44b1885705f2214c17b8423016e19a40ef83c502b6029c230845d27ce25343c5949f026e160c07d90231dee44842b5896d03421d742ad91390d821a3a0adc1cd06260be41dc40a7814e03ec89840a78b3208640534011839a0c4c05b992305f2004423081ec802305ac0e682f705f2004425285a32e4a229c4d09605094d004600881cd040e073417b86fd016e648c17c831302b618042d7401182d6073420c8313078a02dc17b82f903c623649038233209e0a1c6ff8011231908ce0938279094a) (ReplayFast.packedGroup 6 0x53ac00944cd9736004a264d4b3002507ce0f98012898752440094499a806004a238c67d002511ae349801288af1a44009443b8c16004a206c84300250fee33f801287cf212400943cd8b0a004a1dac58100250e9e353801287271a9400943878d46004a1b6c6a100250c5e34f801286171a7400942fd8d32004a178c69700250b5e34a8012858b199400942a38cc6004a147c66100250a26144924f08ae48fa144c46d072648f213cd24f07d2494a100c46d08ee49820ffc0130e36198439d87410175077e358848a827b04f40ef805110cd07d60098051001604f40d280370cca512a0b4c1690c910786b0f8012836b2e3498d41b184e622cc48941afa45e470c2db922a835b01ec3ff41ab8a7e1a1c8f8419dac32004a0b8c507051d04a6094817083130cbc12b824923cd061654a8a931d9105fe861936508e64d520b8d0411e1a02e20acc5f9238d054e040941a825717e437b4129811602e40cf81aa8233198c421869e822b128c2e440f7886612f499c40ef84f242da072c4ad08da0e4c84a40d9875604aa067d82b2a99029e7618daf01a63292050cba5169203645bb408f82e20354c40407fa6020c5c97b402b80fe00ac047407f9d2e01fcb4680a080ff029c00d80cf01ca0454069807f1b6d039603f8caa819f01fc70f40a7802239ba050c06d0022006c009867f08923b0c2b680a11c26327c2fc865d0c8a37e444e40a180363b0c71a81151985023e00782ef1c0501fe047800f05de01fa047ce3500360f0422c88f3113e029a015c011058a00ac0348c2317ea304403f83b5138e2f0c0da88f2805700440158cc31b9e034c73784370eae38d2015c2c5002619fc22481f102fe53acbd4802a80ff004c33f844903e205fcc2094eb07ce00ae65d84c880530bd400740138022004a011c40d112a09c446e88f52c81004e3a980ef0026181c345808f0ea6008c0aa802b02ce5a343c185f1005100ae1d9845911ea09c4011868b02aa028404784490056062434083b308b223d442f827111e623740aa81bd104a033c0c2866b086201fc3ee860108760bf40d98725005a022c0cb85c1045900ae011800f0ea600ac0fa860f03661da40458097030a01ac9f540a18d1605e4303408f814206bc072868b0cae023a072c1af10561d4c32840df89324cd423590b6818f02040cb4057869a015c0ce40bd8ffa044c003402d818e0db2007c00f0ea600b4006800f0eb20f5c06797f6801f00b49c7800d0cd2003c0ed894d2bb6038410082fa801f00b433f83ed03e6610405e80e70b4e003a05ec02d0b0a10a4016951507da19fc0f8813d23021314198402d805a1d4c01682a502c2057c36584292bb619fc00682d705f6037c0ff830b0cfe00b421495db054a057c00681610d960b5c17d881530820adc26180e500d202f426798f302a6525404b82f11b110396016842900d2003407295db054a1b2c0af81610f120f5426182d705f60adc82980bd099e054c04b40e58ea600b6034802d01ca046407b8097012a04a40a9c66506ae0dcc4f784ee825301a4072802d023203dc04a800d08921b141eb89d50fbe078207bc4c30cfe00340658153089253ac0f8806501ee05bc2f4812910fa09c426681b082a70f3482983a70511046600680e5005a01a40ac8119079a054c04a9053141221d403b81ef0d020a8a0a9c1190b5211c400685790af610d41c381ae823301a4006815901ca00b408c81ad20a602540a941ad94125a1c43a4119801a0f5a072c02d001a00ac33284c30232005c07280532ed207cc1eb800d05f60b6476f8b6c823300ac2618665005a00342d383cd017a03aca4c81f3293e076a05ec02b16da155415b84ce805b00b49ef8069001a1f7c1eb89d5124900b608c94b3271a03ac09e91810cfe199451480f702de052430f84c327be01a400680bd202e413c82a82fb00ca0b8416c85e920c206b444a8899273221fc09785670a3e0cc401687551aee352c3838d7c817b025c05e83d713aa049c86d4119801a01a40ac93df023107fe33283fb07ea07fc0ed44cd801a2752075c6650cfe03aa264c6651345131e1eb8390898b1e8c2a644c3898601dc55088752965130e33f8b9b03e201d41f6983c89833ad4b0a818e894f1984ac4445388a648fa095c12b2659129606a82608933126423d84bd264912668548457213d11ae232934c80e701cc24c446388c64c9c84b847b263d118e23184bd08ca4d02231d0a108ae42aa22ec5c7094111562eb95fe88a74164232924e88831f444a3443fa0aa11cc91e442f825a1a7426144238aba107e2ab9134883b1ec411644198fda0f5a20ac59d1cdd0f8e82a84af20b90f7e1f183df096212bc84643e3a5de422425d930287bf421420b92f087bb424c97b84b126190f4e258924287930f04bf99902878b09b4abc839087731ea435343ab87561144239909e875742a42589324874b4d7c25890b8874312bc25d90ae871b51f438c438b89f6323a1b8d067249a119492e4361868a42d484e84b921710d161a2933108664cda1a2c4bb097a4daa063c0c70c910cfe11687b103390cce3fe8007125e1eda033ccb91986019c6394295891241620eac7b5052a075218cc0cb00c1081e1039058858732dc0a782919c560544647428da6da105c9ae4277896e0d2a057c0af266a4d7425890b6815f02bc99684ad213d)) (q (ReplayFast.packedGroup 6 0x41a41ca89ee840309e4100857e84f309e4928453d93260db21dcc3b9046914be07286e70469123623885df2b361782229d3bb1d2d0a9e1538b5e852b1234a04425984b20a520d4c1a908a5142e3fe87170ff21f041c744a78f520e4a251d35726d211cc864410b821615521f1c2c506ad096612c8473082e494a1c6ca5f20d9081e103838d07c50a56927829524c1122684f8417267103c648b80f1099106660cc84890fb1125642b954c88eb05240f0445588c63a0425b8bac888b013c44442238446142c25343d380aa016426443a1888a0642148c29106260554161436188e210ec18b41e383c60d8497c841725f50d86244847326050d161b083d3092a18442e6834486c30e841b0801a822f045cc3d8486822f61eca4781172c56129a0abc15724b21224831443f85b213ea1e9d1c132ce065a1d2c3c328a10e8604d801a871b081c20b83d286ef0f5c49d905286c3025c5b64345a0b2096682e846f20ad083612c8581041a11cc85f4259a6c64d1c24490b0841b11bc2c041e3a112421c237908c83bf14fc1c941a9887e1144258905682f735f46ae8d791552332209dc28f072502962408a40806b00d4052905f08e6498a01ac03524a9048605280350242429c857846f21710486090841708e64d3a090d35f09124d12052c03520be1eac92a848924f100fe1788457090e121400b86b50d6651ec289857a806b00d423a803f06c2029418590c309760c2c9ba40a5807e00d41d083a4807f1ea401f991f08e21c4c1a894271eca048405283870b820e4c0528015003e15ec1e6851309461acc17a8734814b0b141478eb4807f1eacc8f84710b624aeca1394f50e2600d41d38393299e0b14941982b218612c497191f5236a0d9c3a5824704961cd43759206806b06a401f813b02f653d492281e3006a54bc0524035a9ea4bac7b281df32ce533c8fd928306ce01bc45f88c1285e535425085b108e21704a9c85432a5e46ec88b92cb2b0e00d436786b1041a5054189885683bf53d4975828f1eca4dac256935f0a5e077c941825928920ddc2dc91fa84b33d942d884710c92174c8fd836700de2304a6a9539100e46ec9ec937283c704cc92241a98aea491209dcff91f8a1ba409d417b807e427485c81338dd2078ca13403f9eca1c94099909d1d9600fc85a83e9215e05ec86093d9207a1354147852f03be53d49419081035216c4238952f0c9202942e9859f2095077e147852f08a906a61bb94490b72412a0bdc03f102242d201fc4a10b9a00fc44b87e300d100fe250952f20e61b5c2e6904b0b964a0c2e084711d961c947b28543203a53d401f9081014a01bc45f942f041a0c4c40290c1273e06a2099c34502f6128409984171eca17340ef858324c5077e44b87e282f70d14099817b112e26020bdc433082e0f349ad4133882e10cc392813326b605ec9ea88c527aa4ba4a2495ff08f227b48fc92830a7a45f4037838d222905ee219841702664d6ca9792c504b215d4a7a92e90aa6445423885b11fde3d94147852f0c92175c2e9928323f20d9c03788c11186535443695390e3246e48be805903be0d42099c4171eca01a42c184a10b62172c2e6952f250647d4903991d29ea018c36b825925c60d9c03788bf118250bca6a820d2a7205ec18991b502664602250d41909421ac40f1458385e2115c297857b0b82506425080210b2d0d1620b8725068a4cac185933a8b034d4c20b90a88aff49b4237925e8afb10444fe447b87ae1dcc1ea446d8afa11ec854846d216111ee256847b268d15f69ae90b708e64d321c5c1350715117e89a845f227512f6923923d0ac644ca119c30b0af103de11984bd097610cc92040ef81de03dc9b684bb266915e62bc9353264a12ec85445798af2117c244909e8af709f43244579a17e119499c4577811626c420b882e880f39547068155080d06fe0df8017134511f60de84cd03e202044f6844b08fa52da25ec4bd046515c608f83fc8a2b08cc25e84330976145225ed26d097a490a259c245090a1fac24386b12de608d2231c4b509662e9a144c28f0a9a152c3cd8639062d039623180e508c615c484c84512145046614481188ae71ea43d583a68ae3118c23984b1264115be8999139097244ea12ac0bb021e09522b5d11f2b06038c2534425809e01ecb7340a7814e10943f9886e8ad303b407980c10a590d0637483408ab72d045a4855b1689158621a836e8abf0bbc5b5455b88725daa08cd24124a2114492f40138232004a253c4a7002503ae07580128aab4fec0094547a246004a1dcc3b9002510be217801283a30744009415b82b6004a268c4d1002502de05b80128a7f1efc00945378e86004a043c08700250c0e181801287630ec400941a5834a004a0b6c16d002514c69fe80128a5b4b24009435b86b6004a0fdc1fb002514aeb1c80128a531b2c009435586aa004a1a0c3410025149e2ea80128a4b18c40094521902e004a28fc77100250a961528012864b0c940094327864e004a012c02500250316062801286af0d5c009451b8db2004a28ac6cd002514362c780128a17169c00943318662004a284c5250025088e1118012863b0c7400943398672004a01bc0370025019603280128a0f260c0094505959a004a049c093002513ee3b0801289df26ac00944e1b296004a26bd7170025134eaed8012899f) (q (ReplayFast.packedGroup 6 0x13ac0be82cd2a8e0f3c0138e1925ad00a68e181af0b72434c09c86df000d005e06a83030256024a006c3a303ad002e006830b00d61eac014800b011615e406083fb037a0f343088485007e5a344c281f10182112c2668cbb089200a403583cd00d2002c04b83fb000e044c2f384870c7e005a014c00d05e209f406083fb00d6659c23e4017801a01ac30882f104fa002c04580c1037a52dc0f6400d80d60f34060800b001a00a43d6808b01de0fec2848069012e2e9c04d808b2862165424384d5112e1bbc5bc80172e8200d43a8855f2e9d00a603583cd0016022c3d380f1048a037a006c0c107f61424006806b079a01a4005809712590036060806500520304006806b079a01a4005809701160c2c0c6832100fe003426684cf32ce1124020407f80520304006806b079a01a4005809706420634185827d011601fc075996702e101fe00682c507f60c7429b847d00830f4403f402981820b141e6806b054a057c0b089a3025e1844086802880170304020800f00160bbc062400b822a0304020800f00160bbc65d400b822a030402083cd001600a607580290181002e162800b2745045603580c100820b141fd84fb099a28a40628051025e1844086c27d058a06f40868114825f019406040ff83f6012c3bd99330999010603587ab0f321e9400880ff016a544413a82ef0fde04bc03580b5048e0f344b480c107f607bc26781f30ef60fdc22487eb068e08a4020412f81820fec035844503de133c0f999670ef60fdc224834704520bda07fc7ad20cd028605080ff1d86034c65540ff81423b0c6da40f1818201ac95d84e3099903060088215018204c4097806b032a01ac308830b04fa3de427040c181fe03c40608131025e0f3403587ab03da190400b991281ff03c4035861101fe0c2c098812f02e31eac2bc40ff83760bc422b827d079a01aca0a84e10d7619040f581be81e3030407f8021002a215c0b2801f05e20f3421482eb2ed10306098812f01fe0f34034806b042a0c2c22b82f1018203c415581430af6066400f84a906e253d4a67808102e1066610a8457018201ac178812f079a01a407881430af60aac07f941b033253d4a67959702e3071cbd640f1842a01ac0cd40c1842a01ac308859128f603fc31f821504fa190c035812f0262184427085c30b2207b43ce81d901e205c41e6806905560f541eb85d9018200c20ecc2370e620952078c5930c21030606086430c7e0854178827d01fe01ac0648b350331030606080ff079a0bac07940c1842a0bc422b827d02e204bc07f83cd00d206ec07881d9054a007c01380c10c920c6c2cb82aa863717140c7417182e20856098812f00d61eac07b417180d605c40cdd967033304c4097806b032b1eac0f6417182e261ec098812f01fe0f34034806b055606543d58799038e53d40f64195af5a03fa0b8d87b002e04bc07f806b02e218441788457079a01a42e185cf0556050c2bd851309521b0c35d87450ff6111c1bf82e482e304c409783cd00d201ac0ca8199033655840b84199802a04c409781990702538a0ccc06b091a17440b8c7ab02e1065609783cd0ae106361e6806b0a3504c603583cd090e04bc098806b079a50c4034801500b201540c6830b05e25b1424284d90d6250540ca803f0332419a0cac3ff07e63b5c7b5834f1719063602c801500320f34034806b07fa065408f818d07021eb42ba835a82630f340358244825f03fc03582ef016903fe00884031a1e117c201806b079a01a418d8097042a159c097857f01fe16342528459058a23dc47a887f04e204c40d980cb01ae05244d38cd2825f0f3418d806b00d2025c2b3812e88bf100c690412f825e21fc47b8ee6880701ac1e680690636025c2b38011080621cc2329803025e39846fb8dbf10fe103c22f4465863621cc0088403079a01a403580970ace0674c01812f1cc237dc74b887f0826117e47b8fb486372d741e6806900222e6418d8b79175a2e141e08518863706741e680690e162edc9c9831a842b26e408d83cd00d201ac10a845f012e3bdc77a90230aea1f0c309807b21a6005c2b7864109c1117e10a811b079a01ac2ba913308be432c75a8969285212e425d913a88bf01ac1e6857522662e9c291913d0f42451210ac45f02360f3403587eb2046091410a445f88be046c1e6806b219644d4899896908ca408a22fc11b0b32046c03584770992117c8994599879a2e9c03591330a46117c3ce913c899301acaa9447780d60f340348097023640b408d806b079a01a404b84770f5640c223bc06b079a01a404b811b08ee132481744b99d5e3ac41e6806b0aea5054a0c942920561aec81881eb0972138481744c9861640ca259c4b304590b862ac912482ab0b8427d412389d213d427f843b0bd201ac49d878310a60a1c31383cf0036436c916922b0992463c8e181230b7605540b98d268b2f0bbc1eb458fad6a5b0c3fc458d878222ea2c5c55d22b5158e2ab856322b90f3e86d9231245a0f3c91441558b1605440aa93e918a5162645b8123024a407a2c3c9131f4a09ca2c2c10716c10e660439409010a0e622c1d53f02cd0d8e1b196bb0469036e3c280da8b03037412a438da7762ec2129c253071915fe68980ff19cd154e01c8b6c88ff2e9c5bc875101422d245ad8e6f0cba11fa142c28f0a9a1e8c1c94279850a) (ReplayFast.packedGroup 6 0x91c21d80b4804711c412380c50045011612380c5051e02d401b804509f6011412380b5018a0a3c04984ff0985024e123807530ba0b64072877c808b091c7a48011048e02d402284ff050e189c07280c500a61e0c049804910ea564c077801d0f2e082cb1982ed0ffa03c42b1820281df1e0c00e80ef0f5e0b7c285839505da03c407b82e123d503de2dd814d0ab2459a078d1e90da24bfa077c0dd0f1a1c8c10596330ff9024e12380b5008a13d406285310a4a091c06280b509ea1312022c247018a011405d828f0f3e14f2022c247050e189c07280b5018a014c28088352b2603bc174911f01261bdc02240ef80a6039412382870c4e031405a8501106a564c240878301264f3c87f850681cb091c05a80c500a6039407782eb003a1ea43cb8501106a447cac9896501d503be12380c5074e0396008824707aa0394175823b0d62091c05a84f509fe031402995d5003a1e1407887a30a4a03bc24c40f1848e02d400e84f509fe0314029854d01df2824075d7752ee615647ea40e587ae0f541828447016a10ec27a80c501ba1fe4543854c81bf001460c8307223d03161da80b4817713dc05a4093865e024c12b8251252e03e494a40938126062412492e70b6e4b7a049d2c3257a16dc8ef407188b24e943c84053812601c41da805309ba139c1444053812601c4062848101761c8402940bb851e02ec287866c80a7091c062842500a624ba062c0710126014c52098cd125e12641da84e90a3d024e12380eb00e2024c07280c500a60ed412382fb01be08b424085350a8a043c2c097770f5e1c74390849f081a41a407187db07aa0f5c223847b027a1064c5184291b8e0b9206fc07101ca014c06f4093848e024c075c07b10e9024e03880e500a6024c21d957920d2118421d95790071024e072805300e2024c19c808708c241a2074c28f01d1039603884dd0e260ed414780e501d302ec3ae868e81cb139c26e83b50dca03a2062c071018a0394389876309ce0ed407440e5818a01c41da80e509d20af4074c99306710396062805300e20ed411680df8876037a071c18504562a241258f9c818b091c212805300e2137414783b501d2038c26d84810a6a031406fd579125d0316238972d093a0aa44bd4053848e014cc97805300e2136c1da8507048e5baa029c24700e2039406280df048e1ac424d849f00a60b0424c8639076a0a12029d2c1076a2904296879500a60704288821d043600c41948283028e0de41d083d481bf01c4123828f076a039406280df01761bc4520899306da10eca0482bf0182236419d81e131fd037e14780de81cb0ed4147871309ba1bac05d80df8a1e1a3c1608530818b091c062807b30b903160628071076a091c1168481090643fcb2a8506818b004403883b5048e13a426d843b2af203043c1815b018a290412780b921fe003c35883db02a650241ce839505da168406980d7077e044c97a40d7824a0254301916681a70c3484840c580e20ed412384db0182056c31c82c1050902e61da80b91481030615c82b7148101c600880708173014c2b4408b81762a6410d407f8036026c833407180fe02e403894f5048e4a9c04580c1299e659c1ca82ed07be0c2c13240c180e202e403f8247254e03da045c24700fe4a9c05c80710116659c07b408b80fe091c95380b900e2031412383d529ea533c069800b048e294c17d407f817253d412380d7299e659c04580b506b20f5423d80d30892046c416826107ca026c005801d104e157403f90ba8117035c05c80c108e253d41478247016a0d6404594f5061600e206bc247016a01c405c80c1045a11c41478515070d034e223847a818b002c11640c18c22006c30994f501aa41ba05cc7ab323e11c4059c28f094d01c6123952d00e1022e230839280ff1e5c01c4071aa5e01aea7a8247084a24ba032d0892ec24c0a02bc0d5026d011e7438069081a0c4c3e986010fbe49cc7438069062610343ef800b0fa6499c02381791d19011e2f482c507ce01a41dd840d062639642038a0b0cae0dcc2208357095d010e70983c1182101062e68190806b140c0724029ab06015a013c5470aaa010a011c28f06d900760088e61004e00a4005801b175a00741988cb300461ce474b402380360f0401a85e90052067415880b31b7e389c3e280d3029e1d5c01197e10bfa0bbc6c1401d80360f04013828f0052002c690801d196614ac2088fa51d25007600d83c1004e009400e8e96804f398403483c10052002c02383311d22009c5d6804108a5011e65980690e72398403483c11d023a5c32e819d1b7e288c5d640418052002c1988069006a0674020843b1cc236fc690886906e50106014819d00160cc403480971cc23a0422a8dbf1a420f0406b840f158e5a9201ac02900160e9a014c40d1d2e010420683e70052103401a804100363a4c2098e910d5615840828e470a5232ca020c0350082006c74883c10ac20074b468e468083103474b403f801611c4162836d006e06044bb80ff07a6659c0d4403587ce3982014ce931cc230f474b8aa91a41009e21c8d20803b3a441598d20802f005c05c80d50fca012c300801d0b6206bc3e18028803b470c01384fd09e21394918922924561b5403886ff092e24349fa84ab008e37844c392010f721bd400e4027874e148437b8471006e177c162849300f6)))) (q (q (ReplayFast.packedGroup 6 0x3c41e865f2e4a280c11897050f8a1d2406585e90782116447a82712fc2052400781bd0016007404c843b1d0e38b404f8783000a1084052830910a2637c07a978b3162392407bc37b1455026600580b50c22026425a84d12161019e055800f04ce036403340ef973202ac0078b4b003627dc1d28a67176102be2f4800f16da02bc0b783c301bb2e6406bcb4b017b3e8c5d840af87f607c422480bc8157004408d823d01b2035c08d801d00161ea406e843b016a081c12c952f00d602bc05580e981fa12d489b40dd8f461e5c06b80d902360074005861100da006c06389b9226e44fc89e842309d2136c8119133012a0efa06cc19d05f5035e00583a70f52002c1d380d701b20f9c00e80dd01d22d7408d8d190ada2852074c11b01d203bc07b8ef522625d6c1ea837f06ea0dec15a977281ef041c32a40ef8cf626e478a40e98cf6359c78a826b0b09037603483e71025036600583a707ce0bea06bc00b074e1e8c00583a70a1a1034238806d0c7a18ec1f389930a7e0becc9782bb055e03643fe83852a761df406b40d980da046c06c8007000a26e435e91392ee616e4c11824081b301b406bc0c717cd00ce019839e81a70f5417687fd0322034c04a81aa818f33446c88aa91acd02be6938ccf198e1e1cbb540ab969a2dac5b1836516d1028e05580a90061027e6d58dc5109a31f204ec67902e617e40a88659059e0f6403f99411012083a046d8991391022e136821880e7417c28e905480df2754046406387821f5201dc33d0779009e00e802725f2158c98340278146162c97e40238646474a004c09f00121c941068023007642c4257909f0e4a083430885cb219250549cf8026807712ec20b932d299e4da440296f126cd008e0048725041a027c000871d007612ec20b932d1fd24da401189a880771c94106871d000242c476990c9095e427c0118027900a431a011c6b10d7a5a243ed8611090a0a8c2aa8533296d00268e98009216242fc0118713007609141d540238012008c22a90b08047002485f809f004642c401383ab11d254ac140813e804f027c14780c68047002485f809f23a601a4147803b0046031c8544023801242fc8e9806900763b4c8588001091e014c1d58471042e1ba4a9580232a5e642c0bf802705ea41d480f82a127fe2fd45f787cf218d00ee85886bd0e2a1c3c3898711000a420c86290a909460d9c2ab85bb00e5002604f800123a6022c7f49363001223a48db89b107c204cc9a3803b26d2008c35e871501ba536497240238266014c23882170046179a01dc0011fd20f8409993470dd25724388805308e2085c2e185432a5e4d94013911305ea481c15093ff17ea2fbc3e793668013027c8e9932d01b200ec389801d29ea647ca67835125ca16c49b4917906ce02bc034809d00de018c46080fd0011027612380050d6a1cd2031c063013902be04f80d9299e4da4a7a92e5284e4cb401d91d30136067c4d8806f07ba215c45f92c7062650bc37192068117022c05780d681cb12d400e40d781b21c4c258801d06a245ac2ae8793267902be057801a818f11741c940c58aba0072057d1d3013e23a418a408b896212240458069112e15da045c4b10912027c8e986112002083400084710b9617042a1952f26f2150488c92cf29ea022c090409f801611b4057809f018a031c9b184ad217d031e21983e92161031623680af013e0a3485b409fb23e11c418b828f0489022e97686dd05420a5a03ac051322603b2024c075018d006600c8049076101fe1b585fa807b112401e887680a70044029878280e75474a82807280f3002c1c94065891e002c217878f003a12f422889c280a7084400e404582920a92019c24712760ddc04a868c8047642c210400580460014029800b07710016011805300f20014010c197076a08ca002c005076a008c185807e800b004403c8023000a24bc010800501ba0074072805300661e8c00d8045023626e489f841f1385011621d95630f0601e40118053048e0b6416892b5037208ec17683d50322034c03280d7035500ce010800500f20312010c00501ba120403c824700460a3c087873b03fe4f74010879705f6027c15d95590fb61064a64400581ca03742408247223e30643b784270ad60114b68800521fe07fa002c43b008a558c3b78005003a1e0c1238053051e43fc15682eb2f0e191c4dc80330c963f2489a4045800a008c03c8053135e10ec12380e901160ab402287230ffa52a4c2840e9848e1dbc147879721fe077a062c023048e1ebc06283d502ed039614783fb07260374240802300f2014c4d7843b048e1e5c3d182230ffa0f5407290690e46022a072c43f2cbe593c26640dd80f2008c0298258818b00443b783b701b90306129882708e6155c23790ba81770bb41ea81e281272e3407e827280f301e43088471001602ca03cc00b09e6024a022c023051e191cb7487491d6e153c15b8f3c80470a3c12380c5004602d41438045121600dc0d284cc8047091c01180b5008a0314029828f050e189c072801105f61dbc03c89010f2e00bc2b2839280f3091c0628045016a02ec485801105f61dbc00e805301d2030452080eb00f221d2074c247018a011405a80bb1216004417d876f003a014c02784f506be141cc9780ea81cb1e0cc91806c8177031405d80938e561cbc07440238046) (q (ReplayFast.packedGroup 6 0x523c02094f52b2e509ca6785cd0416071c06083d507bd010601c8009122a02d400581a8807300e402083d70852019c1758009058a63ea01cc04107aa0f5c182842900ce0bac01c8009001e0b141f194092816058c02f8836808300e400782c500820d5c03dc067088e55e403d84690442082c1e2407baaf2019c22382c7294a1c740fb404180720024034800f003a002c176807b013e10ecb7d80410f06034c0d589ef261647c42b6817480f700e4aa48099010e003c162806700163d2403d983d07e20b943cb83610359026601c83ed010e01ecc1e4087801201a400783e30131017ea5196c8807300e41f18009001e0b14033808700be047c9d182eb0a75021e0048067058a0a4c0dd801d00160f5c21482a502c2266c0ee82eb1eae3d6ca4c85591ded017e033805f088e002416282930376021c49d8429235a6114a7f88a8810f0024034800f00f31e0c8e1905302e62d7404a8cd080bf1e0c0048069001e0f541768191117a470a01cc00900ce0a1c1d882eb299900961e9834080430084063801d178e2f743f98bd680432c945a683c916c50026012800b074e008403c8087007211c4004806705d6003c3cb820b0176017c042819104da057422384c680bf017c060c0670736529417640bb80161e8c4c98493010e18e40ad892e80f300e4012802108e2019c175800b0c72056c00482c9001e007411a80b5050e189c3e6803106be0e9c3cb820b017603c201cc0250ae5009e2388611003a002c49784f5013e264c3c680ea804b008431c800b08e218443e6802508d6019c175815b0012003c01c802706be012602d8002804f003c004802108e211ac01c8639001618443e680250036019c175815b004e03ba01cc01d19a23afc5b6402780ce00e40bb823901950096005879f2a32264a010c0090376019c0058049018201e43d48797004a008404f8027087617342e585c10002071c2a183d505da0f7a013c0490042027c0078783003603640248021013e002403c879700ce009410587a9001e111c17283f103c2009c1e2838e804f0e6c1eb833b125e017a010c00900f21e5c033802504161ea402480c101ce003c00e800b004e111c17283f103c2038c30880212a8e07d4429963301760cec078c0eb00bd008602480790012030407380250f2e019c105802701c6111c17283f103c210143d482eb001e0b140dd801d0016008488f85350a8605a40a0965123060e6c02f882d104e156412940e380ce0b2421d84ed016a0224a5280cb82ba0f5a012c0790f520304073800b06be0094a7a8258804b01e43cb87a300ce0b4495a80c101ce0d7c3d480490012009416281bb001610ecabc83270a6a1204065802708ce08ec0dc8193061d009e00583d505da009a03cc2c500f1032e16281bb314e14d43dd40c58c22019c1ea83d709da07942ec40c180920024012800f058a537c06040ab801602ac2c488b7024e40ca060c00b07ae24ec06080cb05c503063ef800b036a2e343cb9319261203148b240bb80ce0e6cb1982ec80bf00745b68d6704d63342024c00b06a9002600782c500163d240048049074e1ea411a81530102523c2a7404980be019c16c800f2dbe0b1400580e3094e18440078f4928e261ec012806705d60b140dd801d00160d1400089a3291e0124040939f223e150c05d81570182170c2ec81ce81c717a402f806705b20b740078f4928e25b7cc3d802505d60b140dd800b087603d43c1846901ee065c88f84810036268c29a80f127fe1ff4b28864908020fd47b680e3294a078414c8cd1073605241c440f1803a002c23d839504f2068417680f10aae4c2a07bc00b058a129c02fc009001e5b7c00584711326017c23586c10c21017e0078009001658b4a4780811e920ee2004c06705b20b740078f492dbe61ec012800b0f461e7cb2a800908e2017c1b18235041255a202fc471001e51c4c3d82c5001618444d18545306900260078f490016135c02f843b068a002202fc4d700161d9c3ae800f1e9251c416281bb0c2211a407a81972e9a14cc02f800520d21af40c9847a80bf002c16281bb003a2db402f86492ca211ec1ca82ed30fd017e02f8fea81eb054c04084db291e152a077c78301b3034c3e340d185b2019a066c0c70f05032e09180b48157162486740a580d2002c5d383a51265027e27480b48133064409440678022019c04c806901560fec286406780ce027c6b3884f1b11027e1e180ef012a019c052884f2e4623cc47b889f2732231c04f80cb07965c149d3972527420334068814902961f14408825d04be07e4102831f116a1d7c11382251bb236544008dd08197029403380ab109e0fec005809900263a8204fc0a500ce02ac42783fb001602640098ea100ce03bc052972311ea09c4bf0814911e6227cbec93990156213c1e1800f037a002cb82972527425b3c06587c50e923a1c0028421013e04d421383092f1658341a780f707a9029603380ab01de003c73386010149019e03380ab001e328204cc0ab001e0264650809901ea35845ee963101b2359207ac01b013217a405580ef001e399c052c09507860544b188f9b2fc2102c20d8895113e072c737819d02da181204cc06701de02ac00d83c1109a362405280d9086e0262052c06700360f044268dfa813317a41e0845911ea09c4bf0814f082223cc44f9701109a) (ReplayFast.packedGroup 6 0xb54c6787ae8043005400580050a4e00843c14027802a002c0028527004624bc7a480488007003c1eb83d5060a019c22380050046002c31c863b0c7a0fec23893a9074e000c0ad8029006611c400e8067001600b4013403388e21e0c00783d700ce0f54223863d060a18ec9d483fb0043004c010402d85b6012a014c01b0026008c0338f49019a0b64497400387f6006c238800f07ae019c1ea84470c7a004c01180031e920b4c068804f0199000e03380150046001400783d5088e0f5c18280130c7a18ec9d4800907f6002c06d802901e60e9c00d84710f1a0b5416d8a13005a000c27a806100b605ea016c005004602ac2a9402988e2007400587af00ba163c1cc401380ce003c1ea83d7000a008c004801d00162094151819d02160d2401d842b0f0a08ec079843d13360b4c1d3805d013e24bc01c400f800a0054033800b001e06f41fd844b005200cc17683050082209415180b70026042c1a4842b0d7a00b4a3d803c808300cc03382eb00120104a28806317ae2f945dc8c7b17c1010601983c3003500ce002923a806300245928b631676213c5b44029800a27d400d400f800a006c4fa8009002a0014005801b0a4e003c08f944b06220a1c313400f800a002c1d380150a4e00740078f49013e00c4176922d24561564898400f801e0054002800b0036149c011806701de1544223807b235a3aac02a81970e3e547c040400f80120054002800b003613bc293802300ce60acaa380ef00f6065cb609481275651c403c807525320e92002c023002a00240058005001e00a421d830300360cfc0b589868053003c0028029081a008c033800b0f0600cc020807b032e006c0358239047601dc8d683db29fe4ffc04096c12756287c03740818286287c1a640778082019c03582390016003c0118029000a01ec0cb844700661e0c004840d023e512c0c780c3060e037c037d4c9004101ae0148005008200cc1828067088e103400494a50722047ca2583db27fe62c2020c00f005203bc2de4033801e0014004840d0066006a007c005005200740058f49001e010403d805f8f2e0172020c029050e003c3138783000a0bb43fe81b7238500c60338447235a3aacc2295630f7202b2007c287000a002401180150876006c16687e500ee022c020400580ce0bac00a80090052003c1818783081a008c00e806700160084002846b00621e8c3cb804b125e447c05c404b85b255e402e403180120054005836909ea0a12002c00f005200541818783081a008400286bd07ae0f541828067088e008c005851f0a1a5dec0ad8031073200bc87e8234806300540078303000a1af4011800b29ba5dec1ea801d06c60dfcbba9773125e15742ac84df0f2e495a007c00f00d20e6c0048029081a00c45d38b7908fe07342ad8103082900c6018806900ce0f5422383d70052008c035809500963d2475b82d305b2013e509892e8097002407980690052007400592990f461e5c14382cd00ba027c24980611b6e029c1fc403180d200541eb83d5060a019c22380090052008c00e800b06fa0e04003805f08760d5c0c1818b0a3e18cc31a93a901e6012c035809500de032494c80310f466174027977300c203f468c406f8052008c7a4905d1016416a025c01507ae019c1ea8447060a0024014805f06ae18d431993a90316060c21d806907361034011800b174e2ec423f804b1e9261ec116944b28662602025c0f30016147c064803100de012c20e406f881a002c037804f00c253dc265406f80d21e8c4c0405f801200a4034800b0f0611a4260811f21fa512c94c8ba716ba2d2c1808bb08053002403383fb12ee006c0b7806f074a00a41ea968d0f0617e406e402980be00242068067002a0fec037801b074a003c0798ba712ee002c34687a303aa1ec4014843b015d01be03382eb0036017c035806709f6141422581bd081a008c004801d00160b4c16c806f07ae284cbba856d048501be3be985d30a101ae00480f3003a002c15387d70ada438202fc7a3081a003c00a830307f614342f4806709f604444bb816f00361414225800905b201ac17f805f281209b435e800518e636a4037839b32823622037d18300dd01ae03384fb05b2003c00a830307f61434011800b050a447c24184f504460cca02fc023002a002400580ed06d226ba020c023002a002cac882348047005401184e70ae5008e00e800b00461e4c02e4023802a01042b994d30012006c21d987b28e211a40b287a9004501764e1842303ce44fa020c7a900160e9c020800b07f60e4c1478015003613cca698067089606f4397872b0552002417582d301e6017c05283d507ae160c509805d0649017e004801d001649ac2b681c50fad01561cd829f1275010627d8066802b005405a800b008208d411684b30a1a11c425040418ae6005605a800b0c2211c400a81a904b202cc12240158c2211c403385cd12ee003c05a800b002a5054a1386b1040e122c88f811700aa01ac01cd29916d9005600494f5001e02d4005801f002a63fc04080c52532116c5b6400f85d6019a006c00b04b20d040d4400980ce0024175800c801310a4218801d001200e423180b500d2002c1eb893b0fbe4224984809b039d003600482c531f600e405a80090016003c2599427023214bc006400f807202d4004800f00ce002c308891509a6))) (q (ReplayFast.packedGroup 6 0x3a8432f83cb144638b414d8dc4804b008400d83c103860054001802500da17e491783c702ce1f7c8cb927302a204d41614025800a1434010801b0782004c0e1968d004a180469384391d323a1a012c0050a1a002c00d80130006497c91783c702ce00748cb856d0695003600280210026070c0058025001a0db4286804d00d2059c06a919704ee497a006c021004a5a3400984110bd2009c03483c1012e3e6c693800d005201f4013800b004a00a40e180cf00260084b468069078210442f480971f36349c00685cd0b965444916918f07de1c2413b402980420094b46800b0822004c0138069078217a404b8f9b1a4e070c001905920a612dc1e3834b02890036009800b003a00340744027800a0084012968d00160a3c1c98001003a017c006c5b330f60032000c28f2d1a17042e585cd000a002c0008013002a000c00e94f5096a0e547ac83c70c921f7c0a99267012644da012c01500da124430880050016014c1b6850d24a2647c23c81d08043001c0108c950036001c00a8e492c62393a010c0071836001c00a8e4f000e0054010806d1c92282c08080451c150086002801300160b141b685e9000e10ec04b802109f200fcc8c402188260f0422793bb1136052415283d1043e381a009c0071726005400182f90026006c5cc8b5d078210e40104013804a0054b46806d0036009c2948013171d009e00280152d1a01b400d85f900060be45cc83c1089207c40b780d6804b00545db40078022001a011c259004a06a200fc097051612dc165923e800f0d4c00a8007016201b2003c01f0046072400382c506ae001404b800b058a0db42f483a9086a0d4c00a8027271e274cb7c889b11ea052413881e1054a023c02b83ed301e220a013c015097e002c25b835d20b1001e002801f00460ea421a8015000e14341218e9919720dbc6614007800e002c00f802303920ea400a80030876025c49a96f911ea09c402b8367004e4164916826f2435009e21d80e4800f002c00f802303920ea421a8353002a00a400385cb087617a44c28935004e1c944ec4029800a005428682431d3232e4af68cc2804f0964a33812c804700545db8bb10ac2007e5cc835305e6007c00583530c3200547378e670f9e008c04b8601075e218470a963119420a940a481b3112a24c49cc829d20fe0a2c6d5938f1cb5008e01b82c503465eec650401f9cce005473787cf0cae18041d78003045e007a010c38d176d0056002800b054610341c9400580220012009ca0b176100161fd8005001e046a002c4710f06006c00e8013173217e400a9149115e246401180fd001605cc0028021004e44a48af917104da0e5a013c46b2289008e3928009012e12d410880828043004c0078de3002a11c43c18b9900061de40fe801f85ea36aa009c003003600141e082ef0025005600283fb1a1e006c1e0800f00270fec08d89b9226100161fd80151a4e004c235800508e21e0c6328d0f0036145c2088cfd00fe1f143e783bd1a5d005600a83fb000a0e6c2388783003605cc00f8cb919420d0c29c883f115a324464a8271078e03ec639401f88e21e0c0b9866f013a15f47334015802617a4002839b08e21e0c5cc801500362d2c0b980bc802b0fec5ae4013802600841d3801f081a002400a871d01190056009800900420e9c206801f08e25374a048139010a005400d401f87f6001401083a700260e6c23887830cde000c00e840d003e00bc3fe83db27fe0f1c1f582730126244c109838a803f0e9c20680030e6611c41fd81910702007a010c013076a01a416b847130421e0a009c00b08e218441d3801302320804c8582450f36141a009c4710041001623880050c22002c0018013004312841d6401388e2184413f8035046a0f4cadd4005800a1e8c002801d0006002c1fd926b0f1a0bbc944811b01210016002801308e20fec08f819108d20e6c3c18003078e0bbc00d87df293e078420585871372450200fc3c70659004ec2588d0800b18e43168005076a15242a7848101c2004c235840d0036000c238878307f618b431b80150bca02a405181d307a21f7caa7814903620faa00ac00308e21e0c00a817302b100560d3960307f6349c2f891c724e622f41e38272802700141da862d0c72153c070854908e21e0c1fd83a72c8e136c27984f500060bbc3d7801b04d2046c6d38089314e074c8e9817304e64a32002c00b000600141e384710c5a0a0413482ef05ea004c23587af1b4e240412d81e903b5004e13f828108e20ff41c1823510ae016414a400587f618f431d862d07a20a94214832b02c2134c00281d3017e54fc177844c800b0fec00f982905ce1134002400f85de000a004c7330005001631e863b0239000e00880050016000c09d80670046001400783d707aa111c0018015037a0bac00983050012007400580f30042009c0148031030e446c88c91132202157412690cf05b24412014c0050046002c01387af0e92019c00782eb00260e6c004802901421024038886e8053002c0028023004e019c00783d707aa111c1828013000600540de82eb004200240798069003a446c88c9113220215742b690cf0fae0b641269104804f019c0018155002900860058028802b004c00a800f07ae0f541828067088e0014011801d0016149c1c98635051e0bac0168021004e00a619a8a131d06) (q (ReplayFast.packedGroup 4 0x418c82c80010f9e1f4425b8e1c801b004c00780170042000c00a80090fbe5a340068917004e110c0128272804f002c01b802700250036005800f002e00dc00a80090fbe0034009838b004f039493340178016003400a80090fbe113c00982c5051e0e2c13192670ada0072001c01500121f7c0068003058a0e2c0b38291233d000e002800b002a004c00480270fbe0084007968d001a0e4c1b68037012e005c6618029081610b4015802d004641640018001096e387a016c00500160e4c004958c8007000c00594c5295e09ec103402b8bd21f7c0a48495028a09cc8314029802a002c0f084d3092a0144011905900021e8c19b8073008e387a00bc00f002a002400b8027889e0ecc0214017801600dc00980e5245900260018021078e003c00583c12476009c14782fd009a48bc004823f002e261c2ed8974804f002c0108003078e0f04916800f002600dc07240258fe60072007c01500da003401080130016009c0148d270892133c65c8025066214dc6e297311d0e1e8c0078cbb044500a65548ea0804f005403680252e0e5cac4d040258782003400a8cc3004a34bc7d288b3081611d2012c0150042003466180130a6e14a4015400d800a0084009801500061044006801b004a10ec036802700fe1d942d287cf02de3ebc69740278782) (ReplayFast.packedGroup 3 0x600440038e3b0006004400a8e6f003600240018011002a000403680051cce343c50585291c29001673386570f9e282c70a82a5029204241ec8a6280030034002800b00120b1401b968d00360db41c980110006004c69387cf001e000400e8023096a0064927926729da16cc032400f800a349c16283930f46146c6828319003d00360058009058a00dcb4680130036025c005801d01fa12d482c85b3226d00260018011184a000c0088ca1002200540018e6f000600440d193a7114e268400180112bee399a001c01b000a008400980150016003c00487df0006005c1b68037012e00340b384950046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37094 : (runProg 6 (evenMask 217) (s37094,get4 s37094 0) p37094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h63 h64 h72 h76 h80 h88 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s37094 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3050 u124 124) u127 127),(R Z6670 u64 64),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4130,(R (R Z7400 u16 16) u80 80),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1495 93),(R Z4973 u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 Z2258 60),(R (R Z5580 u63 63) u127 127),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R u65 Z127 65),Z3397,Z6813,(R u65 Z127 65)⟩,⟨(R u88 Z1033 88),Z4386,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u88 Z1033 88)⟩,⟨Z1750,Z5110,Z1750,Z1750⟩,⟨(R u109 Z2421 109),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z314,Z3633,(R Z6958 u64 64),Z314⟩,⟨(R u29 Z1261 29),(R Z4666 u106 106),(R Z7704 u64 64),(R u29 Z1261 29)⟩,⟨Z1865,Z5253,Z1865,Z1865⟩,⟨(R u49 Z2579 49),Z6136,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z551,Z3837,Z7156,Z551⟩,⟨Z1396,(R Z4821 u72 72),Z1396,Z1396⟩,⟨Z2067,(R Z5392 u103 103),Z2067,Z2067⟩,⟨(R Z2810 u56 56),Z6360,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u45 (R u29 Z3115 29) 45),Z6732,(R u65 Z25 65)⟩,⟨Z936,Z4183,(R (R Z7419 u16 16) u80 80),Z936⟩,⟨(R u93 Z1527 93),(R Z5007 u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2302 45),(R (R Z5624 u63 63) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z164,Z3454,Z6848,Z164⟩,⟨Z1114,(R Z4482 u103 103),Z7512,Z1114⟩,⟨(R Z1812 u103 103),(R (R Z5147 u63 63) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2483 u80 80),(R (R (R Z5852 u63 63) u106 106) u127 127),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z354,Z3677,(R (R Z7053 u16 16) u80 80),Z354⟩,⟨Z1328,(R (R Z4733 u72 72) u76 76),Z7734,Z1328⟩,⟨Z1940,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1940,Z1940⟩,⟨(R u113 Z2617 113),Z6212,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z574,Z3879,(R (R Z7200 u16 16) u80 80),Z574⟩,⟨Z1416,(R (R Z4869 u72 72) u106 106),Z1416,Z1416⟩,⟨Z2154,Z5449,Z2154,Z2154⟩,⟨(R u120 Z2880 120),Z6436,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3209,(R (R Z6764 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z985,Z4234,(R (R Z7446 u16 16) u80 80),Z985⟩,⟨(R u93 Z1580 93),(R (R Z5037 u76 76) u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2323 109),Z5675,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3503,Z6875,(R u65 Z227 65)⟩,⟨Z1140,(R Z4560 u103 103),Z7537,Z1140⟩,⟨Z1829,(R (R Z5186 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u113 Z2514 113),Z5992,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3724,(R (R Z7079 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1350,(R Z4757 u72 72),Z7769,Z1350⟩,⟨Z1967,Z5335,Z1967,Z1967⟩,⟨(R u113 Z2719 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4032 u72 72),(R (R Z7294 u16 16) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1432 60),(R Z4916 u76 76),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2217,(R Z5489 u106 106),Z2217,Z2217⟩,⟨(R u113 Z2934 113),Z6544,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3335,(R (R Z6789 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u88 Z1016 88),(R (R Z4310 u63 63) u127 127),(R (R Z7462 u16 16) u80 80),(R u88 Z1016 88)⟩,⟨(R u88 Z1650 88),Z5068,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u109 Z2357 109),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z282,Z3570,(R (R Z6938 u16 16) u80 80),Z282⟩,⟨(R u88 Z1184 88),Z4616,Z7606,(R u88 Z1184 88)⟩,⟨Z1849,Z5223,Z1849,Z1849⟩,⟨(R u49 Z2531 49),Z6064,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z502,Z3767,Z7122,Z502⟩,⟨Z1375,(R Z4785 u72 72),Z7805,Z1375⟩,⟨Z1993,(R Z5366 u106 106),Z1993,Z1993⟩,⟨Z2768,(R (R Z6324 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z724,(R Z4087 u76 76),Z7318,Z724⟩,⟨(R u29 Z1473 29),(R (R Z4945 u76 76) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2238,Z5537,Z2238,Z2238⟩,⟨(R (R Z2996 u106 106) u124 124),Z6608,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u60 Z3056 60),(R Z6688 u64 64),(R u1 Z9 1)⟩,⟨Z901,Z4142,(R (R Z7404 u16 16) u80 80),Z901⟩,⟨(R u93 Z1499 93),(R Z4979 u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u60 Z2262 60),Z5593,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z139,Z3413,Z6831,Z139⟩,⟨(R u29 Z1044 29),(R (R Z4418 u63 63) u127 127),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u29 Z1044 29)⟩,⟨Z1761,(R Z5120 u106 106),Z1761,Z1761⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5806 u63 63) u127 127),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z321,Z3641,Z6984,Z321⟩,⟨(R u93 Z1287 93),(R (R (R Z4671 u63 63) u106 106) u127 127),Z7709,(R u93 Z1287 93)⟩,⟨Z1869,(R Z5261 u106 106),Z1869,Z1869⟩,⟨(R u49 Z2589 49),Z6156,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z557,Z3856,Z7181,Z557⟩,⟨Z1404,(R (R Z4830 u72 72) u103 103),Z1404,Z1404⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R (R Z5402 u63 63) u106 106) u127 127),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 Z2867 120),Z6368,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u109 (R u93 Z3151 93) 109),Z6737,(R u65 Z29 65)⟩,⟨Z953,(R (R Z4188 u63 63) u127 127),(R (R Z7434 u16 16) u80 80),Z953⟩,⟨(R u93 Z1532 93),(R Z5016 u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2306 45),(R Z5633 u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z177,Z3460,(R Z6855 u64 64),Z177⟩,⟨(R Z1119 u24 24),(R (R Z4512 u63 63) u127 127),Z7517,(R Z1119 u24 24)⟩,⟨(R Z1817 u103 103),Z5160,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2487 u80 80),(R (R Z5868 u63 63) u127 127),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3689,Z7061,(R (R Z374 u16 16) u24 24)⟩,⟨Z1335,(R (R Z4737 u72 72) u76 76),Z7742,Z1335⟩,⟨Z1947,(R (R Z5302 u63 63) u127 127),Z1947,Z1947⟩,⟨(R Z2651 u56 56),(R Z6232 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z581,(R (R Z3975 u72 72) u76 76),Z7206,Z581⟩,⟨(R u60 Z1420 60),(R (R (R Z4876 u72 72) u103 103) u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2159,Z5462,Z2159,Z2159⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6496,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z3310 120),Z6772,(R u65 Z62 65)⟩,⟨Z991,(R (R Z4252 u63 63) u127 127),(R (R Z7450 u16 16) u80 80),Z991⟩,⟨(R u93 Z1591 93),(R Z5049 u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z5692 u63 63) u106 106) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z244,Z3527,(R Z6883 u64 64),Z244⟩,⟨Z1165,Z4582,Z7550,Z1165⟩,⟨Z1833,Z5199,Z1833,Z1833⟩,⟨(R u113 Z2518 113),Z6008,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z459,Z3738,Z7084,Z459⟩,⟨Z1355,(R Z4766 u72 72),Z7776,Z1355⟩,⟨Z1971,Z5342,Z1971,Z1971⟩,⟨Z2734,(R (R Z6307 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4048 u63 63) u72 72) u127 127),(R (R Z7301 u16 16) u80 80),(R Z692 u16 16)⟩,⟨Z1444,(R Z4922 u76 76),Z1444,Z1444⟩,⟨Z2222,(R (R Z5498 u63 63) u127 127),Z2222,Z2222⟩,⟨(R u60 Z2949 60),Z6560,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3352,Z6793,(R u1 Z99 1)⟩,⟨(R u88 Z1020 88),Z4322,(R (R Z7466 u16 16) u80 80),(R u88 Z1020 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5075,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2364 109),(R (R Z5742 u63 63) u127 127),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z292,Z3589,(R (R Z6942 u16 16) u80 80),Z292⟩,⟨(R u88 Z1229 88),(R (R Z4624 u103 103) u106 106),Z7613,(R u88 Z1229 88)⟩,⟨Z1853,(R Z5227 u103 103),Z1853,Z1853⟩,⟨(R u113 Z2551 113),Z6080,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3794,Z7130,(R (R Z509 u76 76) u106 106)⟩,⟨Z1381,(R (R Z4792 u72 72) u106 106),(R Z7817 u64 64),Z1381⟩,⟨Z2031,Z5373,Z2031,Z2031⟩,⟨(R u120 Z2773 120),(R (R Z6336 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4094 u76 76) u106 106),Z7344,(R Z748 u16 16)⟩,⟨(R u29 Z1477 29),(R Z4952 u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2242,(R Z5551 u103 103),Z2242,Z2242⟩,⟨(R u60 Z3002 60),(R Z6626 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u60 Z3066 60),Z6704,(R u1 Z15 1)⟩,⟨Z920,Z4155,(R (R Z7409 u16 16) u80 80),Z920⟩,⟨(R u29 Z1503 29),(R Z4989 u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5603,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩⟩,⟨⟨Z148,Z3427,Z6837,Z148⟩,⟨(R u93 Z1077 93),(R Z4438 u103 103),Z7490,(R u93 Z1077 93)⟩,⟨Z1770,(R (R Z5126 u63 63) u127 127),Z1770,Z1770⟩,⟨Z2466,(R (R (R (R Z5822 u63 63) u103 103) u106 106) u127 127),Z2466,Z2466⟩⟩,⟨⟨Z340,Z3647,Z7011,Z340⟩,⟨Z1304,(R (R Z4691 u63 63) u127 127),Z7716,Z1304⟩,⟨(R u109 Z1906 109),(R (R Z5276 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2603 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z561 u76 76),Z3866,(R (R Z7192 u16 16) u80 80),(R Z561 u76 76)⟩,⟨Z1408,(R Z4844 u72 72),Z1408,Z1408⟩,⟨(R u109 Z2121 109),(R (R Z5417 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2872 120),Z6392,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3182 u64 64),Z6742,(R u65 Z34 65)⟩,⟨Z962,Z4202,(R (R Z7438 u16 16) u80 80),Z962⟩,⟨(R u93 Z1536 93),(R Z5023 u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2315 109),Z5645,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3465,(R Z6862 u64 64),(R Z190 u72 72)⟩,⟨(R u88 Z1125 88),Z4534,(R Z7521 u64 64),(R u88 Z1125 88)⟩,⟨Z1821,(R Z5166 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2506 113),Z5960,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3708,(R (R Z7071 u16 16) u80 80),(R (R Z379 u16 16) u24 24)⟩,⟨Z1342,(R (R (R Z4743 u72 72) u76 76) u103 103),Z7749,Z1342⟩,⟨Z1954,Z5317,Z1954,Z1954⟩,⟨(R u120 Z2667 120),Z6252,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z590 u16 16),(R Z3992 u72 72),Z7245,(R Z590 u16 16)⟩,⟨Z1424,(R (R (R (R Z4888 u63 63) u72 72) u106 106) u127 127),Z1424,Z1424⟩,⟨Z2189,(R Z5474 u106 106),Z2189,Z2189⟩,⟨Z2893,Z6512,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3319,(R (R Z6780 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z998,Z4266,(R (R Z7454 u16 16) u80 80),Z998⟩,⟨(R (R Z1627 u16 16) u24 24),Z5058,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2332 45),(R (R Z5716 u63 63) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z258,Z3533,(R (R Z6902 u16 16) u80 80),Z258⟩,⟨(R u88 Z1175 88),(R (R Z4588 u63 63) u127 127),Z7579,(R u88 Z1175 88)⟩,⟨Z1837,(R (R Z5207 u63 63) u127 127),Z1837,Z1837⟩,⟨(R u49 Z2523 49),Z6024,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z472,Z3758,Z7089,Z472⟩,⟨Z1359,(R Z4770 u72 72),Z7784,Z1359⟩,⟨Z1975,Z5350,Z1975,Z1975⟩,⟨Z2754,(R (R Z6312 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z696,(R Z4054 u76 76),(R (R Z7305 u16 16) u80 80),Z696⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z4930 u76 76) u106 106),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2229,(R Z5514 u106 106),Z2229,Z2229⟩,⟨(R u60 Z2959 60),Z6576,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3373,Z6800,(R u1 Z103 1)⟩,⟨Z1024,(R Z4342 u106 106),(R (R Z7470 u16 16) u80 80),Z1024⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5083,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2383 45),(R (R Z5760 u63 63) u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3614,Z6946,(R Z296 u72 72)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R Z4642 u103 103),Z7691,(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1857,(R (R Z5234 u63 63) u127 127),Z1857,Z1857⟩,⟨(R u113 Z2555 113),Z6096,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z518,Z3810,Z7145,Z518⟩,⟨Z1388,(R Z4800 u72 72),(R Z7832 u64 64),Z1388⟩,⟨Z2037,Z5380,Z2037,Z2037⟩,⟨Z2777,(R (R Z6342 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨(R Z773 u80 80),(R Z4114 u76 76),Z7351,(R Z773 u80 80)⟩,⟨(R u93 Z1486 93),(R Z4960 u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2246,(R Z5560 u103 103),Z2246,Z2246⟩,⟨(R u60 Z3009 60),Z6640,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u60 Z3075 60) u64 64),Z6720,(R u65 Z21 65)⟩,⟨Z931,(R Z4162 u106 106),(R (R Z7414 u16 16) u80 80),Z931⟩,⟨(R u29 Z1507 29),(R Z4997 u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2298 45),(R Z5610 u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z160,Z3436,Z6841,Z160⟩,⟨Z1095,Z4462,Z7495,Z1095⟩,⟨Z1791,(R Z5140 u103 103),Z1791,Z1791⟩,⟨Z2473,(R Z5841 u106 106),Z2473,Z2473⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3656,(R Z7026 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨Z1321,(R (R Z4708 u63 63) u127 127),Z7727,Z1321⟩,⟨Z1928,(R (R Z5284 u63 63) u127 127),Z1928,Z1928⟩,⟨(R u113 Z2613 113),Z6184,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z567,Z3875,(R (R Z7196 u16 16) u80 80),Z567⟩,⟨Z1412,(R (R (R Z4858 u63 63) u72 72) u127 127),Z1412,Z1412⟩,⟨Z2145,(R (R Z5430 u63 63) u127 127),Z2145,Z2145⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6416,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3205,Z6753,(R u1 Z38 1)⟩,⟨Z979,Z4218,(R (R Z7442 u16 16) u80 80),Z979⟩,⟨(R u29 Z1556 29),(R (R Z5030 u76 76) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2319 109),Z5658,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z194,Z3491,Z6869,Z194⟩,⟨(R u88 Z1134 88),(R (R Z4552 u63 63) u127 127),Z7529,(R u88 Z1134 88)⟩,⟨Z1825,(R (R (R Z5177 u63 63) u106 106) u127 127),Z1825,Z1825⟩,⟨(R u113 Z2510 113),(R (R Z5972 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3716,(R (R Z7075 u16 16) u80 80),(R u1 Z415 1)⟩,⟨Z1346,(R Z4751 u72 72),(R Z7758 u64 64),Z1346⟩,⟨Z1961,Z5328,Z1961,Z1961⟩,⟨(R u49 Z2694 49),Z6284,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4016 u72 72),Z7273,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u60 Z1428 60),(R Z4905 u76 76),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2199,(R (R Z5481 u103 103) u106 106),Z2199,Z2199⟩,⟨(R u113 Z2921 113),Z6528,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3325,(R (R Z6785 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1005,(R Z4282 u103 103),(R (R Z7458 u16 16) u80 80),Z1005⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5064,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2336 45),Z5723,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z267,Z3542,(R (R Z6933 u16 16) u80 80),Z267⟩,⟨(R u88 Z1180 88),(R Z4593 u106 106),Z7583,(R u88 Z1180 88)⟩,⟨Z1845,(R Z5214 u103 103),Z1845,Z1845⟩,⟨(R u49 Z2527 49),(R (R Z6042 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z478,Z3762,Z7101,Z478⟩,⟨Z1368,(R (R Z4777 u72 72) u106 106),Z7797,Z1368⟩,⟨Z1984,Z5358,Z1984,Z1984⟩,⟨(R Z2760 u56 56),(R (R Z6318 u16 16) u80 80),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4074 u76 76),Z7310,(R Z719 u80 80)⟩,⟨(R u29 Z1468 29),(R Z4939 u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2234,(R Z5525 u106 106),Z2234,Z2234⟩,⟨Z2990,Z6592,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3392,Z6809,(R u65 Z117 65)⟩,⟨Z1029,(R (R Z4368 u63 63) u127 127),(R (R Z7474 u16 16) u80 80),Z1029⟩,⟨Z1733,Z5096,Z1733,Z1733⟩,⟨(R u45 Z2395 45),(R (R Z5778 u63 63) u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z303,Z3618,Z6952,Z303⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (R (R Z4648 u63 63) u103 103) u127 127),Z7697,(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1861,Z5242,Z1861,Z1861⟩,⟨Z2575,Z6113,Z2575,Z2575⟩⟩,⟨⟨Z535,Z3818,(R Z7151 u64 64),Z535⟩,⟨Z1392,(R (R (R Z4812 u63 63) u72 72) u127 127),(R Z7842 u64 64),Z1392⟩,⟨Z2045,Z5384,Z2045,Z2045⟩,⟨Z2787,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4119 u63 63) u76 76) u127 127),Z7378,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1490 93),(R Z4968 u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2252 60),(R Z5567 u106 106),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6656,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3051 u127 127),(R Z6672 u64 64),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4132,(R (R Z7401 u16 16) u80 80),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1496 93),(R Z4974 u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2259 60),(R (R Z5586 u63 63) u127 127),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R u65 Z128 65),Z3399,(R Z6817 u64 64),(R u65 Z128 65)⟩,⟨(R u88 Z1034 88),(R Z4390 u103 103),(R (R Z7481 u16 16) u80 80),(R u88 Z1034 88)⟩,⟨Z1751,(R (R Z5114 u63 63) u127 127),Z1751,Z1751⟩,⟨Z2435,(R Z5797 u106 106),Z2435,Z2435⟩⟩,⟨⟨Z315,Z3635,Z6963,Z315⟩,⟨Z1278,(R Z4667 u106 106),Z7706,Z1278⟩,⟨Z1866,(R (R Z5257 u63 63) u127 127),Z1866,Z1866⟩,⟨(R u49 Z2586 49),Z6140,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z554,Z3841,Z7161,Z554⟩,⟨Z1400,(R Z4824 u72 72),Z1400,Z1400⟩,⟨(R u120 Z2068 120),(R (R (R Z5396 u63 63) u103 103) u127 127),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2817 120),Z6365,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u45 (R u29 Z3124 29) 45),(R (R Z6733 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z941,Z4184,(R (R Z7420 u16 16) u80 80),Z941⟩,⟨(R u93 Z1529 93),(R Z5010 u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2303 45),(R Z5626 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z165,Z3455,Z6849,Z165⟩,⟨(R Z1116 u24 24),Z4494,Z7513,(R Z1116 u24 24)⟩,⟨(R Z1813 u103 103),(R (R Z5156 u63 63) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2484 u80 80),Z5855,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z357,Z3680,Z7054,Z357⟩,⟨Z1329,(R (R Z4734 u72 72) u76 76),Z7735,Z1329⟩,⟨Z1943,(R Z5292 u106 106),Z1943,Z1943⟩,⟨Z2626,Z6216,Z2626,Z2626⟩⟩,⟨⟨Z575,Z3881,(R (R (R Z7201 u16 16) u64 64) u80 80),Z575⟩,⟨(R u60 Z1417 60),(R Z4871 u72 72),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2156,(R (R Z5453 u63 63) u127 127),Z2156,Z2156⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6440,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z3304 120),Z6766,(R u1 Z43 1)⟩,⟨Z986,(R (R Z4249 u63 63) u127 127),(R (R Z7447 u16 16) u80 80),Z986⟩,⟨(R u93 Z1581 93),(R (R Z5040 u76 76) u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2324 109),(R (R Z5679 u63 63) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3505,(R Z6877 u64 64),(R u65 Z232 65)⟩,⟨Z1146,(R Z4562 u106 106),Z7546,Z1146⟩,⟨Z1830,(R (R Z5192 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u113 Z2515 113),Z5996,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3733,(R (R Z7080 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1351,(R (R Z4760 u72 72) u103 103),Z7770,Z1351⟩,⟨Z1968,(R (R Z5339 u63 63) u127 127),Z1968,Z1968⟩,⟨(R u113 Z2720 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z671,(R Z4044 u72 72),(R (R Z7296 u16 16) u80 80),Z671⟩,⟨(R u60 Z1433 60),(R Z4919 u76 76),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2218,(R Z5492 u106 106),Z2218,Z2218⟩,⟨Z2942,Z6548,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3337,(R (R Z6790 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1017,(R (R Z4312 u63 63) u127 127),(R (R Z7463 u16 16) u80 80),Z1017⟩,⟨(R Z1655 u80 80),Z5071,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2358 109),(R Z5733 u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z283,Z3572,(R (R Z6939 u16 16) u80 80),Z283⟩,⟨Z1186,(R (R Z4618 u63 63) u127 127),Z7607,Z1186⟩,⟨Z1850,Z5224,Z1850,Z1850⟩,⟨(R u49 Z2532 49),Z6068,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3773,Z7124,(R Z506 u76 76)⟩,⟨Z1376,(R Z4788 u72 72),(R Z7807 u64 64),Z1376⟩,⟨Z1996,Z5368,Z1996,Z1996⟩,⟨Z2770,(R (R Z6328 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R Z745 u16 16),(R Z4088 u76 76),Z7321,(R Z745 u16 16)⟩,⟨(R u29 Z1474 29),(R Z4947 u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2239,(R (R Z5541 u63 63) u127 127),Z2239,Z2239⟩,⟨(R Z2997 u106 106),Z6616,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u60 Z3060 60),Z6692,(R u1 Z10 1)⟩,⟨Z906,Z4151,(R (R Z7405 u16 16) u80 80),Z906⟩,⟨Z1500,(R Z4980 u76 76),Z1500,Z1500⟩,⟨Z2273,(R (R Z5597 u63 63) u127 127),Z2273,Z2273⟩⟩,⟨⟨Z141,Z3417,Z6832,Z141⟩,⟨(R u29 Z1051 29),Z4422,(R (R Z7486 u16 16) u80 80),(R u29 Z1051 29)⟩,⟨(R Z1762 u106 106),Z5121,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5810 u63 63) u127 127),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z322,Z3642,Z6987,Z322⟩,⟨(R u93 Z1292 93),(R (R (R Z4672 u63 63) u106 106) u127 127),Z7710,(R u93 Z1292 93)⟩,⟨Z1870,Z5263,Z1870,Z1870⟩,⟨(R u49 Z2590 49),Z6160,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z558,Z3860,(R Z7187 u64 64),Z558⟩,⟨Z1405,(R (R Z4831 u72 72) u106 106),Z1405,Z1405⟩,⟨(R u45 Z2084 45),(R (R Z5407 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2868 120),Z6380,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3158,Z6738,(R u65 Z30 65)⟩,⟨Z958,Z4190,(R (R Z7435 u16 16) u80 80),Z958⟩,⟨(R u93 Z1533 93),(R (R (R Z5020 u63 63) u76 76) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2312 45),(R Z5636 u106 106),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z183,Z3462,Z6856,Z183⟩,⟨(R Z1121 u24 24),(R Z4522 u103 103),Z7518,(R Z1121 u24 24)⟩,⟨Z1818,Z5163,Z1818,Z1818⟩,⟨(R u49 Z2490 49),Z5874,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3690,Z7062,(R Z375 u16 16)⟩,⟨Z1336,(R (R Z4738 u72 72) u76 76),Z7743,Z1336⟩,⟨Z1948,Z5305,Z1948,Z1948⟩,⟨(R u120 Z2660 120),(R (R Z6234 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z585,(R (R Z3976 u72 72) u76 76),Z7208,Z585⟩,⟨Z1421,(R (R Z4881 u72 72) u103 103),Z1421,Z1421⟩,⟨Z2160,(R (R Z5463 u63 63) u127 127),Z2160,Z2160⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6500,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3313 u124 124) u127 127),Z6774,(R u65 Z63 65)⟩,⟨Z992,Z4254,(R (R Z7451 u16 16) u80 80),Z992⟩,⟨(R u93 Z1593 93),(R (R (R Z5050 u63 63) u76 76) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2329,Z5700,Z2329,Z2329⟩⟩,⟨⟨Z247,Z3528,(R (R Z6886 u16 16) u80 80),Z247⟩,⟨Z1167,Z4583,Z7552,Z1167⟩,⟨Z1834,(R Z5200 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2519 113),Z6012,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z460,Z3739,Z7085,Z460⟩,⟨Z1356,(R (R (R Z4767 u63 63) u72 72) u127 127),Z7778,Z1356⟩,⟨Z1972,Z5343,Z1972,Z1972⟩,⟨Z2743,(R (R Z6308 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨(R Z693 u16 16),(R Z4050 u76 76),(R (R Z7302 u16 16) u80 80),(R Z693 u16 16)⟩,⟨Z1450,(R Z4923 u76 76),Z1450,Z1450⟩,⟨Z2223,Z5501,Z2223,Z2223⟩,⟨Z2952,Z6564,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3355,Z6795,(R u1 Z100 1)⟩,⟨(R u88 Z1021 88),Z4332,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u88 Z1021 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5077,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2365 109),Z5745,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z293,Z3591,(R (R Z6943 u16 16) u80 80),Z293⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z4627 u103 103),Z7618,(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1854,(R Z5228 u106 106),Z1854,Z1854⟩,⟨(R u113 Z2552 113),Z6084,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z510 u106 106),Z3795,(R Z7136 u64 64),(R Z510 u106 106)⟩,⟨Z1383,(R Z4797 u72 72),Z7818,Z1383⟩,⟨Z2032,(R Z5374 u103 103),Z2032,Z2032⟩,⟨(R u120 Z2774 120),(R (R Z6338 u16 16) u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z750,(R (R Z4095 u76 76) u106 106),Z7345,Z750⟩,⟨(R u29 Z1483 29),(R Z4956 u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2243,Z5554,Z2243,Z2243⟩,⟨(R u60 Z3003 60),(R Z6628 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u60 Z3067 60),(R Z6708 u64 64),(R u1 Z18 1)⟩,⟨Z921,Z4156,(R (R (R Z7410 u16 16) u64 64) u80 80),Z921⟩,⟨(R u29 Z1504 29),(R (R (R Z4990 u63 63) u76 76) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5606,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩⟩,⟨⟨Z152,Z3432,(R Z6838 u64 64),Z152⟩,⟨(R u93 Z1082 93),(R Z4442 u106 106),Z7491,(R u93 Z1082 93)⟩,⟨Z1787,Z5133,Z1787,Z1787⟩,⟨Z2467,(R (R (R Z5827 u63 63) u103 103) u127 127),Z2467,Z2467⟩⟩,⟨⟨Z343,Z3649,(R Z7015 u64 64),Z343⟩,⟨Z1307,(R (R Z4692 u63 63) u127 127),(R Z7717 u64 64),Z1307⟩,⟨(R Z1920 u103 103),(R Z5277 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z6175 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3868,(R (R Z7193 u16 16) u80 80),(R Z562 u76 76)⟩,⟨Z1409,(R (R (R Z4848 u63 63) u72 72) u127 127),Z1409,Z1409⟩,⟨(R u109 Z2122 109),Z5422,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6396,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩⟩,⟨⟨⟨Z35,Z3183,(R Z6747 u64 64),Z35⟩,⟨Z967,Z4206,(R (R Z7439 u16 16) u80 80),Z967⟩,⟨Z1553,(R Z5024 u76 76),Z1553,Z1553⟩,⟨(R u109 Z2316 109),(R (R Z5646 u63 63) u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z191 u76 76),Z3467,Z6863,(R Z191 u76 76)⟩,⟨Z1127,(R (R Z4549 u63 63) u127 127),Z7522,Z1127⟩,⟨Z1822,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1822,Z1822⟩,⟨(R u113 Z2507 113),Z5964,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z406,Z3710,(R (R Z7072 u16 16) u80 80),Z406⟩,⟨Z1343,(R (R (R Z4744 u72 72) u76 76) u106 106),Z7750,Z1343⟩,⟨Z1956,Z5318,Z1956,Z1956⟩,⟨(R u120 Z2673 120),Z6260,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4008 u72 72),(R Z7247 u64 64),(R Z591 u16 16)⟩,⟨Z1425,(R (R (R Z4893 u63 63) u72 72) u127 127),Z1425,Z1425⟩,⟨Z2191,Z5476,Z2191,Z2191⟩,⟨(R u49 Z2895 49),Z6516,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3320,(R (R Z6782 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z999,Z4270,(R (R Z7455 u16 16) u80 80),Z999⟩,⟨(R (R Z1628 u24 24) u64 64),Z5060,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2333 45),(R Z5717 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z261,Z3536,Z6903,Z261⟩,⟨(R u88 Z1177 88),(R Z4589 u103 103),Z7580,(R u88 Z1177 88)⟩,⟨Z1838,Z5208,Z1838,Z1838⟩,⟨(R u49 Z2524 49),(R Z6026 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z474,Z3759,Z7091,Z474⟩,⟨Z1360,(R Z4772 u72 72),(R Z7786 u64 64),Z1360⟩,⟨Z1976,Z5352,Z1976,Z1976⟩,⟨(R Z2755 u56 56),(R (R Z6314 u16 16) u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z714,(R Z4062 u76 76),(R (R (R Z7306 u16 16) u64 64) u80 80),Z714⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z4931 u76 76),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2230,Z5516,Z2230,Z2230⟩,⟨(R u60 Z2962 60),Z6580,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3375,Z6801,(R u1 Z104 1)⟩,⟨(R u88 Z1026 88),Z4350,(R (R Z7471 u16 16) u80 80),(R u88 Z1026 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5087 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2384 45),(R (R (R Z5767 u63 63) u103 103) u127 127),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3615,Z6948,(R Z297 u72 72)⟩,⟨(R u88 Z1238 88),(R Z4644 u103 103),Z7692,(R u88 Z1238 88)⟩,⟨Z1858,(R Z5239 u103 103),Z1858,Z1858⟩,⟨(R u113 Z2556 113),(R Z6100 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z519,Z3811,Z7146,Z519⟩,⟨Z1389,(R (R Z4805 u72 72) u103 103),Z7834,Z1389⟩,⟨Z2039,(R (R Z5381 u63 63) u127 127),Z2039,Z2039⟩,⟨Z2779,(R (R Z6343 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R Z774 u80 80),(R Z4115 u76 76),(R Z7352 u64 64),(R Z774 u80 80)⟩,⟨(R u93 Z1487 93),(R Z4961 u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2248 60),(R Z5561 u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3025 u63 63),Z6644,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u60 Z3077 60) u64 64),Z6723,(R u65 Z22 65)⟩,⟨Z932,(R Z4163 u106 106),(R (R Z7415 u16 16) u80 80),Z932⟩,⟨(R u29 Z1508 29),(R (R (R Z5001 u63 63) u76 76) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2299 45),(R (R Z5616 u63 63) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z161,Z3437,Z6842,Z161⟩,⟨Z1101,(R (R Z4466 u63 63) u127 127),Z7496,Z1101⟩,⟨Z1799,(R Z5141 u106 106),Z1799,Z1799⟩,⟨Z2475,(R (R (R Z5842 u63 63) u106 106) u127 127),Z2475,Z2475⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3672,(R Z7033 u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨Z1322,(R (R Z4730 u63 63) u127 127),(R Z7731 u64 64),Z1322⟩,⟨Z1930,(R (R Z5285 u103 103) u106 106),Z1930,Z1930⟩,⟨(R u113 Z2614 113),Z6192,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z568,Z3876,(R (R Z7197 u16 16) u80 80),Z568⟩,⟨Z1413,(R (R Z4860 u72 72) u103 103),Z1413,Z1413⟩,⟨Z2150,(R Z5436 u106 106),Z2150,Z2150⟩,⟨(R u120 Z2877 120),Z6424,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3206,Z6757,(R u1 Z39 1)⟩,⟨Z980,(R Z4222 u103 103),(R (R (R Z7443 u16 16) u64 64) u80 80),Z980⟩,⟨(R u29 Z1564 29),(R (R Z5034 u76 76) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2320 109),(R (R Z5662 u63 63) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3495,Z6870,(R u1 Z195 1)⟩,⟨(R u88 Z1135 88),Z4555,Z7532,(R u88 Z1135 88)⟩,⟨Z1826,Z5178,Z1826,Z1826⟩,⟨(R u113 Z2511 113),Z5976,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z429,Z3718,(R (R Z7076 u16 16) u80 80),Z429⟩,⟨Z1347,(R Z4752 u72 72),(R Z7762 u64 64),Z1347⟩,⟨Z1962,Z5329,Z1962,Z1962⟩,⟨(R u113 Z2708 113),Z6288,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4020 u72 72) u103 103),Z7278,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1429 60),(R Z4906 u76 76),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2209,(R Z5482 u103 103),Z2209,Z2209⟩,⟨(R u113 Z2927 113),(R Z6532 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3327,(R (R Z6786 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1009,Z4294,(R (R Z7459 u16 16) u80 80),Z1009⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5065 u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2337 45),(R (R Z5724 u63 63) u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z269,Z3553,(R (R Z6935 u16 16) u80 80),Z269⟩,⟨(R u88 Z1181 88),(R Z4595 u106 106),(R Z7587 u64 64),(R u88 Z1181 88)⟩,⟨Z1846,Z5217,Z1846,Z1846⟩,⟨(R u49 Z2528 49),(R (R Z6044 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z480,Z3763,Z7119,Z480⟩,⟨Z1369,(R Z4782 u72 72),Z7798,Z1369⟩,⟨Z1986,(R (R Z5362 u63 63) u127 127),Z1986,Z1986⟩,⟨(R u120 Z2762 120),(R (R Z6320 u16 16) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4078 u76 76),Z7311,(R Z720 u80 80)⟩,⟨(R u29 Z1470 29),(R Z4940 u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2235,(R (R Z5531 u63 63) u127 127),Z2235,Z2235⟩,⟨(R (R Z2993 u106 106) u124 124),Z6596,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3393,Z6810,(R u65 Z118 65)⟩,⟨Z1030,Z4370,(R (R Z7475 u16 16) u80 80),Z1030⟩,⟨Z1735,Z5097,Z1735,Z1735⟩,⟨(R u45 Z2397 45),(R (R Z5782 u63 63) u127 127),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z308,Z3619,Z6953,Z308⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z4650 u106 106),Z7699,(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1862,Z5245,Z1862,Z1862⟩,⟨(R u49 Z2576 49),Z6115,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z536,Z3823,Z7152,Z536⟩,⟨Z1393,(R Z4814 u72 72),(R Z7852 u64 64),Z1393⟩,⟨Z2048,Z5385,Z2048,Z2048⟩,⟨Z2803,(R (R (R Z6347 u16 16) u64 64) u80 80),Z2803,Z2803⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4120 u63 63) u76 76) u127 127),Z7383,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1492 93),(R Z4970 u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2254 60),(R (R (R Z5571 u63 63) u106 106) u127 127),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6660,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u60 Z3054 60),Z6676,(R u1 Z5 1)⟩,⟨Z883,Z4134,(R (R Z7402 u16 16) u80 80),Z883⟩,⟨(R u93 Z1497 93),(R Z4977 u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2260,Z5587,Z2260,Z2260⟩⟩,⟨⟨(R u65 Z129 65),Z3408,Z6829,(R u65 Z129 65)⟩,⟨Z1039,(R Z4392 u103 103),(R (R (R Z7482 u16 16) u64 64) u80 80),Z1039⟩,⟨(R Z1759 u106 106),Z5118,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2456 u64 64),(R Z5800 u106 106),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z318,Z3637,(R Z6970 u64 64),Z318⟩,⟨(R u93 Z1281 93),(R Z4668 u106 106),Z7707,(R u93 Z1281 93)⟩,⟨Z1867,Z5259,Z1867,Z1867⟩,⟨(R u49 Z2587 49),Z6148,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z555,Z3850,(R (R Z7173 u16 16) u80 80),Z555⟩,⟨Z1401,(R (R (R Z4825 u63 63) u72 72) u127 127),Z1401,Z1401⟩,⟨(R u120 Z2070 120),(R Z5398 u106 106),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2820 120),Z6366,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u109 (R u93 Z3141 93) 109),Z6734,(R u65 Z27 65)⟩,⟨Z942,(R (R Z4186 u63 63) u127 127),(R (R Z7421 u16 16) u80 80),Z942⟩,⟨(R u93 Z1530 93),(R (R (R Z5011 u63 63) u76 76) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2304 45),(R Z5627 u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z166,Z3456,Z6850,Z166⟩,⟨(R Z1117 u24 24),(R (R Z4510 u63 63) u127 127),Z7515,(R Z1117 u24 24)⟩,⟨(R Z1814 u103 103),(R Z5157 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2485 u80 80),(R (R Z5856 u63 63) u127 127),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z360,Z3682,Z7057,Z360⟩,⟨Z1330,(R (R Z4735 u72 72) u76 76),(R Z7740 u64 64),Z1330⟩,⟨Z1945,(R Z5296 u106 106),Z1945,Z1945⟩,⟨Z2628,Z6224,Z2628,Z2628⟩⟩,⟨⟨Z579,(R (R Z3973 u72 72) u76 76),Z7202,Z579⟩,⟨Z1418,(R Z4874 u72 72),Z1418,Z1418⟩,⟨Z2157,Z5455,Z2157,Z2157⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6444,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 Z3305 120),Z6768,(R u1 Z44 1)⟩,⟨Z988,(R (R Z4250 u63 63) u127 127),(R (R Z7448 u16 16) u80 80),Z988⟩,⟨(R u93 Z1582 93),(R (R (R (R Z5041 u63 63) u76 76) u106 106) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2325 109),(R Z5682 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3506,(R Z6880 u64 64),(R u65 Z233 65)⟩,⟨Z1148,(R Z4563 u106 106),Z7547,Z1148⟩,⟨Z1831,Z5194,Z1831,Z1831⟩,⟨(R u113 Z2516 113),Z6000,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3735,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z447 65)⟩,⟨Z1353,(R (R Z4761 u72 72) u106 106),Z7771,Z1353⟩,⟨Z1969,Z5340,Z1969,Z1969⟩,⟨(R u113 Z2726 113),(R (R Z6305 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z688,(R (R (R Z4046 u63 63) u72 72) u127 127),(R (R Z7298 u16 16) u80 80),Z688⟩,⟨Z1440,(R (R (R Z4920 u63 63) u76 76) u127 127),Z1440,Z1440⟩,⟨Z2219,(R (R (R Z5493 u63 63) u106 106) u127 127),Z2219,Z2219⟩,⟨Z2946,Z6552,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3339,(R (R Z6791 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1018,Z4314,(R (R Z7464 u16 16) u80 80),Z1018⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5072 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2359 109),(R Z5736 u106 106),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z290,Z3574,(R (R Z6940 u16 16) u80 80),Z290⟩,⟨Z1200,(R (R Z4619 u63 63) u127 127),(R Z7611 u64 64),Z1200⟩,⟨Z1851,Z5225,Z1851,Z1851⟩,⟨(R u113 Z2549 113),Z6074,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3774,Z7125,(R (R Z507 u76 76) u106 106)⟩,⟨Z1378,(R Z4789 u72 72),(R Z7811 u64 64),Z1378⟩,⟨Z1999,Z5371,Z1999,Z1999⟩,⟨(R u120 Z2771 120),(R (R Z6330 u16 16) u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4090 u76 76) u103 103),Z7323,(R Z746 u16 16)⟩,⟨(R u29 Z1475 29),(R Z4950 u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2240,(R Z5543 u103 103),Z2240,Z2240⟩,⟨(R (R Z2998 u106 106) u124 124),Z6620,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u60 Z3061 60),Z6696,(R u1 Z11 1)⟩,⟨Z907,Z4152,(R (R Z7406 u16 16) u80 80),Z907⟩,⟨(R u29 Z1501 29),(R Z4981 u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5599,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩⟩,⟨⟨Z146,Z3422,Z6833,Z146⟩,⟨(R u93 Z1070 93),Z4426,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u93 Z1070 93)⟩,⟨(R Z1763 u106 106),Z5122,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5816 u63 63) u127 127),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z323,Z3644,(R Z6991 u64 64),Z323⟩,⟨(R u93 Z1293 93),Z4686,(R Z7711 u64 64),(R u93 Z1293 93)⟩,⟨(R u45 Z1873 45),Z5266,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2591 49),Z6164,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z559 u76 76),Z3861,(R (R Z7188 u16 16) u80 80),(R Z559 u76 76)⟩,⟨Z1406,(R Z4836 u72 72),Z1406,Z1406⟩,⟨(R u45 Z2089 45),Z5410,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6384,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3179 u64 64),Z6739,(R u65 Z31 65)⟩,⟨Z959,Z4194,(R (R Z7436 u16 16) u80 80),Z959⟩,⟨(R u93 Z1534 93),(R (R Z5021 u76 76) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2313 109),(R (R (R Z5637 u63 63) u106 106) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3463,Z6857,(R (R Z188 u72 72) u76 76)⟩,⟨(R u88 Z1122 88),(R Z4524 u103 103),Z7519,(R u88 Z1122 88)⟩,⟨Z1819,(R (R Z5164 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u49 Z2491 49),Z5956,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3691,(R (R Z7068 u16 16) u80 80),(R (R Z377 u16 16) u24 24)⟩,⟨Z1337,(R (R Z4741 u72 72) u76 76),(R Z7747 u64 64),Z1337⟩,⟨Z1950,(R (R Z5306 u63 63) u127 127),Z1950,Z1950⟩,⟨(R u120 Z2661 120),(R (R Z6236 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z587 u16 16),(R Z3980 u72 72),Z7209,(R Z587 u16 16)⟩,⟨(R u60 Z1422 60),(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2161,(R (R Z5472 u63 63) u127 127),Z2161,Z2161⟩,⟨(R u120 (R u88 Z2886 88) 120),Z6504,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3317,(R Z6778 u64 64),(R u65 Z64 65)⟩,⟨Z993,Z4258,(R (R (R Z7452 u16 16) u64 64) u80 80),Z993⟩,⟨(R Z1604 u127 127),(R (R (R Z5056 u63 63) u76 76) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2330 45),(R (R Z5701 u63 63) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z249,Z3530,Z6890,Z249⟩,⟨(R Z1169 u24 24),Z4584,Z7555,(R Z1169 u24 24)⟩,⟨Z1835,Z5203,Z1835,Z1835⟩,⟨(R u113 Z2521 113),Z6016,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z466,Z3741,Z7086,Z466⟩,⟨Z1357,(R Z4768 u72 72),(R Z7781 u64 64),Z1357⟩,⟨Z1973,(R Z5345 u106 106),Z1973,Z1973⟩,⟨Z2744,(R (R Z6310 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R Z694 u16 16),(R Z4051 u76 76),(R (R Z7303 u16 16) u80 80),(R Z694 u16 16)⟩,⟨(R Z1460 u76 76),(R Z4924 u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2224,(R (R Z5502 u63 63) u127 127),Z2224,Z2224⟩,⟨Z2956,(R Z6568 u64 64),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3357,Z6797,(R u1 Z101 1)⟩,⟨(R u88 Z1022 88),Z4334,(R (R Z7468 u16 16) u80 80),(R u88 Z1022 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5079,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2381 u106 106),(R (R Z5746 u63 63) u127 127),(R Z2381 u106 106),(R Z2381 u106 106)⟩⟩,⟨⟨(R Z294 u72 72),Z3595,(R (R Z6944 u16 16) u80 80),(R Z294 u72 72)⟩,⟨(R u88 Z1232 88),(R Z4628 u103 103),(R Z7622 u64 64),(R u88 Z1232 88)⟩,⟨Z1855,Z5230,Z1855,Z1855⟩,⟨(R u113 Z2553 113),Z6088,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3799,Z7137,(R (R Z511 u76 76) u106 106)⟩,⟨Z1384,(R (R (R Z4798 u63 63) u72 72) u127 127),(R Z7822 u64 64),Z1384⟩,⟨Z2034,(R Z5375 u106 106),Z2034,Z2034⟩,⟨(R u120 Z2775 120),(R (R Z6340 u16 16) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4096 u76 76) u106 106),Z7346,(R Z771 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z4958 u76 76) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2244,(R (R Z5558 u63 63) u127 127),Z2244,Z2244⟩,⟨(R u60 Z3007 60),Z6632,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u60 Z3068 60),(R Z6712 u64 64),(R u65 Z19 65)⟩,⟨Z926,(R Z4158 u103 103),(R (R Z7412 u16 16) u80 80),Z926⟩,⟨(R u29 Z1505 29),(R Z4991 u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R Z5607 u63 63) u127 127),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩⟩,⟨⟨Z158,Z3433,Z6839,Z158⟩,⟨(R u93 Z1083 93),Z4450,Z7492,(R u93 Z1083 93)⟩,⟨Z1788,(R (R Z5137 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2469,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2469,Z2469⟩⟩,⟨⟨(R Z347 u72 72),Z3651,Z7017,(R Z347 u72 72)⟩,⟨Z1315,(R (R Z4706 u63 63) u127 127),Z7718,Z1315⟩,⟨Z1924,Z5279,Z1924,Z1924⟩,⟨(R u113 Z2605 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z563 u76 76),Z3873,(R (R Z7194 u16 16) u80 80),(R Z563 u76 76)⟩,⟨Z1410,(R (R Z4851 u72 72) u103 103),Z1410,Z1410⟩,⟨(R u109 Z2128 109),(R Z5424 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2874 120),Z6408,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3195,Z6748,(R u1 Z36 1)⟩,⟨Z968,Z4210,(R (R Z7440 u16 16) u80 80),Z968⟩,⟨(R u29 Z1554 29),(R (R (R Z5028 u63 63) u76 76) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2317 109),(R (R Z5652 u63 63) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3488,Z6864,(R (R Z192 u72 72) u76 76)⟩,⟨(R u88 Z1132 88),(R (R Z4550 u63 63) u127 127),Z7524,(R u88 Z1132 88)⟩,⟨Z1823,(R Z5173 u106 106),Z1823,Z1823⟩,⟨(R u113 Z2508 113),Z5968,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3712,(R (R Z7073 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1344,(R (R Z4745 u72 72) u76 76),(R Z7753 u64 64),Z1344⟩,⟨Z1957,Z5322,Z1957,Z1957⟩,⟨(R Z2678 u124 124),Z6272,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4012 u72 72),Z7267,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1426 60),(R (R (R Z4897 u63 63) u72 72) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2197,Z5479,Z2197,Z2197⟩,⟨(R u49 Z2908 49),Z6520,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3321,(R (R Z6783 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1003,Z4275,(R (R Z7456 u16 16) u80 80),Z1003⟩,⟨(R (R Z1629 u16 16) u64 64),Z5061,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),(R Z5718 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z262,Z3538,(R (R Z6917 u16 16) u80 80),Z262⟩,⟨(R u88 Z1178 88),(R Z4591 u103 103),Z7581,(R u88 Z1178 88)⟩,⟨Z1840,Z5211,Z1840,Z1840⟩,⟨(R u49 Z2525 49),(R Z6028 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z475,Z3760,Z7092,Z475⟩,⟨Z1362,(R Z4773 u72 72),(R Z7790 u64 64),Z1362⟩,⟨Z1981,Z5353,Z1981,Z1981⟩,⟨(R Z2757 u56 56),(R (R Z6315 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z715,(R Z4064 u76 76),Z7307,Z715⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R (R Z4936 u63 63) u76 76) u127 127),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2231,(R (R Z5520 u63 63) u127 127),Z2231,Z2231⟩,⟨Z2965,Z6584,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3382,(R Z6805 u64 64),(R u65 Z115 65)⟩,⟨(R u88 Z1027 88),Z4364,(R (R Z7472 u16 16) u80 80),(R u88 Z1027 88)⟩,⟨Z1712,Z5088,Z1712,Z1712⟩,⟨(R u45 Z2386 45),(R Z5769 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3616,Z6949,(R Z299 u72 72)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R (R Z4646 u63 63) u103 103) u127 127),Z7695,(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1859,(R Z5240 u106 106),Z1859,Z1859⟩,⟨(R u113 Z2557 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z522,Z3813,Z7149,Z522⟩,⟨Z1390,(R (R Z4806 u72 72) u106 106),(R Z7836 u64 64),Z1390⟩,⟨Z2041,(R Z5382 u103 103),Z2041,Z2041⟩,⟨Z2780,(R (R Z6344 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z776,(R Z4116 u76 76),Z7372,Z776⟩,⟨(R u93 Z1488 93),(R Z4964 u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2249,(R Z5564 u103 103),Z2249,Z2249⟩,⟨Z3041,Z6648,Z3041,Z3041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u60 Z3078 60) u64 64),Z6726,(R u65 Z23 65)⟩,⟨Z933,(R Z4164 u106 106),(R (R Z7416 u16 16) u80 80),Z933⟩,⟨(R u29 Z1509 29),(R (R Z5004 u76 76) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2300 45),(R Z5618 u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z162,Z3451,Z6843,Z162⟩,⟨Z1102,(R (R Z4467 u63 63) u127 127),Z7499,Z1102⟩,⟨Z1800,Z5143,Z1800,Z1800⟩,⟨Z2478,(R Z5845 u106 106),Z2478,Z2478⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3674,(R (R Z7038 u16 16) u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1323,(R (R Z4731 u63 63) u127 127),(R Z7732 u64 64),Z1323⟩,⟨Z1936,(R Z5287 u103 103),Z1936,Z1936⟩,⟨(R u113 Z2615 113),Z6200,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z569,Z3877,(R (R Z7198 u16 16) u80 80),Z569⟩,⟨Z1414,(R Z4866 u72 72),Z1414,Z1414⟩,⟨Z2151,Z5438,Z2151,Z2151⟩,⟨(R u120 Z2878 120),Z6428,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3207,Z6759,(R u1 Z40 1)⟩,⟨Z983,(R Z4224 u103 103),(R (R Z7444 u16 16) u80 80),Z983⟩,⟨(R u29 Z1565 29),(R (R (R (R Z5035 u63 63) u76 76) u103 103) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2321 109),(R (R Z5671 u63 63) u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3498,Z6871,(R u65 Z221 65)⟩,⟨(R u88 Z1137 88),Z4556,Z7533,(R u88 Z1137 88)⟩,⟨Z1827,(R (R Z5182 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u113 Z2512 113),Z5980,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3719,(R (R Z7077 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1348,(R Z4754 u72 72),(R Z7765 u64 64),Z1348⟩,⟨Z1963,Z5331,Z1963,Z1963⟩,⟨(R u113 Z2713 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4024 u72 72) u106 106),(R Z7282 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1430,(R Z4912 u76 76),Z1430,Z1430⟩,⟨Z2211,(R Z5483 u103 103),Z2211,Z2211⟩,⟨(R u113 Z2928 113),Z6536,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z87,Z3331,(R (R Z6787 u16 16) u80 80),Z87⟩,⟨(R Z1014 u24 24),Z4296,(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z1014 u24 24)⟩,⟨(R u88 Z1637 88),(R Z5066 u106 106),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 Z2338 45),(R (R Z5725 u103 103) u106 106),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z270,Z3564,(R (R Z6936 u16 16) u80 80),Z270⟩,⟨(R u88 Z1182 88),(R Z4596 u106 106),Z7590,(R u88 Z1182 88)⟩,⟨Z1847,Z5220,Z1847,Z1847⟩,⟨(R u49 Z2529 49),Z6052,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z483,Z3764,Z7120,Z483⟩,⟨Z1370,(R (R (R Z4783 u63 63) u72 72) u127 127),(R Z7802 u64 64),Z1370⟩,⟨Z1987,Z5364,Z1987,Z1987⟩,⟨(R u120 Z2763 120),(R (R Z6322 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4082 u76 76),Z7313,(R Z721 u80 80)⟩,⟨(R u29 Z1471 29),(R Z4941 u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2236,Z5533,Z2236,Z2236⟩,⟨(R Z2994 u124 124),(R Z6600 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3394,Z6811,(R u65 Z125 65)⟩,⟨Z1031,Z4374,(R (R Z7476 u16 16) u80 80),Z1031⟩,⟨Z1736,(R (R Z5101 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u109 Z2409 109),(R (R Z5788 u63 63) u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z309,Z3620,Z6954,Z309⟩,⟨Z1254,(R Z4652 u106 106),Z7701,Z1254⟩,⟨Z1863,(R (R Z5246 u63 63) u127 127),Z1863,Z1863⟩,⟨(R u49 Z2577 49),Z6120,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z537,Z3825,Z7153,Z537⟩,⟨Z1394,(R Z4815 u72 72),Z1394,Z1394⟩,⟨(R Z2053 u56 56),Z5388,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z2808 u56 56) u63 63),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4122,(R Z7387 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),(R (R Z4971 u76 76) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2255,(R (R Z5576 u63 63) u127 127),Z2255,Z2255⟩,⟨(R (R Z3048 u124 124) u127 127),Z6664,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u60 Z3055 60),Z6680,(R u1 Z6 1)⟩,⟨Z894,Z4138,(R (R Z7403 u16 16) u80 80),Z894⟩,⟨(R u93 Z1498 93),(R (R (R Z4978 u63 63) u76 76) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u60 Z2261 60),(R Z5591 u106 106),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u65 Z130 65),Z3410,Z6830,(R u65 Z130 65)⟩,⟨Z1042,Z4402,(R (R Z7484 u16 16) u80 80),Z1042⟩,⟨(R Z1760 u106 106),(R Z5119 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2457 u16 16),(R (R (R Z5801 u63 63) u106 106) u127 127),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z320,Z3639,Z6982,Z320⟩,⟨(R u93 Z1286 93),(R (R (R Z4670 u63 63) u106 106) u127 127),Z7708,(R u93 Z1286 93)⟩,⟨Z1868,(R Z5260 u103 103),Z1868,Z1868⟩,⟨(R u49 Z2588 49),Z6152,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z556,Z3854,Z7177,Z556⟩,⟨Z1403,(R Z4827 u72 72),Z1403,Z1403⟩,⟨(R u120 Z2073 120),(R Z5401 u106 106),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6367,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u109 (R u93 Z3150 93) 109),Z6735,(R u65 Z28 65)⟩,⟨Z944,(R (R Z4187 u63 63) u127 127),(R (R (R Z7422 u16 16) u64 64) u80 80),Z944⟩,⟨(R u93 Z1531 93),(R (R Z5014 u76 76) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2305 45),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z167,Z3458,Z6851,Z167⟩,⟨(R Z1118 u24 24),(R (R Z4511 u63 63) u127 127),Z7516,(R Z1118 u24 24)⟩,⟨Z1815,(R Z5158 u106 106),Z1815,Z1815⟩,⟨(R Z2486 u80 80),(R (R Z5862 u63 63) u127 127),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z366,Z3684,Z7060,Z366⟩,⟨Z1333,(R (R Z4736 u72 72) u76 76),Z7741,Z1333⟩,⟨Z1946,(R (R (R Z5297 u63 63) u106 106) u127 127),Z1946,Z1946⟩,⟨(R u60 Z2648 60),Z6228,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z580,(R (R Z3974 u72 72) u76 76),Z7205,Z580⟩,⟨Z1419,(R (R (R Z4875 u63 63) u72 72) u127 127),Z1419,Z1419⟩,⟨Z2158,Z5459,Z2158,Z2158⟩,⟨(R u120 Z2883 120),(R Z6448 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3306,Z6770,(R u1 Z45 1)⟩,⟨Z989,(R (R Z4251 u63 63) u127 127),(R (R Z7449 u16 16) u80 80),Z989⟩,⟨(R u93 Z1590 93),(R (R (R Z5046 u63 63) u76 76) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2326 109),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3512,(R Z6882 u64 64),(R u65 Z239 65)⟩,⟨Z1160,(R Z4564 u106 106),Z7548,Z1160⟩,⟨Z1832,Z5197,Z1832,Z1832⟩,⟨(R u113 Z2517 113),Z6004,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z455,Z3737,Z7082,Z455⟩,⟨Z1354,(R Z4763 u72 72),(R Z7775 u64 64),Z1354⟩,⟨Z1970,Z5341,Z1970,Z1970⟩,⟨Z2731,(R (R Z6306 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z689,(R (R (R Z4047 u63 63) u72 72) u127 127),(R (R Z7300 u16 16) u80 80),Z689⟩,⟨Z1441,(R Z4921 u76 76),Z1441,Z1441⟩,⟨Z2220,Z5494,Z2220,Z2220⟩,⟨(R u60 Z2947 60),Z6556,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3351,(R (R (R Z6792 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z1019,Z4318,(R (R Z7465 u16 16) u80 80),Z1019⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5073,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2363 109),(R (R (R Z5737 u63 63) u106 106) u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z291,Z3575,(R (R Z6941 u16 16) u80 80),Z291⟩,⟨(R u88 Z1228 88),(R (R Z4620 u63 63) u127 127),Z7612,(R u88 Z1228 88)⟩,⟨Z1852,Z5226,Z1852,Z1852⟩,⟨(R u113 Z2550 113),Z6076,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3793,Z7126,(R (R Z508 u76 76) u106 106)⟩,⟨Z1380,(R Z4790 u72 72),(R Z7816 u64 64),Z1380⟩,⟨Z2030,(R (R Z5372 u63 63) u127 127),Z2030,Z2030⟩,⟨(R u120 Z2772 120),(R (R Z6332 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4092 u76 76) u103 103),Z7326,(R Z747 u16 16)⟩,⟨(R u29 Z1476 29),(R (R (R Z4951 u63 63) u76 76) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2241,(R (R Z5550 u63 63) u127 127),Z2241,Z2241⟩,⟨Z2999,Z6624,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u60 Z3062 60),(R Z6700 u64 64),(R u1 Z12 1)⟩,⟨Z908,Z4154,(R (R Z7408 u16 16) u80 80),Z908⟩,⟨(R u29 Z1502 29),(R Z4986 u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z5601 u106 106),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩⟩,⟨⟨Z147,Z3424,Z6834,Z147⟩,⟨(R u93 Z1076 93),Z4430,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u93 Z1076 93)⟩,⟨Z1765,Z5125,Z1765,Z1765⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5817 u103 103) u106 106),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z325,Z3645,Z7010,Z325⟩,⟨(R u93 Z1299 93),(R (R Z4690 u63 63) u127 127),Z7712,(R u93 Z1299 93)⟩,⟨(R u109 Z1905 109),(R (R Z5267 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2602 113),(R Z6168 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z560 u76 76),Z3864,(R (R Z7191 u16 16) u80 80),(R Z560 u76 76)⟩,⟨Z1407,(R (R (R Z4837 u63 63) u72 72) u127 127),Z1407,Z1407⟩,⟨(R u45 Z2095 45),(R (R Z5411 u63 63) u127 127),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2871 120),Z6388,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3181 u64 64),Z6741,(R u65 Z32 65)⟩,⟨Z960,Z4198,(R (R Z7437 u16 16) u80 80),Z960⟩,⟨(R u93 Z1535 93),(R (R Z5022 u76 76) u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2314 109),(R (R Z5642 u63 63) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3464,Z6858,(R (R Z189 u72 72) u76 76)⟩,⟨(R u88 Z1124 88),(R Z4527 u106 106),Z7520,(R u88 Z1124 88)⟩,⟨Z1820,(R (R Z5165 u103 103) u106 106),Z1820,Z1820⟩,⟨(R u49 Z2505 49),Z5958,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3707,(R (R Z7069 u16 16) u80 80),(R (R Z378 u16 16) u24 24)⟩,⟨Z1341,(R (R Z4742 u72 72) u76 76),Z7748,Z1341⟩,⟨Z1951,(R (R Z5312 u63 63) u127 127),Z1951,Z1951⟩,⟨(R u120 Z2666 120),Z6244,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z588 u16 16),(R Z3984 u72 72),Z7241,(R Z588 u16 16)⟩,⟨(R u60 Z1423 60),(R (R Z4887 u72 72) u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2162,(R Z5473 u103 103),Z2162,Z2162⟩,⟨(R u120 Z2887 120),Z6508,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3318,(R (R Z6779 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z997,Z4262,(R (R Z7453 u16 16) u80 80),Z997⟩,⟨Z1606,Z5057,Z1606,Z1606⟩,⟨(R u45 Z2331 45),(R (R Z5707 u63 63) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z255,Z3531,(R Z6900 u64 64),Z255⟩,⟨(R Z1172 u24 24),(R (R Z4587 u63 63) u127 127),(R Z7556 u64 64),(R Z1172 u24 24)⟩,⟨Z1836,Z5206,Z1836,Z1836⟩,⟨Z2522,Z6020,Z2522,Z2522⟩⟩,⟨⟨Z471,Z3756,Z7088,Z471⟩,⟨Z1358,(R Z4769 u72 72),Z7782,Z1358⟩,⟨Z1974,Z5347,Z1974,Z1974⟩,⟨Z2753,(R (R Z6311 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R Z695 u16 16),(R Z4052 u76 76),(R (R Z7304 u16 16) u80 80),(R Z695 u16 16)⟩,⟨(R Z1461 u124 124),(R (R Z4929 u76 76) u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2225,(R (R Z5508 u63 63) u127 127),Z2225,Z2225⟩,⟨(R u60 Z2958 60),Z6572,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3359,Z6799,(R u1 Z102 1)⟩,⟨Z1023,(R Z4338 u103 103),(R (R Z7469 u16 16) u80 80),Z1023⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5081 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2382,(R (R Z5752 u63 63) u127 127),Z2382,Z2382⟩⟩,⟨⟨(R Z295 u72 72),Z3613,(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z295 u72 72)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z4630 u103 103),Z7689,(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1856,Z5233,Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z6092,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z512,Z3800,Z7138,Z512⟩,⟨Z1385,(R Z4799 u72 72),(R Z7831 u64 64),Z1385⟩,⟨Z2035,Z5377,Z2035,Z2035⟩,⟨(R u120 Z2776 120),(R (R Z6341 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4104 u76 76),Z7347,(R Z772 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z4959 u76 76) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2245 60),(R (R Z5559 u103 103) u106 106),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3008 60),Z6636,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u60 Z3072 60),(R (R Z6716 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z930,(R Z4160 u103 103),(R (R Z7413 u16 16) u80 80),Z930⟩,⟨(R u29 Z1506 29),(R (R Z4994 u76 76) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2297 45),(R Z5609 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z159,Z3434,Z6840,Z159⟩,⟨Z1091,Z4452,Z7494,Z1091⟩,⟨Z1789,Z5139,Z1789,Z1789⟩,⟨Z2472,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2472,Z2472⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3653,Z7022,(R (R Z348 u72 72) u103 103)⟩,⟨Z1316,(R (R Z4707 u63 63) u127 127),(R Z7722 u64 64),Z1316⟩,⟨Z1925,Z5280,Z1925,Z1925⟩,⟨(R u113 Z2612 113),Z6180,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z564,Z3874,(R (R Z7195 u16 16) u80 80),Z564⟩,⟨Z1411,(R (R Z4852 u72 72) u106 106),Z1411,Z1411⟩,⟨(R Z2133 u106 106),Z5426,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6412,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3197,(R (R Z6749 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z969,Z4215,(R (R Z7441 u16 16) u80 80),Z969⟩,⟨(R u29 Z1555 29),(R (R (R Z5029 u76 76) u103 103) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2318 109),Z5654,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3489,(R Z6868 u64 64),(R (R Z193 u72 72) u76 76)⟩,⟨(R u88 Z1133 88),(R (R Z4551 u63 63) u127 127),Z7525,(R u88 Z1133 88)⟩,⟨Z1824,(R Z5176 u106 106),Z1824,Z1824⟩,⟨(R u113 Z2509 113),(R (R Z5970 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3715,(R (R Z7074 u16 16) u80 80),(R u1 Z414 1)⟩,⟨Z1345,(R (R (R (R Z4750 u63 63) u72 72) u76 76) u127 127),Z7754,Z1345⟩,⟨Z1960,(R (R Z5326 u63 63) u127 127),Z1960,Z1960⟩,⟨(R u49 Z2682 49),Z6280,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4014 u72 72),(R Z7271 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1427,(R (R (R Z4903 u63 63) u72 72) u127 127),Z1427,Z1427⟩,⟨Z2198,(R (R Z5480 u63 63) u127 127),Z2198,Z2198⟩,⟨Z2916,Z6524,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3323,(R (R Z6784 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1004,Z4276,(R (R Z7457 u16 16) u80 80),Z1004⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5062,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2335 45),Z5720,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z263,Z3540,(R (R Z6932 u16 16) u80 80),Z263⟩,⟨(R u88 Z1179 88),(R Z4592 u103 103),Z7582,(R u88 Z1179 88)⟩,⟨Z1843,Z5213,Z1843,Z1843⟩,⟨(R u49 Z2526 49),Z6036,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z477,Z3761,Z7093,Z477⟩,⟨Z1365,(R Z4775 u72 72),(R Z7796 u64 64),Z1365⟩,⟨Z1983,Z5354,Z1983,Z1983⟩,⟨(R Z2758 u56 56),(R (R Z6316 u16 16) u80 80),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4070 u76 76),Z7309,(R Z718 u80 80)⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z4937 u76 76),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2232,(R Z5524 u103 103),Z2232,Z2232⟩,⟨Z2979,Z6588,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3385,Z6807,(R u65 Z116 65)⟩,⟨(R u88 Z1028 88),(R (R Z4366 u63 63) u127 127),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u88 Z1028 88)⟩,⟨Z1723,Z5091,Z1723,Z1723⟩,⟨(R u45 Z2393 45),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z300,Z3617,Z6950,Z300⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z7696 u64 64),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1860,Z5241,Z1860,Z1860⟩,⟨(R u113 Z2558 113),(R (R Z6112 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z531,Z3816,Z7150,Z531⟩,⟨Z1391,(R Z4811 u72 72),(R Z7841 u64 64),Z1391⟩,⟨Z2043,(R Z5383 u106 106),Z2043,Z2043⟩,⟨Z2785,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4118 u63 63) u76 76) u127 127),(R Z7376 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1489 93),(R (R (R Z4965 u63 63) u76 76) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2250 60),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3045,(R Z6652 u64 64),Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3105,(R Z6730 u64 64),(R u65 Z24 65)⟩,⟨Z934,Z4170,(R (R Z7417 u16 16) u80 80),Z934⟩,⟨(R u29 Z1510 29),(R (R Z5005 u76 76) u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2301 45),Z5623,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z163,Z3452,(R Z6847 u64 64),Z163⟩,⟨Z1113,Z4470,(R Z7500 u64 64),Z1113⟩,⟨Z1801,Z5146,Z1801,Z1801⟩,⟨Z2482,(R (R (R Z5846 u63 63) u106 106) u127 127),Z2482,Z2482⟩⟩,⟨⟨(R Z352 u103 103),Z3675,Z7039,(R Z352 u103 103)⟩,⟨Z1327,(R (R Z4732 u63 63) u127 127),Z7733,Z1327⟩,⟨Z1937,(R Z5290 u103 103),Z1937,Z1937⟩,⟨(R u113 Z2616 113),Z6208,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z573,Z3878,(R (R Z7199 u16 16) u80 80),Z573⟩,⟨Z1415,(R (R (R Z4867 u63 63) u72 72) u127 127),Z1415,Z1415⟩,⟨Z2152,(R (R Z5442 u63 63) u127 127),Z2152,Z2152⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6432,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3208,(R Z6763 u64 64),(R u1 Z41 1)⟩,⟨Z984,(R Z4226 u106 106),(R (R Z7445 u16 16) u80 80),Z984⟩,⟨(R u29 Z1567 29),(R (R Z5036 u76 76) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2322 109),Z5674,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3500,(R Z6873 u64 64),(R u65 Z226 65)⟩,⟨Z1138,(R Z4559 u103 103),Z7536,Z1138⟩,⟨Z1828,Z5185,Z1828,Z1828⟩,⟨(R u113 Z2513 113),Z5988,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3721,(R (R Z7078 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1349,(R Z4755 u72 72),(R Z7767 u64 64),Z1349⟩,⟨Z1965,(R Z5332 u103 103),Z1965,Z1965⟩,⟨(R u113 Z2714 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4028 u72 72),(R (R Z7293 u16 16) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1431 60),(R (R Z4913 u76 76) u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2212,(R (R (R Z5487 u63 63) u103 103) u127 127),Z2212,Z2212⟩,⟨(R u113 Z2933 113),Z6540,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨Z88,Z3333,(R (R Z6788 u16 16) u80 80),Z88⟩,⟨(R Z1015 u24 24),Z4306,(R (R Z7461 u16 16) u80 80),(R Z1015 u24 24)⟩,⟨(R u88 Z1643 88),Z5067,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2339 45),(R Z5727 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z281,Z3566,(R (R Z6937 u16 16) u80 80),Z281⟩,⟨(R u88 Z1183 88),Z4615,Z7599,(R u88 Z1183 88)⟩,⟨Z1848,(R (R Z5221 u63 63) u127 127),Z1848,Z1848⟩,⟨(R u49 Z2530 49),Z6060,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z491,Z3765,Z7121,Z491⟩,⟨Z1374,(R Z4784 u72 72),Z7803,Z1374⟩,⟨Z1989,(R Z5365 u103 103),Z1989,Z1989⟩,⟨(R u120 Z2764 120),(R (R Z6323 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z722,(R Z4083 u76 76),Z7314,Z722⟩,⟨(R u29 Z1472 29),(R Z4942 u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2237,(R Z5534 u103 103),Z2237,Z2237⟩,⟨(R (R Z2995 u106 106) u124 124),Z6604,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3395,Z6812,(R u65 Z126 65)⟩,⟨(R u88 Z1032 88),Z4378,(R (R Z7477 u16 16) u80 80),(R u88 Z1032 88)⟩,⟨Z1737,Z5106,Z1737,Z1737⟩,⟨(R u109 Z2412 109),(R Z5791 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z310,Z3632,Z6955,Z310⟩,⟨(R u29 Z1255 29),(R Z4656 u106 106),Z7703,(R u29 Z1255 29)⟩,⟨Z1864,Z5249,Z1864,Z1864⟩,⟨(R u49 Z2578 49),Z6132,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z550,Z3830,Z7154,Z550⟩,⟨Z1395,(R Z4816 u72 72),Z1395,Z1395⟩,⟨(R Z2056 u56 56),(R (R Z5389 u63 63) u127 127),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R Z2809 u56 56) u63 63),Z6352,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4126,(R (R Z7398 u16 16) u80 80),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1494 93),(R (R Z4972 u76 76) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2256 60),Z5579,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3049 u124 124),Z6668,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37094 ok37094)
