import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s35994 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3457327) (lf 15570763880) (lf 155659)) (node (lf 999903581552459926) (lf 112163272949836) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 94905178124558541550600218) (lf 7084360459103108497438) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369941) (lf 1098994318561935396) (lf 8389369941) (lf 8389369941))) (node (node (lf 92918464454789) (lf 3195235) (lf 8707800041680603316260) (lf 92918464454789)) (node (lf 97318121808009) (lf 9297933711458680799248) (lf 97318121808009) (lf 97318121808009)) (node (lf 105565935583390) (lf 8265069178910537269288) (lf 105565935583390) (lf 105565935583390)) (node (lf 16040927463) (lf 93467615510536) (lf 16040927463) (lf 16040927463))) (node (node (lf 711647915559436422) (lf 1135014318145765392) (lf 130854233194546) (lf 711647915559436422)) (node (lf 4228259883) (lf 9297915701458217795608) (lf 4228259883) (lf 4228259883)) (node (lf 42336231399437) (lf 9297996782744185028662) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679219) (lf 8707628891700623392780) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 927848736896958504) (lf 1237015) (lf 1237015)) (node (lf 64325524299797) (lf 810742494416699420) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726248130400632900) (lf 1044951121422778380) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 25636585534) (lf 801722101559345172) (lf 25636585534) (lf 25636585534)))) (node (node (node (lf 7158066364012550996100) (lf 3178813) (lf 134153572876356) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 6715299469142098378768) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738222026781) (lf 837756397747126302) (lf 35738222026781) (lf 35738222026781)) (node (lf 193520556769360) (lf 1004407182319927344) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 10403029131) (lf 3309941) (lf 1098969576328626214) (lf 10403029131)) (node (lf 3959791659) (lf 7527109330774125920272) (lf 3959791659) (lf 3959791659)) (node (lf 1614019) (lf 8264961094718503436332) (lf 1614019) (lf 1614019)) (node (lf 128108541542568) (lf 765686707470549000) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 44533509398537) (lf 107213658325020) (lf 1062977067757174888) (lf 44533509398537)) (node (lf 4362477609) (lf 8264952076524132401176) (lf 4362477609) (lf 4362477609)) (node (lf 130305886822541) (lf 864793388674187322) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664461493) (lf 936825693676208140) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1253401) (lf 819754091852234787) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 1135006070465789980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728663) (lf 1062965520066510862) (lf 1728663) (lf 1728663)) (node (lf 3514795) (lf 12349374500) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3211591) (lf 765702100633337892) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 927820693310242832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 68723570810909) (lf 6641602578033813061672) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892547) (lf 15973638328) (lf 1892547) (lf 1892547))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 882798990016872490) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 1008885487811330064) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638077639) (lf 9298086849239174463532) (lf 15638077639) (lf 15638077639)) (node (lf 8389501005) (lf 666609714691473420) (lf 8389501005) (lf 8389501005))) (node (node (lf 936828446616682632) (lf 756691601501478942) (lf 1071971073274806334) (lf 936828446616682632)) (node (lf 106114751733905) (lf 7600923333064909127704) (lf 106114751733905) (lf 106114751733905)) (node (lf 8781650092566125297862) (lf 1135012667535818816) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056315) (lf 15973072910) (lf 2056315) (lf 2056315))) (node (node (lf 972878684850667668) (lf 1008913530995081268) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135802102669479) (lf 105558753935388) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272217) (lf 14161362986) (lf 15101272217) (lf 15101272217)) (node (lf 3522833) (lf 15973269542) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3539285) (lf 101166076100644) (lf 11208417415)) (node (lf 57727112241161) (lf 6715371526736136437776) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592287) (lf 819747496795750440) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 1062965524495695952) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891648401540) (lf 878301992559493136) (lf 1098979475960266800) (lf 918828891648401540)) (node (lf 97318390292621) (lf 6346391613663047041048) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 864790090139303988) (lf 1663051) (lf 1663051)) (node (lf 9298226494919463764140) (lf 6493992581253686394892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 15944596496389) (lf 878304192522305566) (lf 15944596496389) (lf 15944596496389)) (node (lf 102816619585683) (lf 837756396002066460) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573325) (lf 116007604027400) (lf 123709085573325) (lf 123709085573325)) (node (lf 14020088513050675347548) (lf 114359142055956) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 33537051025429) (lf 102260219002915) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115288703145) (lf 7084306415907579953182) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810587) (lf 15839420524) (lf 1810587) (lf 1810587)) (node (lf 3408159) (lf 114361021104176) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3309875) (lf 12751192124) (lf 1204357)) (node (lf 303139) (lf 1008919579315667022) (lf 303139) (lf 303139)) (node (lf 105015911211163) (lf 8264952079822667284510) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369885) (lf 116009617293350) (lf 8389369885) (lf 8389369885))) (node (node (lf 11342520453) (lf 3342691) (lf 7010528451209908797478) (lf 11342520453)) (node (lf 128104447385737) (lf 7527082309176361648144) (lf 128104447385737) (lf 128104447385737)) (node (lf 35738356260913) (lf 9298167911833444024360) (lf 35738356260913) (lf 35738356260913)) (node (lf 16577847527) (lf 104462731952136) (lf 16577847527) (lf 16577847527))) (node (node (lf 927828394321764486) (lf 810737553325326360) (lf 8560145031993947045938) (lf 927828394321764486)) (node (lf 4228210727) (lf 7084324427007554584600) (lf 4228210727) (lf 4228210727)) (node (lf 59928551661581) (lf 8265006136212335362102) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 7010555458514021908492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691192343) (lf 1008898681950724136) (lf 3691192343) (lf 3691192343)) (node (lf 101716973740181) (lf 918828887084204060) (lf 101716973740181) (lf 101716973740181)) (node (lf 729111) (lf 1098994316951322636) (lf 729111) (lf 729111)) (node (lf 16913268928) (lf 130854232948756) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 134154378182736) (lf 4630585349)) (node (lf 125905692598437) (lf 7600743184681767469072) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723570860085) (lf 7600923336363444011038) (lf 68723570860085) (lf 68723570860085)) (node (lf 942181) (lf 130856045117488) (lf 942181) (lf 942181))) (node (node (lf 11476787339) (lf 3424633) (lf 828759099868315690) (lf 11476787339)) (node (lf 837764100167843978) (lf 9297996761853464100880) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 11953940561512599404548) (lf 837764094328520748) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181262891) (lf 855785093397463048) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035389090457605734408) (lf 100066497314844) (lf 1062953972912341052) (lf 10035389090457605734408)) (node (lf 532529) (lf 7527091320773662916632) (lf 532529) (lf 532529)) (node (lf 8707800064226900869260) (lf 9298077849736501100602) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 134706416615604) (lf 1098955282677465100) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1261056275853262868) (lf 837768497676632116) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 34638307680295) (lf 927841584031383580) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023623) (lf 950350790772703252) (lf 2023623) (lf 2023623)) (node (lf 3293449) (lf 114360215797796) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 8707628904894762926116) (lf 13221798021)) (node (lf 127005875298439) (lf 6198817656675055681552) (lf 127005875298439) (lf 127005875298439)) (node (lf 95509714816837451367415836) (lf 7527046293573482151976) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1925283) (lf 116012436029500) (lf 1925283) (lf 1925283))) (node (node (lf 95117487743115) (lf 3473791) (lf 130853292703786) (lf 95117487743115)) (node (lf 33538393350181) (lf 756688302966538264) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564237449) (lf 7527091336166825705524) (lf 14564237449) (lf 14564237449)) (node (lf 110016824868412175078228012) (lf 91268860657676) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 936845489248239752) (lf 774706000279396382) (lf 1071986467645784144) (lf 936845489248239752)) (node (lf 105564995911824) (lf 7600977376260437671960) (lf 105564995911824) (lf 105564995911824)) (node (lf 1712209) (lf 1008919572671791182) (lf 1712209) (lf 1712209)) (node (lf 1007731) (lf 1071953477867274254) (lf 1007731) (lf 1007731))) (node (node (lf 1269787) (lf 878304194132918326) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 112155823800348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 14966718512) (lf 761883) (lf 761883)) (node (lf 3375385) (lf 11408998442) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13745036271623) (lf 3490135) (lf 130854233079844) (lf 13745036271623)) (node (lf 57727649128457) (lf 7600815242275805528080) (lf 57727649128457) (lf 57727649128457)) (node (lf 4228341791) (lf 7527109343968265453608) (lf 4228341791) (lf 4228341791)) (node (lf 16443580645) (lf 1062977070374420584) (lf 16443580645) (lf 16443580645))) (node (node (lf 1140973575) (lf 878307490117713936) (lf 1062946276330930224) (lf 1140973575)) (node (lf 130303739125901) (lf 7084261376612771282968) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214667) (lf 8265060178308352278580) (lf 5302214667) (lf 5302214667)) (node (lf 131407344877774) (lf 7231862344203410636812) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 46731190509573) (lf 86867056025630) (lf 46731190509573) (lf 46731190509573)) (node (lf 8929043885775664726162) (lf 1008893184392282140) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085573265) (lf 14161117196) (lf 123709085573265) (lf 123709085573265)) (node (lf 14020088509751603462204) (lf 6272631656766815633428) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10478164998020038606868) (lf 1008913531397734458) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864792845495992472) (lf 8264898036627138740254) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056403) (lf 950350791846445092) (lf 2056403) (lf 2056403)) (node (lf 3522847) (lf 134152230699056) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 15838576700) (lf 1204359)) (node (lf 1351843) (lf 138549404860500) (lf 1351843) (lf 1351843)) (node (lf 855786745484361882) (lf 7527091324072197799966) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843423) (lf 1098994318696153126) (lf 1843423) (lf 1843423))) (node (node (lf 11342651529) (lf 3285391) (lf 8560081975002093977638) (lf 11342651529)) (node (lf 128105521160329) (lf 9297969740255699828752) (lf 128105521160329) (lf 128105521160329)) (node (lf 175926223028272) (lf 7527082324569524437036) (lf 175926223028272) (lf 175926223028272)) (node (lf 15503777959) (lf 15973023752) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854093) (lf 927848735823216664) (lf 127555697705020) (lf 26939175854093)) (node (lf 11142112670088564097038) (lf 8264916047727113371672) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 100344827939109294114897932) (lf 927841584434233398) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389566565) (lf 1071953477733056524) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893319) (lf 837764099630121004) (lf 10268893319) (lf 10268893319)) (node (lf 134702322573461) (lf 1135001672419213340) (lf 134702322573461) (lf 134702322573461)) (node (lf 1540279456575832086) (lf 950350790370050062) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 3195139) (lf 130851816308756) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 134156257230956) (lf 2483200005)) (node (lf 125906229502117) (lf 711647907975233552) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738221977645) (lf 918821191039942686) (lf 35738221977645) (lf 35738221977645)) (node (lf 106994141370981130044981282) (lf 1044951123972915250) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 7674638261661448142890) (lf 7453250302387237781643)) (node (lf 1053944578863022218) (lf 8265006115321614434320) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1026932878448541828) (lf 864785692092792876) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726059) (lf 78074720927756) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316511015049) (lf 105564055535644) (lf 130855037599804) (lf 97316511015049)) (node (lf 4362477613) (lf 9297978751853001097240) (lf 4362477613) (lf 4362477613)) (node (lf 1695823) (lf 9298167921729048674362) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 9003074034455920082956) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 878307492533633076) (lf 84122774184073) (lf 84122774184073)) (node (lf 1396149973036613654) (lf 864793387331960860) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1777753) (lf 950373880517230612) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 134151425392676) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 7010555471708161441828) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 6862900443329807499280) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362592315) (lf 6715425583125804515368) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 134154579509308) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787525) (lf 89619861569552) (lf 1071961176327831594) (lf 112709673787525)) (node (lf 59927477755949) (lf 837753097467166744) (lf 59927477755949) (lf 59927477755949)) (node (lf 15638077577) (lf 7084387492795500675124) (lf 15638077577) (lf 15638077577)) (node (lf 139104127590605) (lf 9395732492) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10403094675) (lf 810734798842003486) (lf 10403094675) (lf 10403094675)) (node (lf 63225878470707) (lf 927825091759816728) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510223439) (lf 950337595827666952) (lf 6510223439) (lf 6510223439)) (node (lf 16980599019) (lf 90169885884436) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959676955) (lf 107214598209590) (lf 3959676955) (lf 3959676955)) (node (lf 9076653869361651826838) (lf 1008919572671741980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007691) (lf 1826876) (lf 1007691) (lf 1007691)) (node (lf 3522841) (lf 129753781469226) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740061028098481635332) (lf 3375457) (lf 936838887815741476) (lf 9740061028098481635332)) (node (lf 92919941079177) (lf 6641602564839673528336) (lf 92919941079177) (lf 92919941079177)) (node (lf 516151) (lf 9297996775047603634216) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 1099008065611399276) (lf 15906676933) (lf 15906676933))) (node (node (lf 5301854223) (lf 79170474631184) (lf 8707718983484380266544) (lf 5301854223)) (node (lf 130303739076749) (lf 6346436649659320827928) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772278987) (lf 9298086853637220974644) (lf 15772278987) (lf 15772278987)) (node (lf 7315726385) (lf 1071946880663191564) (lf 7315726385) (lf 7315726385))) (node (node (lf 99516071190675) (lf 1008913529518686238) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538661834789) (lf 819747494782369820) (lf 33538661834789) (lf 33538661834789)) (node (lf 15101206673) (lf 1004396184787566604) (lf 15101206673) (lf 15101206673)) (node (lf 16980549853) (lf 738671706776043540) (lf 16980549853) (lf 16980549853))) (node (node (lf 1302559) (lf 927847087293972544) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 6862963501421172195358) (lf 1531963) (lf 1531963)) (node (lf 2056347) (lf 116010826104868) (lf 2056347) (lf 2056347)) (node (lf 3309861) (lf 114361155321906) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335435) (lf 3522871) (lf 127556100358206) (lf 1335435)) (node (lf 1351717) (lf 5829855753602429288464) (lf 1351717) (lf 1351717)) (node (lf 1126002723126591642) (lf 9297978755151535980574) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401323098192) (lf 116010826203184) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 2885787659) (lf 3482023) (lf 855785095410728998) (lf 2885787659)) (node (lf 8560118005452542083208) (lf 819734302656217104) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12953575601) (lf 6863008545114027376684) (lf 12953575601) (lf 12953575601)) (node (lf 860261) (lf 8560027915313891016712) (lf 860261) (lf 860261))) (node (node (lf 44533509398543) (lf 1008913529116033048) (lf 1044939579503476798) (lf 44533509398543)) (node (lf 1450033) (lf 7084360455804573614104) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 1135007169977679926) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852433461) (lf 1044936278015803404) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546503) (lf 918841537910636588) (lf 10671546503) (lf 10671546503)) (node (lf 134702322458773) (lf 918833285130780700) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023641) (lf 116008006680590) (lf 2023641) (lf 2023641)) (node (lf 3293443) (lf 91270471270436) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 7674593222366639472676) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 819734300642738192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723839311917) (lf 9298086841542593069086) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876163) (lf 116011631575108) (lf 1876163) (lf 1876163))) (node (node (lf 24740957921293) (lf 3416479) (lf 101166478753834) (lf 24740957921293)) (node (lf 26941055131661) (lf 8265060158517142978576) (lf 26941055131661) (lf 26941055131661)) (node (lf 1892551) (lf 918828887621337132) (lf 1892551) (lf 1892551)) (node (lf 16846250155) (lf 81373255860236) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697043081) (lf 10939432988) (lf 130857453813820) (lf 114908697043081)) (node (lf 4362477585) (lf 837753099212242968) (lf 4362477585) (lf 4362477585)) (node (lf 1504245711217672206) (lf 9298077853035035983936) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 25233883224) (lf 12349194254) (lf 25233883224) (lf 25233883224))) (node (node (lf 119309428007061) (lf 98966985932852) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802102669491) (lf 1008908577555300380) (lf 135802102669491) (lf 135802102669491)) (node (lf 794713) (lf 1098994317488193556) (lf 794713) (lf 794713)) (node (lf 3375377) (lf 11140562982) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3391829) (lf 9002803831672416895012) (lf 11208302727)) (node (lf 22542605918217) (lf 8264852992934283558928) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356211743) (lf 9297969753449839362088) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047258149) (lf 950373883738456132) (lf 7047258149) (lf 7047258149))) (node (node (lf 918813498284261508) (lf 878296495001272336) (lf 9003074050948594499626) (lf 918813498284261508)) (node (lf 59926403915789) (lf 83568521084952) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476048404616) (lf 8264979113515059462196) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1135037413930598604) (lf 129751768203276) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7748434236364146507923) (lf 878301993499017246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617462112403) (lf 756691601501437980) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750395921) (lf 1004393985495842824) (lf 53331750395921) (lf 53331750395921)) (node (lf 2072701) (lf 97866467393556) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 864793393975787578) (lf 12550627475) (lf 12550627475)) (node (lf 101717107974297) (lf 6346436652957855711262) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827037) (lf 13959323728) (lf 1827037) (lf 1827037)) (node (lf 3473693) (lf 12349472816) (lf 3473693) (lf 3473693)))) (node (node (node (lf 92919001325703) (lf 3490145) (lf 1098968476816998436) (lf 92919001325703)) (node (lf 128104984289447) (lf 7527046280379342618640) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691405471) (lf 9298023796645367906344) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369543845) (lf 78074452492296) (lf 15369543845) (lf 15369543845))) (node (node (lf 113809185431687) (lf 1008885487810928656) (lf 8707800048277673082928) (lf 113809185431687)) (node (lf 1062946280693907596) (lf 7527028270378879615000) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1679437) (lf 7527109351664846848054) (lf 1679437) (lf 1679437)) (node (lf 202317388120112) (lf 765688906493804556) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 98966248267922) (lf 819747495654899752) (lf 98966248267922) (lf 98966248267922)) (node (lf 64324987412517) (lf 927833887449874460) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728707) (lf 116007872462860) (lf 1728707) (lf 1728707)) (node (lf 3129466) (lf 765693304540315668) (lf 3129466) (lf 3129466))) (node (node (lf 1288063580368977934) (lf 1135012670153392192) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 34638576115755) (lf 8264916051025648255006) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321741) (lf 950367284521107492) (lf 6510321741) (lf 6510321741)) (node (lf 3162411) (lf 1507388) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 15839199340) (lf 77978150488493595035746308)) (node (lf 999903581552459918) (lf 1008918479804039244) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 94905178115550791936065562) (lf 7527082316872943042590) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241820701) (lf 1004399485067329574) (lf 6241820701) (lf 6241820701))) (node (node (lf 9731907717) (lf 3228003) (lf 8707908128071660404772) (lf 9731907717)) (node (lf 128104984289445) (lf 6715425569931664982032) (lf 128104984289445) (lf 128104984289445)) (node (lf 105565935550622) (lf 9298086847040151207976) (lf 105565935550622) (lf 105565935550622)) (node (lf 16577798375) (lf 96766150443016) (lf 16577798375) (lf 16577798375))) (node (node (lf 7600770206283894702214) (lf 107212584484888) (lf 1098979476094484530) (lf 7600770206283894702214)) (node (lf 3288686607) (lf 6641602569237720039448) (lf 3288686607) (lf 3288686607)) (node (lf 59928820162629) (lf 7527136373262611120182) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577896691) (lf 1071950179198124044) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677910035) (lf 107213658685480) (lf 1677910035) (lf 1677910035)) (node (lf 64324987297813) (lf 819749693805658140) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 1062965519932293132) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980385985) (lf 9002812830075578630164) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 1089541) (lf 3244349) (lf 127557308317776) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 6862873421732043227152) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723839311931) (lf 8264979101420431556638) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101305041) (lf 950367285326413872) (lf 15101305041) (lf 15101305041))) (node (node (lf 11476770955) (lf 3252619) (lf 1071961176059396134) (lf 11476770955)) (node (lf 90068884532266470469812234) (lf 7600896307069098344464) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630403) (lf 9297978762848117375020) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 828759097586614280) (lf 1925227) (lf 1925227))) (node (node (lf 10035389073414974177288) (lf 94568939094044) (lf 130857722904684) (lf 10035389073414974177288)) (node (lf 3288670225) (lf 9297969744653746339864) (lf 3288670225) (lf 3288670225)) (node (lf 130306960629901) (lf 9298023806540972556346) (lf 130306960629901) (lf 130306960629901)) (node (lf 138554908754148) (lf 1044912086343712780) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13745439023113) (lf 819754092724666420) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098977826827436180) (lf 837769590141796380) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827015) (lf 1098994317085540366) (lf 1827015) (lf 1827015)) (node (lf 3547567) (lf 11006345252) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 7010528450110397169700) (lf 13221601413)) (node (lf 100616656707719) (lf 79170474573840) (lf 100616656707719) (lf 100616656707719)) (node (lf 68723570745373) (lf 6715389554328785485864) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892515) (lf 134154580066420) (lf 1892515) (lf 1892515))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 936842186350624810) (lf 81000834017446539126980612)) (node (lf 33538124898317) (lf 1134986279256752144) (lf 33538124898317) (lf 33538124898317)) (node (lf 15637995657) (lf 1008900880974118956) (lf 15637995657) (lf 15637995657)) (node (lf 8389500973) (lf 7231790286609372577804) (lf 8389500973) (lf 8389500973))) (node (node (lf 7674638247921714299016) (lf 756694358199435294) (lf 1071984267414536254) (lf 7674638247921714299016)) (node (lf 105564995944616) (lf 864774696976515096) (lf 105564995944616) (lf 105564995944616)) (node (lf 8191291231262545068174) (lf 9298167925027583557696) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1024123) (lf 738668408241160206) (lf 1024123) (lf 1024123))) (node (node (lf 7969822186296669536392) (lf 1135006073083625524) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015642841255) (lf 1008911876090232860) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777817) (lf 14966669354) (lf 1777817) (lf 1777817)) (node (lf 3178773) (lf 96768432144426) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 855785095276511268) (lf 13356032135)) (node (lf 26940786647049) (lf 6862945479326081286160) (lf 26940786647049) (lf 26940786647049)) (node (lf 4228341815) (lf 8264961092519480180776) (lf 4228341815) (lf 4228341815)) (node (lf 7852564517) (lf 130856045379664) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 837759150552727568) (lf 855780690384879664) (lf 1171471)) (node (lf 130304007577771) (lf 6641539518842936737816) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302231115) (lf 8265006135112823734324) (lf 5302231115) (lf 5302231115)) (node (lf 1135037413527748780) (lf 828752500785184780) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 29139004497941) (lf 864780749256523806) (lf 29139004497941) (lf 29139004497941)) (node (lf 133603213631667) (lf 864777994168942620) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858316945) (lf 1062965519663857672) (lf 114912858316945) (lf 114912858316945)) (node (lf 14020088513050675347516) (lf 129752305074196) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537050976269) (lf 102265520816186) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115288703129) (lf 7527028273677414498334) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056415) (lf 1949907) (lf 2056415) (lf 2056415)) (node (lf 3440927) (lf 127555160834096) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 13153894460) (lf 1335429)) (node (lf 319523) (lf 1135020368882270286) (lf 319523) (lf 319523)) (node (lf 138001528610987) (lf 9297969747952281223198) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101305037) (lf 950363986120392742) (lf 15101305037) (lf 15101305037))) (node (node (lf 92919001391241) (lf 3178861) (lf 828759099599880230) (lf 92919001391241)) (node (lf 101716705222793) (lf 7600869285471334072336) (lf 101716705222793) (lf 101716705222793)) (node (lf 1441187619047702576) (lf 6715425585324827770924) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040911047) (lf 114358336749576) (lf 16040911047) (lf 16040911047))) (node (node (lf 927828394254614662) (lf 878300893584719896) (lf 8707718984583891894322) (lf 927828394254614662)) (node (lf 2886000655) (lf 7527046284777389129752) (lf 2886000655) (lf 2886000655)) (node (lf 100344827939109294114947140) (lf 918834385179476022) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007157) (lf 7231916387398939181068) (lf 2007157) (lf 2007157))) (node (node (lf 3691241495) (lf 1008913530189774888) (lf 3691241495) (lf 3691241495)) (node (lf 134702591025331) (lf 927836086473162780) (lf 134702591025331) (lf 134702591025331)) (node (lf 680007) (lf 950340894765252622) (lf 680007) (lf 680007)) (node (lf 1835200) (lf 1098979474081218580) (lf 1835200) (lf 1835200)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 129757942218856) (lf 1409392645)) (node (lf 99517145063557) (lf 684626313834856464) (lf 99517145063557) (lf 99517145063557)) (node (lf 33539064438813) (lf 864777995511398430) (lf 33539064438813) (lf 33539064438813)) (node (lf 942187) (lf 1098994319367241776) (lf 942187) (lf 942187))) (node (node (lf 13624270987) (lf 3449251) (lf 792726996932493354) (lf 13624270987)) (node (lf 1053944578930204834) (lf 7527136352371890192400) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 11953940565910645915652) (lf 8264979109117012951084) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 1044936277747367944) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 107214597963804) (lf 130854634897468) (lf 79724190736521)) (node (lf 401425) (lf 7600878297068635340824) (lf 401425) (lf 401425)) (node (lf 8707854109071898132620) (lf 927843783457488954) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135041812513980596) (lf 8707718963693170966540) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10330573011789929414664) (lf 837768491234181172) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1396149973036711974) (lf 100061195714588) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 1630359) (lf 950356288330924052) (lf 1630359) (lf 1630359)) (node (lf 3326217) (lf 127554355527716) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7231862348606289805445) (lf 3490125) (lf 1071950180808736804) (lf 7231862348606289805445)) (node (lf 819747502366670982) (lf 6346391609265000529936) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 95509714830349899516968988) (lf 774711500521963560) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1990851) (lf 127557509644348) (lf 1990851) (lf 1990851))) (node (node (lf 112709673787531) (lf 3506559) (lf 1098971775351881770) (lf 112709673787531)) (node (lf 26941055082509) (lf 774702701744455704) (lf 26941055082509) (lf 26941055082509)) (node (lf 15637979273) (lf 819754093865517108) (lf 15637979273) (lf 15637979273)) (node (lf 139104127639757) (lf 93467883945996) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1812111379) (lf 774706001822973982) (lf 1812111379) (lf 1812111379)) (node (lf 864788446778294416) (lf 918817892505059352) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 53331750412365) (lf 1135020364117213262) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007723) (lf 1044913185855340558) (lf 1007723) (lf 1007723))) (node (node (lf 2080612379) (lf 878307492667850806) (lf 2080612379) (lf 2080612379)) (node (lf 9076653869361651925158) (lf 1008918473160097820) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680011) (lf 14161428530) (lf 680011) (lf 680011)) (node (lf 3408153) (lf 104465013653546) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13745036271621) (lf 3359067) (lf 1098979475154960420) (lf 13745036271621)) (node (lf 10920940892388331929636) (lf 756683907872915472) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 516155) (lf 7600896320263237877800) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 1099005866588143720) (lf 15638241477) (lf 15638241477))) (node (node (lf 2080514063) (lf 918823943845543952) (lf 130853695356976) (lf 2080514063)) (node (lf 97318390243469) (lf 711652309645639704) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214411) (lf 9298077846437966217268) (lf 13893214411) (lf 13893214411)) (node (lf 16040935630) (lf 7674584201973245181964) (lf 16040935630) (lf 16040935630))) (node (node (lf 46732801187861) (lf 86867056287774) (lf 46732801187861) (lf 46732801187861)) (node (lf 8929061900174174208146) (lf 1134993975837704220) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101206733) (lf 14966423564) (lf 15101206733) (lf 15101206733)) (node (lf 16980599029) (lf 6493992585651732906004) (lf 16980599029) (lf 16980599029))) (node (node (lf 10478164998020038606860) (lf 1135009371618508858) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 833265998702641304) (lf 9297915704756752678942) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1728667) (lf 1004393987374891044) (lf 1728667) (lf 1728667)) (node (lf 3178789) (lf 12349489202) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1949756) (lf 1335431)) (node (lf 1368227) (lf 138551552344148) (lf 1368227) (lf 1368227)) (node (lf 1126004372998078634) (lf 7600878300367170224158) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827023) (lf 1004399485335765034) (lf 1827023) (lf 1827023))) (node (node (lf 6198790635083801870468) (lf 3375473) (lf 7010564480006927826982) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 6863008529720864587792) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 175926223011888) (lf 810742496564248620) (lf 175926223011888) (lf 175926223011888)) (node (lf 9076870068535266164902) (lf 6125057697579801018376) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361898509) (lf 89620398899224) (lf 129754720993340) (lf 44531361898509)) (node (lf 1360121175547920398) (lf 9297933715856727310360) (lf 1360121175547920398) (lf 1360121175547920398)) (node (lf 130305886871749) (lf 8265069186607118663734) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389566549) (lf 9002803818478277361676) (lf 8389566549) (lf 8389566549))) (node (node (lf 12282175639) (lf 864785697394393132) (lf 12282175639) (lf 12282175639)) (node (lf 101716973625493) (lf 819754091852234780) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777875) (lf 950356287928270862) (lf 1777875) (lf 1777875)) (node (lf 3227907) (lf 1098959680723976212) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 16376512628) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 756683904920027152) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738221977629) (lf 8265060166213724373022) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892581) (lf 1062965522482430002) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3219847) (lf 8707655929791062081578) (lf 1155085)) (node (lf 1417261) (lf 9298023783451228373008) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 8265006130714777223212) (lf 1630279) (lf 1630279)) (node (lf 16846282987) (lf 6051171644292049518604) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697059465) (lf 107215269134364) (lf 1062963868517138492) (lf 114908697059465)) (node (lf 3288702993) (lf 7084387477402337886232) (lf 3288702993) (lf 3288702993)) (node (lf 1504246261309063238) (lf 7600977398250670227520) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 135805928259766) (lf 81373390077966) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 101715094462601) (lf 918841538447507508) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091763) (lf 918836583665713180) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288981) (lf 1044951121959649300) (lf 6510288981) (lf 6510288981)) (node (lf 3260685) (lf 93469628776486) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764803079) (lf 3490127) (lf 7674638258362913259556) (lf 4764803079)) (node (lf 1035927981061849222) (lf 7084261372214724771856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738356244511) (lf 6862999535715749363752) (lf 35738356244511) (lf 35738356244511)) (node (lf 7315726437) (lf 950373883335802942) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552868493) (lf 107212047613968) (lf 8707800044979138199594) (lf 112711552868493)) (node (lf 59926672416781) (lf 864774695634042904) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638143113) (lf 7527109350565335220276) (lf 15638143113) (lf 15638143113)) (node (lf 139104127590573) (lf 104463000387596) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013707411) (lf 878300893987373086) (lf 12013707411) (lf 12013707411)) (node (lf 92484965266054652776169490) (lf 1008889885857841176) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750412305) (lf 14161084424) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980598971) (lf 91269397528596) (lf 16980598971) (lf 16980598971))) (node (node (lf 10671579283) (lf 1008906383028650038) (lf 10671579283) (lf 10671579283)) (node (lf 9076653868811560468630) (lf 123151745450012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 614427) (lf 14161526846) (lf 614427) (lf 614427)) (node (lf 3375389) (lf 15973302314) (lf 3375389) (lf 3375389)))) (node (node (node (lf 84122371432583) (lf 3408225) (lf 1044925280483246116) (lf 84122371432583)) (node (lf 128104447402149) (lf 6715389541134645952528) (lf 128104447402149) (lf 128104447402149)) (node (lf 4228309023) (lf 7527136365566029725736) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 76974940848136) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365067) (lf 89619862028304) (lf 1071961176730484784) (lf 87420906365067)) (node (lf 792728653582860428) (lf 6641584554839210524696) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893197963) (lf 1008905279020630068) (lf 13893197963) (lf 13893197963)) (node (lf 7315529777) (lf 828753600296828940) (lf 7315529777) (lf 7315529777))) (node (node (lf 99516071190661) (lf 1135014319085289502) (lf 99516071190661) (lf 99516071190661)) (node (lf 33538661834773) (lf 837761893560287260) (lf 33538661834773) (lf 33538661834773)) (node (lf 1008921229322190992) (lf 950356287794053132) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16980484317) (lf 7231862348601457147924) (lf 16980484317) (lf 16980484317))) (node (node (lf 1288046537603203086) (lf 927848738507571264) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 34638710399027) (lf 7084324430306089467934) (lf 34638710399027) (lf 34638710399027)) (node (lf 9224371956932425629850) (lf 116009483075620) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326245) (lf 129754318340146) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597579) (lf 3359035) (lf 15973466174) (lf 1597579)) (node (lf 29140078370853) (lf 6198790635077291409424) (lf 29140078370853) (lf 29140078370853)) (node (lf 9224227823600260169882) (lf 7084387480700872769566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401323098192) (lf 116010288382000) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 5033287691) (lf 3506545) (lf 1044936279760633894) (lf 5033287691)) (node (lf 8560118009301034123400) (lf 8264961079325340647440) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12953526449) (lf 7084369473998944649260) (lf 12953526449) (lf 12953526449)) (node (lf 860201) (lf 6494001586253917896712) (lf 860201) (lf 860201))) (node (node (lf 26939175837705) (lf 1135014318682636312) (lf 130854635896894) (lf 26939175837705)) (node (lf 3288703017) (lf 7527082313574408159256) (lf 3288703017) (lf 3288703017)) (node (lf 130306155323533) (lf 9298167919530025418806) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727329169461) (lf 1062950676525318156) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282224791) (lf 927848737165393964) (lf 12282224791) (lf 12282224791)) (node (lf 828761849185206420) (lf 927840484519739420) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777815) (lf 950363984509779982) (lf 1777815) (lf 1777815)) (node (lf 3318163) (lf 93469494558756) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 8560036937906308562980) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 837748699420655632) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 68723839311901) (lf 1008893184392724510) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876131) (lf 116012436881488) (lf 1876131) (lf 1876131))) (node (node (lf 42333143965709) (lf 3441021) (lf 1044936280029069354) (lf 42333143965709)) (node (lf 59926672416811) (lf 9298077826646756917264) (lf 59926672416811) (lf 59926672416811)) (node (lf 1630343) (lf 9298077842039919706156) (lf 1630343) (lf 1630343)) (node (lf 15772246187) (lf 6051198665889813790732) (lf 15772246187) (lf 15772246187))) (node (node (lf 114910844559501) (lf 13086916636) (lf 1099005860212703292) (lf 114910844559501)) (node (lf 106114751766697) (lf 8264979098121896673304) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912858300559) (lf 927847081992372288) (lf 114912858300559) (lf 114912858300559)) (node (lf 206715971502168) (lf 9529950222) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 119309428007049) (lf 98961684193332) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015777091751) (lf 1135009369000722460) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288921) (lf 14161313828) (lf 6510288921) (lf 6510288921)) (node (lf 3408145) (lf 104464745218086) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134610055) (lf 3424597) (lf 828760198977306660) (lf 10134610055)) (node (lf 57727112241189) (lf 9297870661063897497616) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592311) (lf 6863008542915004121128) (lf 4362592311) (lf 4362592311)) (node (lf 7852630117) (lf 1044951125180874820) (lf 7852630117) (lf 7852630117))) (node (node (lf 7527046280383705464964) (lf 810737552788455440) (lf 101166881407024) (lf 7527046280383705464964)) (node (lf 59927477723149) (lf 1008889885857382424) (lf 59927477723149) (lf 59927477723149)) (node (lf 1044953874094915720) (lf 9297996781644673400884) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1135037413930598572) (lf 15973056524) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1220629) (lf 837756396002107422) (lf 1220629) (lf 1220629)) (node (lf 133602945179827) (lf 774706000279355420) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436448785) (lf 950356287525617672) (lf 5436448785) (lf 5436448785)) (node (lf 68727732084845) (lf 12349243412) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627467) (lf 878307492936286266) (lf 12550627467) (lf 12550627467)) (node (lf 106115288719529) (lf 6641584558137745408030) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810643) (lf 14161674320) (lf 1810643) (lf 1810643)) (node (lf 3490077) (lf 11811651632) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10268778631) (lf 3514795) (lf 8707718976887310499876) (lf 10268778631)) (node (lf 101716168335497) (lf 7600833256674315042832) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115691372703) (lf 918826688598081576) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892455) (lf 81372987424776) (lf 1892455) (lf 1892455))) (node (node (lf 113810124972175) (lf 1008895936393117712) (lf 1071971072335282224) (lf 113810124972175)) (node (lf 1062944631225090188) (lf 7600815246673852039192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388921925) (lf 7600896327959819272246) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317387923504) (lf 7010528436916257636364) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 810731505810817156) (lf 837761893560287267) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987412501) (lf 92364614205468) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990867) (lf 122604942229516) (lf 1990867) (lf 1990867)) (node (lf 25636585534) (lf 828759098391920660) (lf 25636585534) (lf 25636585534))) (node (node (lf 10551816850382935736334) (lf 1135014321366990912) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 94902964506261946789871642) (lf 9297933719155262193694) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8389402717) (lf 1044951123033391140) (lf 8389402717) (lf 8389402717)) (node (lf 3244331) (lf 12752191550) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 1106053) (lf 3227955) (lf 1949880) (lf 1106053)) (node (lf 999903581552427150) (lf 1135019269370642508) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 94905178124557991190806554) (lf 7600869293167915466782) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389369933) (lf 950357389050527782) (lf 8389369933) (lf 8389369933))) (node (node (lf 92919001325701) (lf 3260771) (lf 1071984265669705764) (lf 92919001325701)) (node (lf 101716168319113) (lf 6862999522521609830416) (lf 101716168319113) (lf 101716168319113)) (node (lf 105015844192414) (lf 1008898681950863400) (lf 105015844192414) (lf 105015844192414)) (node (lf 15638257863) (lf 12349145096) (lf 15638257863) (lf 15638257863))) (node (node (lf 927820697673220230) (lf 878288798956634136) (lf 1062947375842558002) (lf 927820697673220230)) (node (lf 4228259879) (lf 6715389545532692463640) (lf 4228259879) (lf 4228259879)) (node (lf 44535388872717) (lf 7600923349557583544374) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662515) (lf 9002776796880513089548) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080579607) (lf 1008898681950502947) (lf 2080579607) (lf 2080579607)) (node (lf 11363716799950764785684) (lf 837764092583575580) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 102762974726248130400632852) (lf 130851279626252) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2064608) (lf 101165002358804) (lf 2064608) (lf 2064608)))) (node (node (node (lf 872488965) (lf 3277117) (lf 129756331606096) (lf 872488965)) (node (lf 99517413531813) (lf 7084234350616960499728) (lf 99517413531813) (lf 99517413531813)) (node (lf 33539064504365) (lf 9297996769550045495326) (lf 33539064504365) (lf 33539064504365)) (node (lf 1013431976714764496) (lf 936845485086998576) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624254603) (lf 3375481) (lf 9002866883166711824422) (lf 13624254603)) (node (lf 102815948431499) (lf 837748701165731856) (lf 102815948431499) (lf 102815948431499)) (node (lf 1663171) (lf 7084387488397454164012) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 8560081958509419560968) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035389090457605750796) (lf 107213926793244) (lf 882809985133166652) (lf 10035389090457605750796)) (node (lf 401449) (lf 6863008534118911098904) (lf 401449) (lf 401449)) (node (lf 8707854109071898132676) (lf 918836584202731578) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135041812513980596) (lf 1062926485121630220) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1261021641035644936) (lf 878301994975412276) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1098979476296204436) (lf 864791188308672540) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2023647) (lf 14161182740) (lf 2023647) (lf 2023647)) (node (lf 3178761) (lf 104464611000356) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 7674611236765148987428) (lf 11074183301)) (node (lf 127005875314855) (lf 1008885487810871312) (lf 127005875314855) (lf 127005875314855)) (node (lf 95507501207548606221221916) (lf 6862963506918730334248) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1990891) (lf 116011227922492) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017453136196747268) (lf 3408255) (lf 1044928579018129450) (lf 81000834017453136196747268)) (node (lf 59927477723179) (lf 9298167898639304491024) (lf 59927477723179) (lf 59927477723179)) (node (lf 15638077637) (lf 6863008549512073887796) (lf 15638077637) (lf 15638077637)) (node (lf 7315497005) (lf 7674512144379207122956) (lf 7315497005) (lf 7315497005))) (node (node (lf 936845489248256140) (lf 756691603313459230) (lf 1099009163713740862) (lf 936845489248256140)) (node (lf 97318323159184) (lf 8265006119719660945432) (lf 97318323159184) (lf 97318323159184)) (node (lf 8781650092566125265038) (lf 1008918473160163404) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389615723) (lf 747675607495917582) (lf 8389615723) (lf 8389615723))) (node (node (lf 972878684850667656) (lf 1135014320561684532) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105015642841239) (lf 1135012667535654940) (lf 105015642841239) (lf 105015642841239)) (node (lf 761931) (lf 11811840048) (lf 761931) (lf 761931)) (node (lf 3277077) (lf 97867943788586) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7305658333200028598407) (lf 3408215) (lf 1044936279626416164) (lf 7305658333200028598407)) (node (lf 57727649128485) (lf 7084306408210998558736) (lf 57727649128485) (lf 57727649128485)) (node (lf 34638576148511) (lf 9297978760649094119464) (lf 34638576148511) (lf 34638576148511)) (node (lf 6778560549) (lf 1098994321514725456) (lf 6778560549) (lf 6778560549))) (node (node (lf 1140973579) (lf 878304191582781456) (lf 882802288551755824) (lf 1140973579)) (node (lf 95119232770189) (lf 6715326495137909162008) (lf 95119232770189) (lf 95119232770189)) (node (lf 7181279307) (lf 9298023803242437673012) (lf 7181279307) (lf 7181279307)) (node (lf 131407344877774) (lf 738667308729532428) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 46731190542357) (lf 878307491057238046) (lf 46731190542357) (lf 46731190542357)) (node (lf 6863008549520194945170) (lf 918821190502694940) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101206735) (lf 950340894631034892) (lf 15101206735) (lf 15101206735)) (node (lf 14020088513050675216444) (lf 15973122068) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10478020865789331144716) (lf 102260219076666) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 101716973658265) (lf 7600815249972386922526) (lf 101716973658265) (lf 101716973658265)) (node (lf 1826971) (lf 1949919) (lf 1826971) (lf 1826971)) (node (lf 3473695) (lf 129754184122416) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 13959299132) (lf 1597573)) (node (lf 352291) (lf 123156241842260) (lf 352291) (lf 352291)) (node (lf 102816351084699) (lf 6863008537417445982238) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980386013) (lf 1044951123167608870) (lf 16980386013) (lf 16980386013))) (node (node (lf 10268844169) (lf 3244397) (lf 7010555472807673069606) (lf 10268844169)) (node (lf 128105521225897) (lf 810727103401459728) (lf 128105521225897) (lf 128105521225897)) (node (lf 175926223028284) (lf 6862999537914772619308) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040911015) (lf 127552476479496) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 878304192119652376) (lf 1071961176864702514) (lf 1187857)) (node (lf 4228210703) (lf 7600833261072361553944) (lf 4228210703) (lf 4228210703)) (node (lf 100344237589254090412032012) (lf 8265060179407863906358) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389566579) (lf 7674638245168773726220) (lf 8389566579) (lf 8389566579))) (node (node (lf 10268893331) (lf 1134999476013858856) (lf 10268893331) (lf 10268893331)) (node (lf 99517816152213) (lf 94563637493788) (lf 99517816152213) (lf 99517816152213)) (node (lf 679959) (lf 14161133582) (lf 679959) (lf 679959)) (node (lf 16913268928) (lf 855765297222090772) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 15973810280) (lf 2483134469)) (node (lf 125906229469349) (lf 8264825971336519286800) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570860077) (lf 9298023791147809767454) (lf 68723570860077) (lf 68723570860077)) (node (lf 876611) (lf 116010826219570) (lf 876611) (lf 876611))) (node (node (lf 11476885643) (lf 3473785) (lf 7010555475006696325162) (lf 11476885643)) (node (lf 1053936882281627786) (lf 7600923328666862616592) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 97926681115943859833552900) (lf 7527136367765052981292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846266603) (lf 1062950676256882696) (lf 16846266603) (lf 16846266603))) (node (node (lf 97316511015053) (lf 102265520603164) (lf 1098982770468175932) (lf 97316511015053)) (node (lf 26941055115281) (lf 819738700702728216) (lf 26941055115281) (lf 26941055115281)) (node (lf 8707854107422429315212) (lf 1008908577555513402) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 138554908639412) (lf 8707745985290935238668) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1261056275853262856) (lf 878304193998700596) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1396149973036711958) (lf 1008906378532012060) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 2023575) (lf 116010825973780) (lf 2023575) (lf 2023575)) (node (lf 3522827) (lf 129753378816036) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1105927) (lf 3359055) (lf 828759099465662500) (lf 1105927)) (node (lf 1035927981128999074) (lf 6641539514444890226704) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1564735) (lf 8264916056523206393896) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 129756532932668) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835723) (lf 3539327) (lf 8560145027595900534826) (lf 112711552835723)) (node (lf 59926672416805) (lf 810731499300290584) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638143185) (lf 8264961099116549947444) (lf 15638143185) (lf 15638143185)) (node (lf 139104127639725) (lf 96766418878476) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3422724115) (lf 810734797835231262) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 8265060162915189489688) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 1135030259721961556) (lf 5436465229) (lf 5436465229)) (node (lf 1007675) (lf 130851413655566) (lf 1007675) (lf 1007675))) (node (node (lf 1946378251) (lf 918841538581725238) (lf 1946378251) (lf 1946378251)) (node (lf 9076653869361651925142) (lf 1135019264605519900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007699) (lf 1728696) (lf 1007699) (lf 1007699)) (node (lf 3424537) (lf 107763548586026) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541666230281) (lf 3391835) (lf 855774093315112996) (lf 22541666230281)) (node (lf 97318121824421) (lf 8264898028930557345808) (lf 97318121824421) (lf 97318121824421)) (node (lf 4228341791) (lf 837761895305265192) (lf 4228341791) (lf 4228341791)) (node (lf 15638241445) (lf 130857723125868) (lf 15638241445) (lf 15638241445))) (node (node (lf 43432789811215) (lf 918841536031588368) (lf 1098975073886765104) (lf 43432789811215)) (node (lf 130304007577765) (lf 8264852997332330070040) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772262603) (lf 927840484922605620) (lf 15772262603) (lf 15772262603)) (node (lf 16040902862) (lf 8560027917512914272268) (lf 16040902862) (lf 16040902862))) (node (node (lf 83418980840616371454885892) (lf 107212987596830) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8929061901273685835922) (lf 774711497837576220) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14027432081) (lf 950349690724188172) (lf 14027432081) (lf 14027432081)) (node (lf 16980599021) (lf 6567779561946705330196) (lf 16980599021) (lf 16980599021))) (node (node (lf 85837127663780156267462668) (lf 1135014320964337722) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 864792845495894168) (lf 6641602572536254922782) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2056395) (lf 950356289404665892) (lf 2056395) (lf 2056395)) (node (lf 3227941) (lf 11945869362) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597575) (lf 3473719) (lf 16375513148) (lf 1597575)) (node (lf 1400995) (lf 1135030264486920288) (lf 1400995) (lf 1400995)) (node (lf 1126004372998078618) (lf 819741999237611550) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826975) (lf 122606955495466) (lf 1826975) (lf 1826975))) (node (node (lf 1138699) (lf 3408241) (lf 9002812839971183280166) (lf 1138699)) (node (lf 8560118009301034123428) (lf 7084369458605781860368) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691389105) (lf 8264952087519248678956) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908841) (lf 6493992579054663139336) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854089) (lf 107212584943640) (lf 15973417020) (lf 26939175854089)) (node (lf 1360121175547887630) (lf 6715425574329711493144) (lf 1360121175547887630) (lf 1360121175547887630)) (node (lf 130305886871693) (lf 9298086854736732602422) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389566517) (lf 801717703512834060) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671546515) (lf 878307491996762156) (lf 10671546515) (lf 10671546515)) (node (lf 134702591025317) (lf 837768490630152220) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827033) (lf 116010825924622) (lf 1827033) (lf 1827033)) (node (lf 3252619) (lf 1071986463619252244) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 6494001601647080685604) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 774698303697944592) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 68723839311925) (lf 9298077834343338311710) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925349) (lf 14161477692) (lf 1925349) (lf 1925349))) (node (node (lf 15944059559947) (lf 3375485) (lf 9002803834970951778346) (lf 15944059559947)) (node (lf 26941055131685) (lf 7600977371862391160848) (lf 26941055131685) (lf 26941055131685)) (node (lf 12027736546106338197510) (lf 9298023798844391161900) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943819) (lf 6272532573176966791180) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559503) (lf 112163272884252) (lf 130855843004476) (lf 114910844559503)) (node (lf 4362477609) (lf 7527109335172172431384) (lf 4362477609) (lf 4362477609)) (node (lf 1504246261309063182) (lf 918839882737614912) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 206715971502168) (lf 93468018163726) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 101715094446217) (lf 927848737702264884) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107957927) (lf 927843783054671900) (lf 101717107957927) (lf 101717107957927)) (node (lf 729173) (lf 1062965520469164052) (lf 729173) (lf 729173)) (node (lf 3293453) (lf 96768163708966) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764852231) (lf 3539279) (lf 8560081973902582349860) (lf 4764852231)) (node (lf 1384489) (lf 7600770206279531741200) (lf 1384489) (lf 1384489)) (node (lf 4362592315) (lf 810740297540993064) (lf 4362592315) (lf 4362592315)) (node (lf 7852597349) (lf 1044951124778221630) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835717) (lf 878294295977984016) (lf 8707908131370195288106) (lf 112711552835717)) (node (lf 33538124849165) (lf 918817891967795224) (lf 33538124849165) (lf 33538124849165)) (node (lf 1044953874766020804) (lf 7600896326860307644468) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 130307497500845) (lf 107761535320076) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013723795) (lf 819741997224189982) (lf 12013723795) (lf 12013723795)) (node (lf 92487031319405306755432466) (lf 1134990677303263256) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5436465169) (lf 1004392885984198664) (lf 5436465169) (lf 5436465169)) (node (lf 16846315707) (lf 93468420816916) (lf 16846315707) (lf 16846315707))) (node (node (lf 10671579275) (lf 1008913531129298998) (lf 10671579275) (lf 10671579275)) (node (lf 106115288719541) (lf 138546787287068) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007643) (lf 14966833214) (lf 1007643) (lf 1007643)) (node (lf 3391773) (lf 134151828045866) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92918464454791) (lf 3440993) (lf 1062939679261163556) (lf 92918464454791)) (node (lf 101716705222823) (lf 6862963493724590800912) (lf 101716705222823) (lf 101716705222823)) (node (lf 516127) (lf 7600923341861002149928) (lf 516127) (lf 516127)) (node (lf 16443547845) (lf 828739306377019400) (lf 16443547845) (lf 16443547845))) (node (node (lf 113809185431691) (lf 79170474893328) (lf 8707746005082144538672) (lf 113809185431691)) (node (lf 1062946280693907620) (lf 6715371531134182948888) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15772246155) (lf 1135006070466052148) (lf 15772246155) (lf 15772246155)) (node (lf 7047094321) (lf 6494019602851450667020) (lf 7047094321) (lf 7047094321))) (node (node (lf 810731505810817156) (lf 774711505823563816) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325524299827) (lf 864783491727163420) (lf 64325524299827) (lf 64325524299827)) (node (lf 696403) (lf 1004399483322499084) (lf 696403) (lf 696403)) (node (lf 139104664527069) (lf 9002749779680795328532) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1288063580369010710) (lf 107215269298240) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 34638710399019) (lf 7527046288075924013086) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810525) (lf 122606552842276) (lf 1810525) (lf 1810525)) (node (lf 3162407) (lf 15973367858) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335443) (lf 3391803) (lf 114362363281476) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 6346364587667236257808) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738222026805) (lf 7527109338470707314718) (lf 35738222026805) (lf 35738222026805)) (node (lf 193520556802136) (lf 122607358148656) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 80396297311661228071944203) (lf 3539313) (lf 855775192826740774) (lf 80396297311661228071944203)) (node (lf 8560118009301034107016) (lf 9297978747454954586128) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115624272048) (lf 7527091331768779194412) (lf 106115624272048) (lf 106115624272048)) (node (lf 15638257833) (lf 828753600028393480) (lf 15638257833) (lf 15638257833))) (node (node (lf 44531361882121) (lf 107212987154460) (lf 936856486981271620) (lf 44531361882121)) (node (lf 4362477613) (lf 7600869289869380583448) (lf 4362477613) (lf 4362477613)) (node (lf 130306960629957) (lf 7527136375461634375738) (lf 130306960629957) (lf 130306960629957)) (node (lf 112434676543674628493180980) (lf 855760899175579660) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12282159239) (lf 107213927120940) (lf 12282159239) (lf 12282159239)) (node (lf 1098979476296319140) (lf 98961684070428) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1728711) (lf 950367283044712462) (lf 1728711) (lf 1728711)) (node (lf 3326211) (lf 96768029491236) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 6494019616045590200356) (lf 13221568645)) (node (lf 1368103) (lf 864770297587531792) (lf 1368103) (lf 1368103)) (node (lf 33538661785629) (lf 1134993975838146590) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925351) (lf 127557510299752) (lf 1925351) (lf 1925351))) (node (node (lf 42334217707533) (lf 3506557) (lf 1062950678538584106) (lf 42334217707533)) (node (lf 33538124898341) (lf 927820693713305616) (lf 33538124898341) (lf 33538124898341)) (node (lf 15503843527) (lf 927836086876094508) (lf 15503843527) (lf 15503843527)) (node (lf 1941613) (lf 6272559594774731063308) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559497) (lf 123158389325852) (lf 130857722282044) (lf 114910844559497)) (node (lf 97318390276241) (lf 9297996766251510611992) (lf 97318390276241) (lf 97318390276241)) (node (lf 131405666967695) (lf 8265069192104676802624) (lf 131405666967695) (lf 131405666967695)) (node (lf 25233784920) (lf 104463134605326) (lf 25233784920) (lf 25233784920))) (node (node (lf 828746454143238280) (lf 107214463991860) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802505339063) (lf 918839882200645660) (lf 135802505339063) (lf 135802505339063)) (node (lf 729113) (lf 14966620196) (lf 729113) (lf 729113)) (node (lf 3457297) (lf 114360350015526) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3473749) (lf 801730897652367396) (lf 11208351879)) (node (lf 26940786663433) (lf 6346436645261274316816) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362592287) (lf 7527091329569755938856) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 1062965523690389572) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828891648401546) (lf 878300893047848976) (lf 1044936280431722544) (lf 918828891648401546)) (node (lf 90673421238059478307602444) (lf 1134990677302804504) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044953874766020744) (lf 7527136372163099492404) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1067481769849749676) (lf 134149814779916) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 15944596496403) (lf 837759151492251678) (lf 15944596496403) (lf 15944596496403)) (node (lf 102816485367955) (lf 810734797835190300) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510223377) (lf 1004399483054063624) (lf 6510223377) (lf 6510223377)) (node (lf 68727732084797) (lf 9932603412) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 837756402512576650) (lf 918841538850160698) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115288719513) (lf 6715371534432717832222) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810635) (lf 15570985064) (lf 1810635) (lf 1810635)) (node (lf 3522845) (lf 104465416306736) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11342520455) (lf 3539297) (lf 1071961175925178404) (lf 11342520455)) (node (lf 128105521160359) (lf 774698306382430224) (lf 128105521160359) (lf 128105521160359)) (node (lf 105015911309471) (lf 8265060171711282511912) (lf 105015911309471) (lf 105015911309471)) (node (lf 7047274567) (lf 90169080578056) (lf 7047274567) (lf 7047274567))) (node (node (lf 113810124955787) (lf 1008885487811190800) (lf 9003074054247129382960) (lf 113810124955787)) (node (lf 1062946280693858444) (lf 756688305919426584) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928820162635) (lf 837769591886659638) (lf 59928820162635) (lf 59928820162635)) (node (lf 202317119488048) (lf 7231889365801174908940) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 98966046916740) (lf 837761894164414504) (lf 98966046916740) (lf 98966046916740)) (node (lf 33538661720085) (lf 1008898681950502940) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728659) (lf 950367282910494732) (lf 1728659) (lf 1728659)) (node (lf 25636585534) (lf 792714902304587796) (lf 25636585534) (lf 25636585534))) (node (node (lf 105014032031887) (lf 927853686511222860) (lf 105014032031887) (lf 105014032031887)) (node (lf 94905178124558541550665770) (lf 6715425577628246376478) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321693) (lf 1062965521542905892) (lf 6510321693) (lf 6510321693)) (node (lf 3260715) (lf 13154844740) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 1138821) (lf 3277107) (lf 16376070260) (lf 1138821)) (node (lf 8191210140077751713934) (lf 113262784577614) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015911276715) (lf 810734799982854174) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241755165) (lf 116010826121254) (lf 6241755165) (lf 6241755165))) (node (node (lf 10268778629) (lf 3309923) (lf 1071986464692994084) (lf 10268778629)) (node (lf 128105521160357) (lf 7084360451406527102992) (lf 128105521160357) (lf 128105521160357)) (node (lf 1581121) (lf 1134999473396285480) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 9127297032) (lf 15638257831) (lf 15638257831))) (node (node (lf 927828394321764490) (lf 774708756306296856) (lf 1098976173398392882) (lf 927828394321764490)) (node (lf 3288653839) (lf 6862963498122637312024) (lf 3288653839) (lf 3288653839)) (node (lf 59928820162573) (lf 864791189650931766) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846315699) (lf 792710504258076684) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910023) (lf 1008898686447255592) (lf 1677910023) (lf 1677910023)) (node (lf 101716973740197) (lf 864785690750451740) (lf 101716973740197) (lf 101716973740197)) (node (lf 729159) (lf 130856044822540) (lf 729159) (lf 729159)) (node (lf 2064576) (lf 936849887495585812) (lf 2064576) (lf 2064576)))) (node (node (node (lf 1409359877) (lf 3309885) (lf 15973613648) (lf 1409359877)) (node (lf 95119098552453) (lf 7526956208386795044880) (lf 95119098552453) (lf 95119098552453)) (node (lf 33539064504349) (lf 7527136360068471586846) (lf 33539064504349) (lf 33539064504349)) (node (lf 876645) (lf 1062965522348212272) (lf 876645) (lf 876645))) (node (node (lf 10403045515) (lf 3408249) (lf 8560226090190170095654) (lf 10403045515)) (node (lf 129205167038635) (lf 8264979093723850162192) (lf 129205167038635) (lf 129205167038635)) (node (lf 1613893) (lf 7527109346167288709164) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 101164197052424) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605750792) (lf 107214463729692) (lf 1044939574134423612) (lf 10035389090457605750792)) (node (lf 4362477585) (lf 7084369463003828371480) (lf 4362477585) (lf 4362477585)) (node (lf 8117504253868195217548) (lf 8265060181606887161914) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 138554908754100) (lf 130851279437836) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 10330573011789929414664) (lf 837768490630152227) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1499191) (lf 918834384642424860) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 950349691261059092) (lf 1826967) (lf 1826967)) (node (lf 3211529) (lf 107763145932836) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 8560054952304818077732) (lf 13221666949)) (node (lf 127004935774343) (lf 1134986279256293392) (lf 127004935774343) (lf 127004935774343)) (node (lf 95509714830349899919687724) (lf 7084324435803647606824) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1925315) (lf 116011630624828) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017453136398098436) (lf 3441023) (lf 1062942977796046890) (lf 81000834017453136398098436)) (node (lf 59926403964941) (lf 711652306021744664) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027366537) (lf 7084369478396991160372) (lf 14027366537) (lf 14027366537)) (node (lf 68726792233005) (lf 90169349013516) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 936845489248256136) (lf 878294296917508126) (lf 1071984268622495824) (lf 936845489248256136)) (node (lf 105564995944592) (lf 9298023787849274884120) (lf 105564995944592) (lf 105564995944592)) (node (lf 8781650092016033906830) (lf 1135019264605585484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615675) (lf 765690006005432334) (lf 8389615675) (lf 8389615675))) (node (node (lf 972878684850651272) (lf 837769597188259894) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 135802505322675) (lf 927853678659469340) (lf 135802505322675) (lf 135802505322675)) (node (lf 1007709) (lf 14161412144) (lf 1007709) (lf 1007709)) (node (lf 3293461) (lf 12349423658) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122313) (lf 3424599) (lf 1062950678135930916) (lf 1122313)) (node (lf 57727112224777) (lf 7527028265980833103888) (lf 57727112224777) (lf 57727112224777)) (node (lf 4228341815) (lf 7084387486198430908456) (lf 4228341815) (lf 4228341815)) (node (lf 15906709733) (lf 1062977069569114216) (lf 15906709733) (lf 15906709733))) (node (node (lf 43431850270731) (lf 864780748316999696) (lf 936845484885508144) (lf 43431850270731)) (node (lf 130303739125925) (lf 6862900447727854010392) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181295691) (lf 918833285667848244) (lf 7181295691) (lf 7181295691)) (node (lf 16040935654) (lf 7010501415318493364236) (lf 16040935654) (lf 16040935654))) (node (node (lf 46732801155093) (lf 927848736225869854) (lf 46732801155093) (lf 46732801155093)) (node (lf 8929061901273753084066) (lf 86867055984668) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14027448465) (lf 9395920908) (lf 14027448465) (lf 14027448465)) (node (lf 14020088513050138345532) (lf 134150351650836) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10478164980977407000588) (lf 107214866645050) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288604825) (lf 756691604454309918) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728715) (lf 16376291444) (lf 1728715) (lf 1728715)) (node (lf 3490079) (lf 15973351472) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 15570108476) (lf 1138823)) (node (lf 417827) (lf 123158389325908) (lf 417827) (lf 417827)) (node (lf 138001260109995) (lf 7084369466302363254814) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353229) (lf 1062965521677123622) (lf 16980353229) (lf 16980353229))) (node (node (lf 11342585993) (lf 3309933) (lf 7674638259462424887334) (lf 11342585993)) (node (lf 128104984289417) (lf 8264952072126085890064) (lf 128104984289417) (lf 128104984289417)) (node (lf 1441187619047702576) (lf 7084360466799689891884) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577781927) (lf 129751499767816) (lf 16577781927) (lf 16577781927))) (node (node (lf 9346855575561) (lf 918841536568459288) (lf 104465953177660) (lf 9346855575561)) (node (lf 4228177935) (lf 774702704428941336) (lf 4228177935) (lf 4228177935)) (node (lf 100344827939109294114947084) (lf 9298077847537477845046) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852679253) (lf 8707655913298387664908) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671562903) (lf 810742494416699427) (lf 10671562903) (lf 10671562903)) (node (lf 134702322573477) (lf 1008900880973791260) (lf 134702322573477) (lf 134702322573477)) (node (lf 581655) (lf 950349690858405902) (lf 581655) (lf 581655)) (node (lf 3187075) (lf 1062930883168141332) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 15973843052) (lf 4630618117)) (node (lf 99517413499013) (lf 9297843639466133225488) (lf 99517413499013) (lf 99517413499013)) (node (lf 68723570860061) (lf 7600977379558972555294) (lf 68723570860061) (lf 68723570860061)) (node (lf 942147) (lf 116010422599730) (lf 942147) (lf 942147))) (node (node (lf 13624500363) (lf 3506553) (lf 7231916403891613597738) (lf 13624500363)) (node (lf 8633913990596238000266) (lf 864770298930003984) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13758931077) (lf 7600923344060025405484) (lf 13758931077) (lf 13758931077)) (node (lf 15906726091) (lf 1098953083654209544) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059469) (lf 107214866432028) (lf 1062957271447273532) (lf 114908697059469)) (node (lf 3288703017) (lf 8264961083723387158552) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898083468) (lf 1135009369000935482) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880247) (lf 8707800028486463782924) (lf 16577880247) (lf 16577880247))) (node (node (lf 1261056275853246472) (lf 864790095440904244) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1396146124410372118) (lf 1135007169977434140) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 9076798002143725928598) (lf 116008409333780) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3178765) (lf 15973253156) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006706695) (lf 3408207) (lf 792723698397610020) (lf 1006706695)) (node (lf 1035920284480454790) (lf 6715326490739862650896) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 35738356244535) (lf 9297933724652820332584) (lf 35738356244535) (lf 35738356244535)) (node (lf 8929278100447367282850) (lf 15973638204) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743109) (lf 878285499884830736) (lf 8707718980185845383210) (lf 95117487743109)) (node (lf 33538393350157) (lf 819738698689249304) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564335753) (lf 9297978767246163886132) (lf 14564335753) (lf 14564335753)) (node (lf 130307900154029) (lf 12349177868) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 810737553727979550) (lf 10134659219) (lf 10134659219)) (node (lf 32439284441139) (lf 9298077831044803428376) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523155985) (lf 950336496316022792) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980599027) (lf 1071961174448783374) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 927848737836482614) (lf 3959660571) (lf 3959660571)) (node (lf 9076626847213796245654) (lf 113255335444508) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 679963) (lf 1728572) (lf 679963) (lf 679963)) (node (lf 3490073) (lf 114360618450986) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740061023700435124228) (lf 3318163) (lf 882795691481989156) (lf 9740061023700435124228)) (node (lf 101716168335525) (lf 9297915697060171284496) (lf 101716168335525) (lf 101716168335525)) (node (lf 4228309023) (lf 8264979106917989695528) (lf 4228309023) (lf 4228309023)) (node (lf 16443613413) (lf 130857723224172) (lf 16443613413) (lf 16443613413))) (node (node (lf 5301739535) (lf 927848735286345744) (lf 8560145030894435418160) (lf 5301739535)) (node (lf 130304007577741) (lf 9297870665461944008728) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 8265069185507607035956) (lf 13758980235) (lf 13758980235)) (node (lf 7315726417) (lf 8707601870102859120652) (lf 7315726417) (lf 7315726417))) (node (node (lf 83418980840616371656237060) (lf 1008895937332641822) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 810740295393411100) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 1004392886252634124) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980549869) (lf 828752501322055700) (lf 16980549869) (lf 16980549869))) (node (node (lf 10478164998020038557708) (lf 918841539252813888) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 864792845361676440) (lf 6715389548831227346974) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1663131) (lf 1004399484933111844) (lf 1663131) (lf 1663131)) (node (lf 3260709) (lf 104465550524466) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204363) (lf 3506487) (lf 114361960628286) (lf 1204363)) (node (lf 1466531) (lf 684626310076760080) (lf 1466531) (lf 1466531)) (node (lf 1126004372998013082) (lf 8264961087021922041886) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843297) (lf 950357389721616432) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3457393) (lf 101166210318374) (lf 1006739467)) (node (lf 8560081976655523119240) (lf 7527091316375616405520) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12953575609) (lf 9297969755648862617644) (lf 12953575609) (lf 12953575609)) (node (lf 860263) (lf 738665109706276872) (lf 860263) (lf 860263))) (node (node (lf 44531361898505) (lf 1008895936929988632) (lf 134152767569980) (lf 44531361898505)) (node (lf 1360121175145234446) (lf 6862999526919656341528) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 130306155323589) (lf 1008906378532257846) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852564565) (lf 101164465487884) (lf 7852564565) (lf 7852564565))) (node (node (lf 12282159251) (lf 918828892922937388) (lf 12282159251) (lf 12282159251)) (node (lf 134702591025301) (lf 864790088797028380) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777863) (lf 122607895691278) (lf 1777863) (lf 1777863)) (node (lf 3285391) (lf 9003074038853966594068) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 828753601907441700) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 810727101253779472) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738221912093) (lf 927828390294700062) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990885) (lf 116011228921918) (lf 1990885) (lf 1990885))) (node (node (lf 24740957888523) (lf 3391869) (lf 8707664936990316838954) (lf 24740957888523)) (node (lf 33538393350187) (lf 918813494458548240) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695943) (lf 7600977387255553949740) (lf 1695943) (lf 1695943)) (node (lf 16040943787) (lf 639588116927201292) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316510998665) (lf 113262784528412) (lf 1062977062656868412) (lf 97316510998665)) (node (lf 3288670225) (lf 7600896311467144855576) (lf 3288670225) (lf 3288670225)) (node (lf 1504246261309030414) (lf 8265060184905422045248) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 25233883240) (lf 96766553096206) (lf 25233883240) (lf 25233883240))) (node (node (lf 119307280490633) (lf 98961684070435) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107957911) (lf 102260219002908) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385241) (lf 130856044888084) (lf 5973385241) (lf 5973385241)) (node (lf 3326221) (lf 12349390886) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 8707655926492527198244) (lf 9597689991)) (node (lf 26940786663461) (lf 711647911599128592) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362592311) (lf 8264952085320225423400) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 130856045232190) (lf 7047258181) (lf 7047258181))) (node (node (lf 774698310208405636) (lf 774708755769425936) (lf 1071986465095647274) (lf 774698310208405636)) (node (lf 59927477723173) (lf 927825091356753944) (lf 59927477723173) (lf 59927477723173)) (node (lf 972891882010476680) (lf 837768492375031860) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 139104127393965) (lf 114358605185036) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013756563) (lf 819744752982736926) (lf 12013756563) (lf 12013756563)) (node (lf 102816619602099) (lf 9298167903037351002136) (lf 102816619602099) (lf 102816619602099)) (node (lf 6510223437) (lf 950350789967396872) (lf 6510223437) (lf 6510223437)) (node (lf 16846250171) (lf 96766955749396) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550660251) (lf 1135014320695902262) (lf 12550660251) (lf 12550660251)) (node (lf 101717107974313) (lf 1135030259721961500) (lf 101717107974313) (lf 101717107974313)) (node (lf 12765696388744587329562) (lf 14161576004) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3440925) (lf 97868346441776) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9731907719) (lf 3473761) (lf 130852890050596) (lf 9731907719)) (node (lf 97318121824393) (lf 7084324422609508073488) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691405495) (lf 8265006128515753967656) (lf 106115691405495) (lf 106115691405495)) (node (lf 16443547813) (lf 630578718649188360) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365063) (lf 107212048072720) (lf 8560226095687728234544) (lf 87420906365063)) (node (lf 8707655931444491223180) (lf 6862945483724127797272) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8634004080183119200394) (lf 9298167918430513791028) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 202317388120144) (lf 828755799320117260) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 83572884127876) (lf 819747494782369827) (lf 83572884127876) (lf 83572884127876)) (node (lf 29140480991253) (lf 918826688060915740) (lf 29140480991253) (lf 29140480991253)) (node (lf 679955) (lf 116010825908236) (lf 679955) (lf 679955)) (node (lf 1139548161054703836) (lf 6494019607249497178132) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1288063580369010702) (lf 1008913531800387648) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 33539064487979) (lf 774706002963824670) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321749) (lf 950363985986175012) (lf 6510321749) (lf 6510321749)) (node (lf 3457321) (lf 134152364916786) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597587) (lf 3522875) (lf 129755526299716) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 6641512492847125954576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222026797) (lf 7600896314765679738910) (lf 35738222026797) (lf 35738222026797)) (node (lf 193520556802128) (lf 950363986791481392) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 9597722763) (lf 3277173) (lf 130853024268326) (lf 9597722763)) (node (lf 1400875) (lf 7084387473004291375120) (lf 1400875) (lf 1400875)) (node (lf 565315) (lf 819749695819005996) (lf 565315) (lf 565315)) (node (lf 15638241449) (lf 8560036922513145774088) (lf 15638241449) (lf 15638241449))) (node (node (lf 44533509398541) (lf 92369915805724) (lf 130855843856464) (lf 44533509398541)) (node (lf 401453) (lf 810731501447970840) (lf 401453) (lf 401453)) (node (lf 121509793800333) (lf 7600923351756606799930) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104664576181) (lf 882782497342455820) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6715326495144419672198) (lf 1008913530458210348) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098979476296319124) (lf 1008905279020367900) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2023635) (lf 1044951121556996110) (lf 2023635) (lf 2023635)) (node (lf 3350935) (lf 97867541135396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 828755800930730020) (lf 10000375941)) (node (lf 3691323431) (lf 918813493921284112) (lf 3691323431) (lf 3691323431)) (node (lf 68723570810925) (lf 9298167906335885885470) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990887) (lf 129756533555308) (lf 1990887) (lf 1990887))) (node (node (lf 42334217805837) (lf 3539325) (lf 855777391849996330) (lf 42334217805837)) (node (lf 24741897609229) (lf 9298086833846011674640) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893165191) (lf 8265069181109560524844) (lf 13893165191) (lf 13893165191)) (node (lf 8389501035) (lf 6493920523659648335884) (lf 8389501035) (lf 8389501035))) (node (node (lf 792713258540826760) (lf 138551552344092) (lf 1099008059235991612) (lf 792713258540826760)) (node (lf 106114751766673) (lf 7527136356769936703512) (lf 106114751766673) (lf 106114751766673)) (node (lf 131405532717199) (lf 1008911876090396736) (lf 131405532717199) (lf 131405532717199)) (node (lf 206715971502168) (lf 114358739402766) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 972861642219094152) (lf 1008905283517022260) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107859607) (lf 927847081589604380) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843417) (lf 14161330214) (lf 1843417) (lf 1843417)) (node (lf 3490065) (lf 129753513033766) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3490133) (lf 9002812838871671652388) (lf 13355835527)) (node (lf 57727649128487) (lf 6641584550441164013584) (lf 57727649128487) (lf 57727649128487)) (node (lf 532543) (lf 7600878305864728363048) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 1098994320709419076) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828891447050372) (lf 819744752043212816) (lf 130854233178160) (lf 918828891447050372)) (node (lf 97318390292645) (lf 6198817661073102192664) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044953874766004360) (lf 7600923348458071916596) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1135037413930401964) (lf 6272631652368769122316) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 46731190509587) (lf 837756396606275614) (lf 46731190509587) (lf 46731190509587)) (node (lf 133603213615283) (lf 819741997224149020) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448525) (lf 116010825875464) (lf 14027448525) (lf 14027448525)) (node (lf 68727329366077) (lf 104463537258516) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15944730714125) (lf 927848738104918074) (lf 15944730714125) (lf 15944730714125)) (node (lf 101717107875993) (lf 6862945487022662680606) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056413) (lf 15838576723) (lf 2056413) (lf 2056413)) (node (lf 3359007) (lf 107763951239216) (lf 3359007) (lf 3359007)))) (node (node (node (lf 84122371432581) (lf 3162467) (lf 8560226089090658467876) (lf 84122371432581)) (node (lf 101716705222821) (lf 8264916043329066860560) (lf 101716705222821) (lf 101716705222821)) (node (lf 105565935583414) (lf 9298077839840896450600) (lf 105565935583414) (lf 105565935583414)) (node (lf 7047274535) (lf 91268592222216) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124955783) (lf 1008913528579162128) (lf 101167015624754) (lf 113810124955783)) (node (lf 3288686631) (lf 8264898033328603856920) (lf 3288686631) (lf 3288686631)) (node (lf 59928551710789) (lf 8264979114614571089974) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657384043480219696) (lf 8560054939110678544396) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 98966248267908) (lf 878304193193394216) (lf 98966248267908) (lf 98966248267908)) (node (lf 64325524299813) (lf 1134999473395925020) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135043605) (lf 950373879980359692) (lf 64327135043605) (lf 64327135043605)) (node (lf 3129406) (lf 8707655917696434176020) (lf 3129406) (lf 3129406))) (node (node (lf 999886538786652302) (lf 112161125466188) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 94905178124558541550665754) (lf 6862999530218191224862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820749) (lf 130856045019172) (lf 6241820749) (lf 6241820749)) (node (lf 3391789) (lf 13960151120) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p35994 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc9c967c491255a20aa966c45b259716e42fe92af0c394b263c18c4f0c121d0c9658c4508ce10bc3bd88c1118622d49648764a5971e0c62787432562063c57884710ef6230446188a522ba4b263898c4a88270d3c20952c78c1a466292bc77f1182230c45a91990bea18346258c4f0e26495a962c4750ef94b0e07d917ca58315ec2f952bf814a00826f2c6eb1bc94af63a19250a577059462552b982c611040f452658cda08d2908c1cb0e8610bc23681e924224992958c61525614ade30a847b256e015c10252b78c2a11ec937920d256b074c01052b38e864a4694891568b4b16942d692b188f24582957c871255b230c460877ea55717f492452a98e9a4a9a93cc82b105e230c43d87df10f249e40fa52a788aa49a2952d249030a21f40fa87e990661fa2951c60b0ade1892950c47d22c14a7e238877aa53b0eb494dc8ab10254a662fe85bb24924a5e0d4929590ea4a4e45587cca52345ac928528f8b921872922c45b248a495290cd219118149c693887dea51b005c06f528b81f6150a944c56309d6149a943c6670db54a161a18fd8a50721ec43c528182a60d9293fc1cf084207a293ed2230f9548560e58185242a07d28b8d171035149ee07581f8a4f3162430e527782ca1f5e2ba87d6a4eb0d5c208527386ae1052938c8c310e149be30a847b24db066c100526b8c3a49a6438926791864996460877aa4c7075407981fea45716dc2ba922a903320cc40c526190f221ec417525fa45a216292ec87124b7230c460525986ae0f3292bc43b242d495622d877aa4a7075c30a9161082a06540cd8368a4a311cc3bd524f88ea07d2926c47d03364582925c45f091949262dd861ca48f1dec922c8c1118620ac24652438e8e062c1a7846507fe207445c87e103e9490625b84dca47f22e445b523d9176216c2c2523b90e6456291cc85f10f622f43b252378d823b6242dc8ab10b548d62ba85b30b0a46248ac52338e86485c918c77b245f22dc916c8b9118948ae2c281a910b222e43e547d78b0a216c45587d703d1214e3b2861d10a622da914c1930381489e43d87e6a44b46040f4522391721f52910c067024d487e39c921d90f221ec457521b8fbe4866461882aa42f1d0c3b2521583d2484e3ef921191861f4a907c18f22c113d60ed84f50be548360ea8200843f00d410f520b8d221a3c2d752098d6e1b9a8e7c2130d22473a903c8af240b21ec3e752038fa21faa900c6670d4147fe33486a0a393199c36e51bf8d0e4722070c68d0dcd037606e800701c11fb68df87ec8a5f1a3435b852f04a547f635882aaa3f7199c8fcc68704f21a828fbc6ab05f547d63438279237147ce080805b0b5d47c63f78447104b224441251ef81520ab28f6c68509ad20ee437883aa3d7199c44451e98c6e191436e51e781be479628a85230be5478e0a9803f02e9478635386c8a3bf12ec01051dd8c7e18dc35051db893e15fc25551d9842e18f4322825300220db28ebc217001e005c129863f06d947560a9817ca3a7025c08880c0a3a3011c0be51cf80c609428c7c047231d473635586daa397076c0ec8020a393017412951c7918622928e2c6450dcd470e0ec84148f231e4400151c18ce61b6a8dfc8a310452236451888c8963128429084b09007147428985f28fa322c440147a3835a1e8c3e848a18bda14aa3cdc71d02da1e6c45051bd8c62222c458887ea377128425844ad893e12b438e8839113f224444f51b980ba093a8dbc24b049a003c31e82b08feb22c43fa51b58422012433c823891131a04350479f8c621e7c44446af8db21ab635686af0be546ce32780210492193c0108731033a0f423dac26d042246c411b86330c6a1ed28d8c005000e093c31e82ac900f1a1c35047c78d620ab21a9c14d06a51e5e3cb88068f371e6c3e347f991621fe23dac24f0a5f003c15645298a5e177429447af90de1ed23c7c02b03c6128404c820d07ee0a8c3fc878f0f5e031427c84b0a35f1ec48d6c8a3106d46ae10880490cf208da8d4c8a30fd9469e32f80310445220e35d80af055d1e563ca88830c611b8e35b82ac8dbf1b7c31a86e2a34b1ee48d1c8c30fbd04262c887e31156219a083c107001e04228d0c705071e1ca28cfc7050cd21c8a8cec0a90d620ac28cdc73d092222a4455882ca33318442df85710c493a6612f82571d31465e308856109d6150a2a2c6130a89465605182e101ad1ba635b86e8a3271ae415651918eae1d543275169a2d2081c26fc1d50041136626f859709b1463e250867509611ad635a86b30be546362e181c2a317170c0e2518990e6461e45c8858a30b216c45587d6a30717f40f3861b23031f54429c8b910e51436271850c8f431e84429517f8d021b9a8bec613096e13ac2af8542a2f718442b28545896e15128bcc4b70c2215942a151778c1a30f28bac7530eed1bb635b82b08dd71bb431e86eaa2e706b48b8c7df11861f228b7c1d10e9a07dc8b6c77b22d71f9c43d88ca8827073c21383fe838f071c2cd81bc8823104c2f88410a2d306540e98206a2cf1b2c368864ea2cb02ec09251638396456a366c6cd0da6193a8b0c1d70401457e1a783aca2bb16f439c515b88b2455a8acc5b30bee18728abc18b03e945562ae91538b7618828a8c5f90ab218662dd8618814b028405285f2a29f054c1b4514d8412087a8a5c03f01b1) (ReplayFast.packedGroup 6 0x230c3e49324a67f183430885c1241e18942268549267b0c9499dc69b26731bf43bf9337a4b6224a99ac5d50b8e07a2999c58907614cc62ba85b502d61c643018584a65f02ec2a78124a65b010c06b48979132225a995c18925314ca62dc92d510f321e443d88af264f1a6c39e53258352059465853239056124296fc5b725bd3aa60c7861503fe07140e080f31d514c76238823f20c70c8c8464ea982e24bca3e6c1bd0f9a4c74754845f17f24b5443c887b105e4c6a754c75303ae105410b834d14ba117c0de932107da3aa46508b110b7a06241d6880f118620ac45287c909221cf413481ac9d5316e496a887910f620bc45784910e7a09a412f82651d524264831805904a200ec3198236a6431854907531f847e0ec298ec44d037a4ab498e5261a4c24b5298ec82b26370c8424853199192200644c88008f9b1d4c6598bf30b72075c98d8b09255621c443c88752632230c43d88ab082a203c45787cd069a1cf498e8a5d19354c760c483af04c206b298dc6150bfa16e430e920f263321c446188c1089a1dfa98bc747262522de0b281e887970f2c45b52b98c12058c95c927d03514c563a6931388da3112627c5bd189d4c4697a8738a617230c460930a988715d40b28c42a61f18540cd81d7040d4c36220871510a54c2e235877aa613073c213816303d14c1e2d585a907994c1605d81e6a60703b497ec7790ba214d297cc4eb0be54bde2dc91590e32487a977c5fb0e8649aa974c7df118207d4903c5d50ef5313e0d492070e71312e3e981ea97b31d9445b88b925d12db60b586030e321f5a578c42f08d640220dec1bd16d90f2e45c88a6837b06f462543c9879216b41e541bd837a2bc49778c4f0fcf18240b292f6837b4bbc62786090fce06f45ec81930b820f740e0815b25ee312a3edc7db10f622f297bc7430aea16d438992f6a5df06f43c18bd8a597180c0b28185245531363a3871508521d92622d16d03e92f665b68c4d17b2311495dc5b90bfa4a8630e927790e2493646188c1248f1d343bc521b8bbe178420a4c478aea310e389858497b31f9c52e8bd908ea4b2c6264a5d8c2a4932246c42309191f5630485bd0e2649da228c455248d06f66238c4315e206f45b687d517b2072c0c2845114ba118419c8c4983ea486c24847d5988e06f43088b6d0fce066c3ea4c43988606f430892bb0b821894623919914ba0d2c19c8a5d17b203ac79b8fe70a7a041a621c1bd0c221f9c0c98b6d188e1f569508c4508421f5452e84550e9a0ce4620c77b12eb486424747d5837a114695d9198837b2db46238c4d25aa21c443c88c310f61f7c41781bd15e211445ec81cb030a11740fa44518fce18540cd92a1188a108422841bd96da313462392d510f221ec417887311721f5443888c30fbe17f495d87e712ea064c9778bd903964c0c97e8a5d1892310c0de92f918824c140f59301188a114c0fb8111091d4c163f3897508423114980d30106ae00ec1cd52f988663fe2621d2d510f221ec41787e707b231042198c4298934b5443988b910b21f542fe85b90fce25d40ad927f03d2079c622843301761d4c6208c4907b205cc1ab8c4b0aea4be42c2530396da311c627843b189a4bbc5ec930325a94bf60e58c4725fa4c12980c357073e4c041cd5305a5aa4c0c3f3819312ea10842198c4518820f641ab81bd073e0e6c03f93018e4208da97ecc470bfa056c97e52f98e161ddc1ce86d1046d4bbe5b68c470c2a1f9c0c992a1188a108496a887910f620bc30a87e703264a84622845188a2123295dc5f5188e1f9c5b692bb25de18345ec8c4b189e072c2da871308761f5c93b815b02d62bc462081930b820f640e052bb96da311c62685b925aa21d445587cd25764c045b68c4d188e4b5443988b90faa1f9c0c992f917b2072c9828a5d16da17d43f3860f189202ec0f581e7084210cc3b8815b188a31041ab83d9073d4c065b68c4d188e4b5443a88ab0f9a16e498092bb95e24c1c95d526d8bc2176493653078302061497c8bd8a6032db46269301188d4c165b68c47189e10ec62692d50fce064c97c8bd9260721e443d882f08ba1232980d2d50fce064c97c8bd9039617d462592fd02b605ac62083d925ff170c0e052fd8fce064c96a887311721f540f4843318820f6497dc08d23154be62ec87e725424aa462252f78b0a216445c88c50ef14bd68c388a6a5e701fc0398020a5e31c6439c52ef8fce066c30a85e10bea183493782011896313c623844d08761c4c91948538b7217ec429481190224bb645c881ca5d7230c40752e9914e1ce28e3c739238e203a973d25b1149218e46188630b214b964108448a4c3498424852e38baa4942418c83310614b8646488519132214292bc1650e2648aa621c33909251f9e62192570fce2f6296fc16503511f9e5b681cb0fce311c96f8c4d0f06313c959c47325654b7e5b692dd839616e42fe861d25b721c496cc8c30fbe4b5e2379156a59b02ec76c516387c6071a3f3d16308b21f7c3f388c310f620ac46592cca5ab16e4968c5fd0c394b369669255092231343a18c4f258e0ce452e52c98e9a119c935525796da310c92b92d125923132969c8c311824a7a95dd2bb03514b462dc85fd0c3a21c4461880f118211c43bd87410e9a31140eb92b108f2060420a834d0759495e6218c4708b64b34626925714ba)) (q (ReplayFast.packedGroup 6 0x22062dc92c890ff11b48b7487b87024e7210fc665043d21be10a91b690db08548fe452f842a14ba1a9c25d1d31083e107835290d708548d848338412469a1aac20f06a90a8e10682a28953127c25444ab893e12aa111c209044516162ba85848b0315d42c042218412088210ec20904390276419809c903f20cc40f480d90662032420c87b10811efe43d87be8f27228c3c94865916621923c8c8b30f21212644c88488f7b22643de47f791321fda2c8c8ab0b21211e45588a8908722e4421483d9172211a3ffc8b90ffd175e46185d69037230c40d4829905220f23d6c86f0f591ea643787a88f8b22443e24869916221a225ac8b1096918c6442863090d321fc3184867910e18c2432c8810c61175e43585d6908721b42eb459190ce1642420c8690b2120fe4328590896b20fc25a47ad908612d23cec841096902763d6809c80071e7400147938f26000a989c74d03a24c4a120c20b04814ee620382ab0c8a0aa400b836aa76f063c10052a38c224a8a9bbc5c326ed483630a920ca503085c94051bf842646fa8f7c21523dd46e610991b8a33b08548ce51a18cee46828c9c21523251bb610a86ec8477084411d4239842208e2384c57b0e1105662be8158846b084411a4237842208da119c21104650946109825084a7084c12942a9842a0aa2312c6110c49093e109824e849b084c126424b8426092a27bc4a509ed4ed6050914a8a87184c2a142b1842a0ac2155c21505550abe10a82ae855b085415645418c2615022a3c6130a8d0dae10b836a86db085c1b64369842e0da21b2c21706c90d9e10b8366a29f085c8a742058c2a08120ffc61503fd458630a91608403185410042038c2a080a9c6c5bf27194c3e23e930ea3eb084c8fa4883842a220a3dac2df0f69081e30a8206a7670d6c32753b1896e159c26e534d8aa24d349ae53af831216ec0d692950c311e8e2dd87a322b14eb6275852a8f471e8c43e53aba5ce1ce29d4c03701254e9e2b684d6a74b19a4391863f0d414e8e0c483b0a743184c25b85aea73f11c4977539d87064182931c61524c54e6e23e819b07994e6627080b30a554e5e2bf8e2aa47b1c6c91e538d8c224e32446c3370df920de4468836a72b18240e7842f03d14e4e0e592b2909721ec425523d8aea1824220923ca723217c45e523d8eca05ac91e52f5a5ea1cea9c7c0f301ee0082621c5bd0c12310a9c6c60b0ad618929c5c1cb25ad4e262d584dca70f10bc3a38852a62f061498b538588ea31129c1d30103591f1e3e38786a703182c2b08524a41f18449074bd98e861824220871517b14d1e4538734a68b06140fa52658c06059493f519b842249923e3d3470f8e06f48cd9344a6fb48642484c418e9a1154620534588a22c1c19a869b2689466e9a384512335310619a8c40a3374df49a387c7037a32ac19a869b0c1a46641a5919b191a10cc7ed519b995216d48cd845b19320f647ec537f8ea21d3c327537da65206f29bdc5e10be21dda9bcd29503491f7641987dc8f9f21ec3e781a4a6ef063c04681be88a31d342108450a4cf1cf493388a4a54f1d34953861c900b228c4025375a43a1cf2460c7c9118623049b9c74d08ce1dea916c413248e2076916881ca6e317f43a681cf08da49ae935936f8b123112209c74d08ce104a9b6c0bb1dad4d1e3e38ca5037a4d1c584936b8b7a4da634d930aa6cf0c9486e530b8e9a1cf498588a4a68f1f1c65281cf037a4d1c5f9869b0e9a11b43bd88c11186229462285890e794d962dc874d08da49aa945c615096e159c945534d81f632ba9a4c323047e3ed29a3c6150f8e32940de93470c1a1a6c2e086250a92466453b8337248e230446188930df94d1e95d8cb2a683034401045838aea160a991c0bb03d54ba6301885982ca48aa3e3c7c710b206f423083352682162497488c326454d060de8461066a4d02409c7e31156204c98f48598f8e06f442c8b090d3616f49a493018f9e21ec457873ca49f21343dc485990b216d46584859837a1f1c3c585c10d36264c30681cb0ea64d9464d8193249e323c1ec8357268e1c2c39a8cb1114e15d430188b910b216140ad930103854d1e3bb839d073e01149a6524f837a1a6c927873ca60b181c982524f914e22e442c934719611f7e46187df249d4d1e3019346a6cb1a6c96b87df1186229439e47d78c061f5a9b1c16b0fad4d860228176a6bf05ac0f4535d8aae1544656917d195d4d6e1bd837503d11e66001886f0f314d662fe81cb25491b8e10a86e2a6af06140d4535584ae3f629a9c1db09de17ca9a8c06d035929ce53980bb19394d3e19286fca69b19cc11b534b8aea056c2c25349830a4c929a3c57502d61c642c252858b8602340a48147013e037c021803f09ae1f362d581be8f8f1f343e38bf3037a0cd434d928515c24d162de845f23354a163e687c7037a2fcc19a860d0b8246641a58a4b0c2218942b58bf501ba02ec766485f90f6217a3e0c8330f812136461884c901f1a0437247c78f8e4a1440753438ea649ca9a0c69b23354a1652e83ed25094cee01b80d6a50b06f419092848f8f203c3068611037a17049078625089a1524190933a835f08543e341a5835e16240d2480f901e06f299fc471263d203e407933f161216f43089327115e21ec3e7932503024582407d33f161216f4226847d1936062411f83b1101e) (q (ReplayFast.packedGroup 6 0x14daa4bc7130e7152563438252a36f06140e591b6a6c711d49b15493a716489c46584730efd52460b19298a91f010406b548d86561bf2a45c0a90041522603e8020a90f11ac97740698f3e01a400154858d2e1bda3abc47b0ead520e4348834a3831ac48e05481a3024aaaa3fd3ef0a6d51f605182aca8f74f8c4385479a5d61f22a3bc03d237551d625285f2a8e7019c26c54718cee1c8a8d8d1b128df48748ac546d90fa51ae3e08126a4f711d493d54698bee186aa33c1850e8645b2a32d24717e1518e19580eb024d4a7e3a1929ea8c31a04334864ea8bf11bc93d545d88ca074443891a322ad516e35d82aca8b31aeca2bc0af055949662cd859908ee4962a2ac46903ed514640b929b244e231c971541183ae4d0a9fdc47107594fae1ab9343073e0e740a89360a7cf010411d469f8d3a1a7c32753af8cde32d6355864e9963219c41d84a8995f01b439f88af240a06b2656d1af0951329607694110a69323e43a929310e24bac0c481a9035a056c033839f05360d3411e83ae97e707449fd4b8780da1e8a53bc06d275d1fce41487f290b7075407e81fe8f8f113410241f5839607d20d1ccb10f165144656885b0c1a16d45c393e7191e056c3e38cb1034617fc65a83e517e6072c0d1878b0b82189404891990aca071453b8caf030202ec0768ca4a7cf32c45c385b528aa323e9888c8ea787062c9e14cb58f8e068c0c7878b0b8221761f280910389216e65a9451195a32c4a2b815b170e217464785b508821c6c2ff858510b622ec360876890bb32c4a288cb528ae2e1c3e3815b0f16068c0b983e510ba32bc2e08565012212dc26b93e709b9217665684e327d616d442e53eb8a9a32b242ec5ff03461e2c2e08091231616ac36087130b0a21748c38849114e142c9f58734a8af32d46589455191e2e1c220816b1eb9212e42588caa8ab068c5c387c728a70f9404881c68baf1d1c2eb5451a71a1e2aa27c727289b1c6c0b584411f25210642088aea89703ac0fb481f87fe207c45f5449a3021872a23c8af288b4a0c30e5443813e035aa20c8470e7150fe803837f1f4150f625b8540a877064c0e2473f8d361cfa9e6d223247e4f32a1cc5d10a1d50de4238734a86b4a0c30f54338b5a0702a18c0f9004150be02e8252a85b03ec0a3542ba7e21ddaa14d2710c35509e04581c6a37b46f4364542581160712a11c3630e11508633c91baa33f0e6c8cf83a4a83f16b40e2541d90a221daa0dc18f038950662a59168a5eb4bd42c25417845600820a1c56d09ae050c25780cb0041505623281d122ad504e29b85350b1e50462e981f2a81f135ca06c4a70b05502e92d93d8a8131aac36e41a3970e1e2c3c3860d034629dc9c685bf195a037431280bb280f1594a02c6eb1db5500e91181e6a8030cac37d53ff83124b7a9fad3f50efd4ff6076887ea7f711b49a253f98e0e453a9fbd3910ec14fd6071844d04054fce29992e10ef14fc62f6852ca78707449e153ef90a21f929f6c51b01b54d2e385934aa7d7129c34a84daa65b149404f932ca7d30cac78653e78d3e46ea9f2c03f01ad4c46998871926210d6e397835b0e114f8e8d1925b25c74b8c96b53e18e32059c62753df918a48fc90853dd8b7a2f623abc1d706ae4c3c20a84110eae47ba9edc8510a694f663a18778a2db03ac23a916d03f14f5e92892e722b920fe2ba84dd09b212cc253883f230e16029ead30111554f160eb8206a77f005c0ba53bb8c7e1c8a9aec19727894d3605486e2a56b1af437d4cb38e9a1df2584c6b50a7e13da458c4b70a8522ae0c481ac834732cc9638cb51966068c2a48cb1256a32b44588b090dbe15343608caf0b7e023c25b93b109ae1a7c5c391bb02ca011c7b1419d833a22aa95ad38d19654a5e23a9358a2df06140e581f299672c2465985bb03464d749a680e317e606145c391538bfa18740e58871234607ca652c1e71937484c0f949958bee1c649dd4993847a0a5a396d2e10ef9068e0d185710e591e863d0889a8c3305440ff41a3961232cc8a9887124b6068c0c4818519362fcc52e92471949068e0d18b091966454c2dd929683471cb44588b09132626540d1806700ea020409992b5196616ec8b741a391622c245c38163191e18640d18189277e3a1230cccb3161218645c353d3832a00829e8c7430ef54ad60c0818517e6498c95a81fea79f07fc0eb847ea79b4cd43b253cb8d821bea9e2c35902b14f0627585408e5b4f149e08fff1ec24b1c6588cb50e2640a41cb87278e5a18dc39353c98e2618049e3d3110b094f166588b0902ca2e1a9e1c74d08ca31129e0ccb119662c245c381650bee2c242dd88b11ffe186c4398875230e4a4c2c281a90e32062464793bf87ae326a9dec5f70e264eee30d91890b094e760ca8158a64b1a3412946198c3221d494985bd26494e163cc8866a6c74d1498bd22711961dfa3efc18525be072c3ef87c8a56f211c91ac5bd0e7948463048747085e1d928fec0a301bd46de3a19384a3631c4c8ae516fa2de06b28d3c0490cf208ea8b7d29310ea18828b4c4e30a653a661c68273079d18662fe861891870d5c1e447a78f4e030a45cc4710efd22ce3a192c48f4f1e4c3d847918f221e9a458c7c7170d22ae0cb80209153180c9b148a383364ada44cc609242112b633084ac912318548b4488783a24c5a442c5f72469) (ReplayFast.packedGroup 6 0x3334a8384972a1d26e68ae921d2555264e1f083db070a48ac6658993180e11cc9ac8b9c93270f8491583850936125c1ed8ccb031226e44de85bb29da2e742fe92ab110221c443a8cd725d6211c949875303ae4ac420a84170e7a06b4101859b0b5606641a680a90d2a019c26d8021075e01244c9522b870a0f841ed922b172653bc5fe94992556060443892b1249a3312a77c185293148ae1c283e124554b8e25f80f90a8548ae0c494990bee22048ac887123464bac92d92e3172a2d743a981d708f210541a693fa870b48ac97b8384a2e319143944385892e0e127accf592a120ddc1b98fa29eb33d647f6837d1f3d0e161ed94ef07ce4a7ca6f922b070a2eac56c818922e251045db875303ae10541a693fb102e4a6c94188c70c3a52e62e38778a8834dcc40c94b8a2e30e141ed83e7253e53bc5d58ad929be2d9ca9e8bb70ea606242399451075a0d3420a81c925ae45c43f1837b288153be1f3929f29be48aca7787150bf6543690f861ca9df0e145ea54ed83a6065410053e186ea0eb23f9c7f309514e760e9939ca48707442149242a78f11940c5950503a2205c91381faa62311e410152d9832a4ac2929c73907961da2915c385253e0f9c56d8385253e0f6c5e993e103122eb21c2d253070a4a7c1f383e107b6537c0e5922b26222d4c99892d910ad4c460e5953ea4572cbc68b94ef030a058c9155253a4a60e142fe83e7253e537c0e583db0c3a21c443991a3230e4cc496b8b2ca4a70e145ecc18529210e1694f950707ce0f6ca6f849709364f1c9888aeb07b60f841f39507253e125c98894ed122a244c59694df070a2f6495881d70ea606640ca820324a6105420b863f0c8a1c14054802124120ab42388227228a0e0c83e54edaa1a2cb2988d4df26214f1e0b194ed0e32180c9e354ed82c62034a7692990302062460a92b119f953b60b18d1703123d7c7ae8f570352313c3e4837525d60c141d7480d82c6109c7ae4385870a55245964385a9be1c64998816b2a822184a76880d0709202e998816b084e0d3c4055549a45a2ce2aa3c53d0ae5551601b80d8aa87138c29a5541a9b62cba5eccbd916a954fe0b1846f22e154f6a82950b282954ee3a98414aa73156ca9bc0eb06560492a95c1d906d148ae301922a8e0f1c1c1b453d383324f4aa94c0bb1d714a7ea959529253e0f9c1f095370f061c9ca5b8b5508824052a9bd52b253e54d638c86032a6705aca98c5b5278d54ae1f39529253e2b6438c85b50e72229492d878327b22b72a94d29f2a5254aaa97c189030a2d7aa95c7832a561c640b385bd278e4f242ff952da71a2f32a95c5bd17aa1c54a8c5529a53e54a424b878307b6058ca8393dd2a1a3462420c8410e7954a694f9527a662461c453871922b90e161a78427070954962da92f4aa47180c0c48858aa43072c9a2551f8d821d9aa88c6c10e8e1d9a94fd50707ce0f841ed849709361e0ca888ccb173a2c7c67a86090b7a1d0c94f8cd7085e119c9b990e3118a231c91f88470ece1bc439e529f87c2541c3c1951119ea1d0c1ed8ccb07ce2c7c0c485bd173a182494f88c5118e232c41e923f108e4a4c913873d0d2a4e342df8ce70d821d9ca8e81a92716078c60392b10b56136c26e84a70a921442a8ec5bd00ce22aaa88c78307ce0f841ed951117262c543f38cceaa2316d43c184972a22546e38995198e86545e39c9515914a544e92d8778aa230f841f38b231742543e0b2950d88e23d7aa82c18b2a09542e9138816a8ff51fc0fd55099eba0dc47a8550787ce0f840bc48538e2a1d1c2148852aa0b11948af5171831645c48ab5239a4721612405c80b0709540e8d487b0aa031b1c3b3519d85e6467417e54ff8e2a1c4c67954f9a9f25404a7f90ab05aa3bd2a80c2b505960b2477c54ff857a0afc78354f9a9f2413c77082c3207953e6a7c8edf059e4102a7ec2b5059a0b2486354fb857a0b0487454f985720adc77250b5a1da3c4c16190b4a9ef0114a7ac677047553ce238847508d63032a78c5f7110153be68b87191999537e2dc94dea9db2ceca6d8b38a9d706148b89344a9d3011c8dd52e7a5ce1cf2a59d4b30e79539e94d88c726e553962e3861ca9c71dfca70d25d0c35537e2da85bd16a5530e26684c10b5d1a1634286830b5d53062fb8584a8e720f428747ed8fda112a7fbd4c11fed06aea3981aaa4d349a430d54c1a9820dd4a6154dd8ce60bc411d54db8bee4f1aa62c18903513fde80a94c51fed536668c84731879535e24b9008a9ab16d4a69c7190bfe4f1aa68d391242d533e38c8a90a99b1c549d5c74327561deaa65c7392993487430d5193882a464c20854c7800e0ab2a62c3711f61530e1bf8f9ea9833fb41bc8fa2a97f0ba40d754bd8b92171c62254bb86760bf240cc81911994f262da93c89017217c40554b988ce457aa5bc7190e2a2d52a5ad15d29674b9c9b954b18e26333aa57c44108522eda94ed29d118d20460c4834f08ce104c40883aca95b4eac9b954ab839e182421781eaa9533ac473c811b1e6d529e2ae861ea94b16e48c154a38bfa16e4a2454a181220f7ca4fc193231551dea3b84d4a4631d0c23692312421527623b83572435517e0c5945ea62b06140e59314a4774d945835189a3124cc20d2c06d034905fe911923a82f305fc0048178a937156405d9182a933059494c541da83a)))) (q (q (ReplayFast.packedGroup 6 0x372415a8dc2ab8319b4addc041046d37d6343824c9bdf1c041aa4d6f9bde35d46bd82c91add37beadd8def059e37d2adfc265059606f2adec00f055956ee16582d51c3956e634383bb049956de33682892b6b00ec11b55b380de1ea43f855038c7a1b729c1cbab08ce2eda701d503044537ae0c293829abb1a34126444b88960304413c7af104d356602e824a9aab35547018d5d04b237ba6aacd5904ae09746aa4d599ab2098c6f552738bca178c93955b180b2093aad7c059049556b620c8484ab57013c03755a987c21272ad3c86516b1569623a847117b9540ea8180c0ab47093c00a864eab4309dcacfc0590d1a093a6f2c6131bc956761ec81c4ab371b3c327480f8d6e203aaccc0a90dd9565e0e585fd03cd56562dc8620a8d316cca3455938ebe2dfaac8c6130dd5563e34691b8ab1b00b410e53678d364d9aac5c6b105c647ba8a6c02d229956262e092a2ab0f154429a55858b820702ac1c70506d1359e01b812b1acd46162c29185260956060a880a7004155fe0cd957d88f60812abdc8c91196214494185332af3161c30d55779e0e413c16c90e8aaeb0aac15880a305f955ce358867305ce1b72816d02f1fce1bc4816557185ca010406f556f847e11c484c556d8b8e545aab5c2b105e555a68328eab04b2426aa91c9d5123224f4a918a0eaacf16e43e18620a06b225c43b47c38f8621da74dc60f23753a560da81749d273a54132825f04d23a4a74ace9504ce096c74d4e95a06a3a52ab2c677072a1ca2ab1c69b037955861d2815306d9552eab0954b1df20b04772554b858e552aab0cf2520ea0afc863555faabe0b0c16a9048aabf3c0415e8eeeaabb001c00b8176aab700140088176aab316e42ab94caa1e329d45c280bb194d41468569051057a438a83dd0f12ab241ec168906caab30b241669128a1e3414487882d721c5449e33982369d8700c401a802d1d8529ce5398b82a19b43341fc83f32189433689383f7219953263e0887c8e7716e4a64873aaaaf1a6c62848a9884e22a2aaac0bb0251554e33b8234aa9f553c05f80b91541554676582bd1d8d553e51d80bd1765553605f80b9152d552e16c9040aa930104119554180060faaa9fd42903e5537605293e4a97b1adc1555483810a01e4010503584c240d2a40c5b90d364dd430e5309a9024c22a3dc23f1f6d51ce1408232a8df0cbc10d8f9ca85f005c0be4b6d8b6a2db2a01c69b2a494fe63398234a71f00fc0be52d38c0e02fc0f641ef8d1a50ba0f2c1e50b9207ba341c6830e654a7e38a8b3c944f15742ab8a26a43b011c01051b18b721872712c5350b8a186a6efc5f90c3537662fc85570c3503f607f80fd004137160218d67813e03624ddc49b1fb526de05180d8935310bca6b4993a6ea186a433d247198921960c585b908e652f442548598682051a425d47b0c391f0e44b86fa8f5b1eb436186c119211eb667586c5192d1e96a3988728f3f085c10a841113511e763f080bb0c0e500a3aec5bd03511d6e39e92d311491c96271850f10961de235fc32b08e23f72318c7050b9719bc39245778bbe178420b4511800a036225fc4bf0a85142e2ad80bb1e1913a6047814889cf0c1c7e044e58ace042a25ad4ed0969137e20b93f9082112d69c78385a9da0814101819909bd078604080750041052e02094dc80070e1494f83e10006487467983db199a264c67b86010e26062442c8b9e81cf027c082409d86663f92001c09d13260e141f0921d00060f6ca37409d800646c490e4003a43a16ec4c9838507c233d42fd861d243a0f841ed8385199606244c98cf5137626dc2dd825510e221d443b88472526225c8ae873d0e1a1c4434b81ad0352009c04e85cb10c6014c00184b50f3a1e94432806f0d7e1574a00400380a6009c4dd89b709ce13a43cf8511000502761f08385243a16ec4db89bb132633d41ed8ccb031221c44398875108e457438687110e7a1a5c949923f035a06a42728ce7004e488c42692eb10fa17ec12a850b10d2219c43286310f4a1f0c3cb809d10c6014c3ce806f0aa2039c0a585d50eba0784288c15d173907860b68799016a07aa0a5d23f03c21d9a073c75b108614d40a580e70f310276013921d07c20f6c1c28ccb0312264c67a89bb136e173c2e6858b0aee05b404e87670d861bbc3788c930a660cec676855f1c49027601381e3085e0d541d683af00a20c3c184809d0f31142e1f0838519ce264c67a923f0bf61d1435f876703c22e740f1844319260cec6e28ddf1ace1bd428d8dd883c3210c0f08b9c89cb009c91f883d0bf61b042ab851109ca142c2558835107221a43e287450ece078c0b685770296210a272c5cb09c61394431886700a61eb2288c50f0a221394a4184aa86cf18dc1b3546f999e0624a4c8ba0a43b0f844c98385253e0f9c5908b1f1646537c389946f0e71264e1c2929f07ce0f841ed899316422c7c58a8acd243a2b8c0e592db22b148761f083e7070a264c94f8b21163e537c24b849b29da0f841f383db162a17dc485890922b222044388875162e4bac423875303ae4ac439e8415082e080c2cd81810b56066434a834d01520ebc010823d01120a5c02484da93270e1494f83e1132648745cf550f9fae3f6c1fb8fc2aa1317b4292550788f2075c20a54ef83ae080a915c59b0b56136a90ec3e113264a7c1c28cf307b6) (ReplayFast.packedGroup 6 0x1d61eb8225067a01d2b4bc70b2d2d5b86949875cac67468c92d9632adbf15340789542adbb0a7c17953ef8a9a03c40fd93ef2a855b6e04784dcadb3162c8b456d7829214f409f56d5808259a2b69d11706fa41aab68d20b04a15a36319968cad9f190432587332c5d46fe14991bf053940ee32084a30c8e129481d56cd8c76190c35056cb85c61b7ab64c057020148e62da9238ad8f0f441e4872f06d550860249420ad8b1a6cb6056c389c6586c46256c18e9a11b493356bfa7aa33fab5ec6350c7a1a82b5dc393008a08e2a28d45108e60eb26f5c06d1bd55ae6047829aad6f0114b3a56b5844a0e92ab0d56107395ace04f8100ad6358ec59056afa5ce1df2b56c63b0c921b72b55c07d05394b9e34d92e6a2db06148b6406184960934030920aad531a0ca6156a78ea6125c20a56a5914a5a8e92d88b8ad431ac4157569f8b7a545a03ac07504860a4ab4ec211042a0bcab4dc46d08e633fab4cc4991ff54f56036869b27a95a5e1a6839cad2b0894a5d56678d361cf4b3388ae995f16f40c28caead27054c20a4c478b6a311ab48c53b0be55a3e3398238ad1b18f436c568b8d620ac291cc74724715a262cc859b07995a1e25d807d09b5313e0c28c4ead0b015c04955f78e8657dab41c6350c8a1c8ab40c67705d656ea756d12120ce099c756567f85da1b7ab23c2952c8e0a72b32d67d2cc957deafb93d08b2b16542f9567d8c6e191436c567b86563f62abdc4e30a9655ec3bf5679897613723e7c7cf115d59de2a58ddeaceb19cc11d567387961ce2a18c0a301b503d607a9430ac7f11d4b1f5671854a105ab37c6bd05f159b68da84d8acd711d4a6656698cee08e227fc4ff1189599e9029356accb19bc3915663908e4a6c8ae83ad2cc31c2c1a6839eacbf1f8c94996068357129c2bf81aaacbb121424e565b88d649a2b2cc22f05f9595e2368cb2acab089414a5653a202576414a807d2ca318cc129507b892e126c83d550d8b725432b27c4b109b1593633894e8ac9712dc27944ffa47e461c30285b50e26160427f961aac9312dc2a344ff89fe1d82b23c05904a545c631a9170ac8b08441cd56438e321612b20c2a1080158fe952877aac7b1af43858776ac77061498952cf8652117c96747a18ab6550c3d08768ac7300140038100ac6f16fc2b29240a87350e43b356359126225492d883d0ef650e62e39438a91316fc2b284b709aa137401e94888ec71c543608762ac671df42ea9344ac6311549be9602a40f468c92d920703ed37ae2de8deaa2173fec7fc83f51f8d0f2e1e58760a20b415ca7d90b2a19f433c38a871319c1433e67287191a8142de85b90cf22160fdc89450b7a20a431c1f990b6a20b0fe41fa9104ac5f128c2bc85aeac5b1b1437d562b8192033c0105629a402199ca815627850e1314025562586ba44b2a19c5930b4206fa75fcf130afe3afa896c18d02b144962cc9432a1cb4394876857f1ef93e367c691250afe44b23e6c5970f99588e25d8064abdf0234aff95eeac43137426b961f8cd646eab0ec5b525e1365e6cb8d950b5d586e2ba85ff1085567649c893b004154160c9959ca5c31dfc97095428baf07442eb51c7a38e5412b0cc19301160f7c0e253cb8b6a4f2ab0bc3a507361c141b6561592ae25640105613832201ec0df48b18ace22c2b08c74d27e5583e20f848b8662122ab06c5bf2c17159431254d38b7a059ca6956098ad218942cb859b0a8617bc0ff55a38426568aaa7c5fd109543c6aa790f0aa231814a8853238c0e4c8ab03c5bd26a11cfe2de873ea7ab16f49ea49958b722652af0c6b12bc144061f09100ac0b19a44444195832a07faa7dc2b529f522ae2de88aaaae3028cab85473807651caa08c0a9055149661ea9258843f11f4a0842098412087aa7bc18f25610e661cc94f6ac071d3422a877ca4af182492b55df87ba064cac2526b8e8611849354b0986ae08b411595de815717cc0558b08abb357641d2560183ae18543a9860f0be54bce0eb81fea4c7063c0e2926325e557f6a898870938b0ab420b49bdabfa26f438989c4abff190431c86a0abfb1c6438a8a12a4731c6c91c55fb8d821b0c4cc55f987c61272afbc8c5247e1d82392c54d0e4957d6462923f242d4e0625084a5270157ce25084a30c8218e42df857109aa135c04786a0abe315b484853cb8e264f2a0d8c1b10b5d556604895eea0771b9c2a34ea5850208da74fc5f92ab10d4e7498ea506a640ec1318e9eabdf128425185c309b557b6915918aabd70864aa582d72abd57a620485f2abcf1f740f65575aaea0bd2af2c7530be5424625084a320ab02342e184d69d4b3a4c752905504b24242af1c2832b81578617186dca203089419d829ca0d3440483483712229577e1e48243048a472c8c88414a7ef08941ce44f381ea13cc2a153cb8c024fdc2c247698ab64f2a1fec0b901762fd21fdc3fd0baa0fea3b1c7630b8e1da29dec5b92779577692e9372a54b171c2ea92a4a96716f4a5943af8b7a062439e88a525d60ebaaedc3a50cde57661cd87050e4512c602186710961575e32382ac9ad737246e882cf1ad557560338128aba70014ae8c0070215573e15482ab000e370aae6c2ad083152fe05194bea407480c1aa55cb8c7a0ab2ae4c00b01bd571e3368236ab8b01048934dc38c6a08da6decdc31b79570e05182a89b87)) (q (ReplayFast.packedGroup 6 0x3b0e04b80c29d773b0c7b98ebb00663ba27b9c02b005e3dca777d04d20ca097c81b4ee59dca3bbc16482cb1e493bbe7728f0f05aa55da772c2d705b20b347834ee19dde3b9477082db2aed3b961688ee49ddf415c77782cf20e93e9e7d88f510afe3e9abe5c6b905555f260c7918aa56b45f4071833925694cbe2fc85590c3d14ce449889b109a4a0c30f86210b8a161c2994975ac0610844ba524f89c6153c0778535249e4cbabe3c15102e95f1622f877ea79f063c9e797beaf870244b1b54298ab250a4a2f560981f658242ee85e10a8616ac0ff57c1830206140c58b23199e173e1ee92fa821304243bd88c71196164491385cf03f504262ea85cd021207ea396c87124b614e622d877e83f307e40fb858f0ba61754396853890ab138c2a781cb10a95efe0c78204a14711c411f90a2af7b101c37657bb878607babdcd43511713dbe7c28f8b06fe3dba454c1cf11511236227848c9d533aa40e99262a3df1ac48f757b782ca53aaa0ad41524e25c5abdac5fd11014e1e3899386a8e351c41cf4277838a127402c8277049d5ece0c983dd2316021c45157b181ba4b329b7c1d10e9a4dbc3105613909a468c6524e258fca389442885870a6d5506aa083e8aa871534aa154c18b665302a11c72f284547662e19612832b074c0ca51d78786101c8eb91d905615ebe2dc956c9613084458451858c0646123c7c2c30f1d49ae2fd926aaf5b481c43857aba4b6595abd4c475255d4ad609280b325695e9e3469208a87302a4a1c485581da215429a57a585f25a3c1794ee585a63b92bd1c8710c3d5e86336979f808a08eab5bc3992d6e1ddabcec7430ecd5e6e2be857b06d117263e49293234621d42e4534588ea4a3a952d283244e172692485c9268931162dd818508e6212c95285c918895e663618766a86b50d4465564382b65c0ab19c5b92c854a3e95281850b7258cc94746898d121ccab25c5672c9550c60209430af2f16e49ab4c4d8bf63132a3ac57928e951c6a38839a99e333c46a557958aba1882bc9c0b32ba95e4631c864b0e51591610b9644af1f01ec8c6578d8dae1ddab21c5f72c855e2e0c2875c885b1d1c361842ca5f3184c97c4abf81e22afabc4c4750efd5e1e4328a20af0b0cac3b44ca581da3292bc1c22705f95e06199962caeff019c88052b589d6157c95a852a994b32942c78536aefb0ccc37f545583a25152960c4eb0abe50f28c8c64f23224b02712c7e5234621444388e24a8ab03aca2a57798e325de2bbdc36102b15de69989187114e1cdabb4d2db0c355126bb488c4a81f17f4a249596a81b461ca0648418b6a15d434d93271082229c2599187281d4afe2d08191257d5dde25e85aea31346248ac57758b565884bb9c04709ad55ee2fc957aa5eb16e42fb871925e95dc666f84271a3d507e2cc941eaedf05942c257358dae034cb9a576d83964d8a980c5bd0d364c0496f561b814a037a280c5012c355dae047833d2e295da69768400aecf19c48dd57658f0e4b1c3c5576385823f22bb0c04502f95d7e93c848e9d330a6c74c8292a5cb1f44972527f82b649fabaec15b2249511630b878a905f51144175447a4ce1cf42e39446aeb7183c06986d72e415d660228232aeaf0d6cbaad1670eed5d4e92d84610efd58960b89624ae7b0f94b9e44e5827e13940a45751a4464cd28e3c5b50e32471aba7c3d703dd5d360e5816329d55d2e0b49384a9cb16e4415882f24b64a0ca7256ffadfe1be2ba4c33d028d5d1e071917c99ab085c10a841099a7334c8be8cd4ae2b15b4b8a5745976a152c5d95723886e5c8a97ac69b25e95d0e2dc92db2e195d0697191caae7f11d40fb573d844a5c92b9dc69b0e7a2294975931e8ec75be4453923f0ec55ce605981eca63f062c237931e9027062c237881325ad5cde01f817690ab21543f481f2ae6b089419e82fcae67062c0fd5731ae6222baa1bd437118d497e9e8925f188d5cc69419716ae5f46d42965173830a45cc0f9442d885a1d9ab96c34109395cae19f849cae53015c01054978b6a525aa72d4e50ef958960ec9624ae4f1a6c632572581160cf40e2829d05260644a4a4c4982e6071a22cc45903163122b91c607017e07aa6e1c04101460b946e182acadc75b8c0fb572189d6158c295571f8cb2088a19ac33516f548a61ec92288c530d543148222ae3b1994111571b817207aaa1cc05d020122fe1eb824e90931b0430480bb0ab607ac3ecc7d90fba212445f9438ae331a6c57b528f90e24a3c62257178b725c32623c601188d5c560698148ae27158431257118b821892b87c09f02915c362fd861cae1717eca65c5b929955c262198bbaa573072c0c285bd25715c1e24387868faf16d438c81cb02d610cc3eb4cf18e3233c2b80d70129fe33daa18c2e52861481e0758475240d5c1625b85672c415c0e0c9809107be4632b80c36f29fe1c646a656ff8e165bf635e917486274c6418956e9896e15942df947709aa19d4b748776adf71b1476c56f98d361cda35dc6bb09ed14362a7850ca44345ecb1b80e324415bde36086c515015bd62df84b70aca135ab79c22507d9477e25191deaddb0d5cb7656f194d61c4c53756ef8f72049ab76c3d7073d5bae2ea8778a8ef159425b85bf28ee58dab74c6710cce135214cc69505315b9e2ad80bd2dcb1b1428756e3a34a04922c5c58b1085) (q (ReplayFast.packedGroup 6 0x343c67c8427247126564ca8d29279234924cad3c718624f2461a47759a1a30cc69391c71a89139604685c323b206fc0c6962a85ef0f8c1ee83e72bde125c25a82f709ca535468b953d1a590bde04685c30c221e0c2b891990e4e051cb1080e30b5612eca6a82f70e2a52bc5d442f7a2ee34bc9e38d1882ab170c04683e307ba0f9c0aa87830ae246640a396210bc2125c07187cd276e056c2ff82f718b24f2462a45ff98fe4f2463d42f785ee535463642f78eea53549e38c6082ab321463e8b7d18ae31bc2ff816b2662109c0e795e710c1012e046833f2e2a13042d183e307ba05242b8856700960f9c4ca8c2f0b86055417b876f05fa3dccab291b50cee011431f9597037d30be6668c0919de33a466c818b2fdd05561b2928102aa06fa17bc5a307c60f9c4ca808d067e05242b3857107ba130417b44e59866535461d42f7892e1bac2728c171846119c17b4995867e023409f97d126ed1396b4d82f7a21a44ac1ba91448097023419f81490ae204fc07185a307ce57bc1ee83e309825fecb8a85c3185e4ddc8ec87cd037e06344ca804b2fea001c272404b8096092c1a9404b898a1e94025948b05ed26564ca8be8985f023419f813f0b460f9c1f197d0978f1e9417e4ba99ca23abc876826904ba44ec850868504a126566318c57278e31ba3d2d68d2401168e19f808d23160634bfd81910b4657bcb15813f03265f240e3971509ca001c05380a902fa127417982f9071a08c4bb38c9b2d1a1db4ad645a3811a071c8c58193031a170cb9e87a52e49130604685c30982000cb0c918b038e06342d180cf2e7a05f22d1c4c1011a0cfc2d147a5844e05f22d1c003231606440c697c9038e170cb0c973d09ca001c0be44c18b72023419f97152ff657bc2608191031a58ac2a581490ace152409f80e30326063c0c0861b10e221d442688470b4654fc99380e317c6550c5f245a38b72168c9938b588b47038c2d18ba92dbe2e9a2d1c5b9264e553a2a5c5f70bf217f45e444c1811a0cfc2e181bf0982033c02282fd011a170c0df84c1000a011419f80cf000e0bcc35882b1811a1394a7b82b089ef02a4bd244c18b46130427b86350c66023419f97150b865c140df815b25f60f741f1817d0022152c128833f2e2a2f1c3d2899517262dc497a8baa8f4b2d9c5b285ff0f492f1e2ab8bc6932b30bc5e48995173130be23985b911534abc6ef45a3811a4bec2e181bf07c613dc31a84c102fa152c2d1487997d61b045f1454b82a20cfc96c81ff0a965f44097964e8b4713dc31992fb07ba0f8c04685c3037e05f40088251002e17f4260833f2e2a056c2dc87a50b46503a3d2c77506a646d426c85490d36264a3bacbe717c653545ed454b82a2005c19f92d903fe5f44158812f2cda0bd2260d2fb07c60f7404685c3037e13dc31b833f2e2a5c140ad86170d2a199c334817d0022005c3ba88790982051c0a480e3016622a424b94ed0a961e942fe89928f4b1e945b38b5d25ea2d623d2c5b90f4a5b045ca47a58b722654b608bb68a9730bc3d2854b2e8a5f543f488cd26e530be2a88557185d1e96a0785890f492f1e2a88bc6915353dc08548798b8615f41ee86830b5d1dd63c285e30bb21dda27bd2fb07c602342e181bf067e5c54a74823909ee12e426d84d70d2a1a1c2a497d90d0a35544c985f70bf231ea384c71b1151168e05984e489ef4bec1f1808d0b8606fc0be815302a215f400b8239067e5c54a7497052bde5fec38482f50e764dfc36686a109b2136c2a485a90b4613da39dc6170f091c2697d83e3011a0cfcb8a85c3037e53a40be80170afa05440a9877507ba004412882392e0a0ba4059808d067e5c542e181bf29d2056c97d83e32bde5fec350835309b2136c2a4812f0b52168c0ff87092e1617f4bfc873a8e130f741f1937f09ee193c39482a710f217d43848b5916e22dbc5bd91c716e51c261f185b9281e532c5ed871917cd13de322870909ee1c2c2f985f529951dd611c808d067e5c542e197052bde5fec17e97a50d421ac426d84f70c9e1b642d485a30e9e1c243ba85f2aff7023419f97150b8618ec321800b003a30148dd8c9b07c6565c0be81beab2f0234350922a9937023435095ec980b084410983e7052521e617a877722ea1d44158454b9752152c5d347a58396326cacb476388821d8a39dc7a518062f8c39d8c348f4b21e43d284e3180a2f9439dc7150d361cea43cc5b910f22faabfcc5fd2b2e5fde91188730c3d5fbe23797eeafeb46d411c866d09b51d8e38a8762ae1716e4b858bcd16fe21e643c8ddeae1716e42fd970b0c361c5443a97f396de5fc64239326aa7f072c2dc85fd2a7d5fbe0e893ee932716e44c9554f8b7211ccaa78b7925c22dda8b1c08d22c51e9636087a50c3d5fb699797eba9920492bf4c5b50b7233cabf3c32521195f9690897e391765f864239496afbf07140e0805700725602beec03b2fb719b411c57d98afa05f2bebc42f2a21450e373846b22854496325800d06d605f489283ccafab07440c5846503f55f4e0278025021e01babe8d19d008a5a3c11c82f90c6a02a415857cfa66205ac43087dd03c93b9600381049dc33b9477057cd88ee2c220b6c1e302d91ae635c82aea0d7440c88b837120d54aa69549594a5fb213492d92fcaaef08fc18a4fb18056078c0604f73872a59a2774c2652299) (ReplayFast.packedGroup 6 0x211c91a85bd03124a4c0d68873247e488c43889b90e1a1c44304815d02c223c447a84432f32110c30485d50b9a1d140f58863016e19f40299384954b16f418b8a99031206b403392350d2a4b3c5578a8d220252045354317862e2a346268a2b154a313451583ff259e2abcaa78a5d14ae000c55e8a6aaa9f0c5c5468c4d1456290c0bc81631eb5313618b8a8d189a2b0c5218715259e2abc1ff94f714ae1104a57c6092bea22ca626d2cf155e0ffca7b8a570f062b0447bc5b92f12232c94192d114850c5e9678aaf07fe11dc1ea925906ae230c18b819309cb0f343988276862f0ffc9678aaf08ee0d5c1ea88f714560c5c1cf839d02b62c245358abd14ae4c3c0cd84e4957b16f4b33431794560ffc9678aaf07aa0d5c18b86330c7e1cc4391939b0f06295c9a28ac0862f28ac1ff92cf155e11dc18b821f268652bc52b431787fe2b0c18b8a5d14ad0c5e1ff92cf155e11dc1ea88c3047a0d5c20888b311963134560829f241211d445988c910020c5c07180f122f62af2a57c1c926c54bd6953861c954b058c52143ff94860ffc552874d08d64bd4a5743ff87fe1a6c53554af945616f493354aba48e23ce917951087ff290c9678aaf11e652bc552874d2a9e2a6419d8003093a11ec52b83ff15824b1446292ed24461e0c561844d044a52aaaa7c8f3295e08949678aaf00060ffc5608aa508ce1e0c9b98ac3118a4bb491f8a4325de5a5c908554b80421a54b5554ab839e10bca55840101665b72a6ac44d0ef952bea578ac307fe2b049678783155d52be53e8a430c122a943a3842d290f544c45a536f8b325f7a1ffd36f15862a94235924707fe232c6268a2aa6df2a942dc9486a61b1a046eacdd50dcd489695288cb248d313694192ab148523ce4798a57151a2a94912963b145611b4b2b88c5247e31349b75225951a2b049678aaf0f062b0c38a9231148523cea5792cf155e23dc479819b08f64894560930d07ba4752986ca43151a4b3c5578a2b27ba1e0c5615225954a2a345218427039e17f49868a2b02c64894955530da61a2b0c552846b07fd4c365528a8d0e9a4c3452154af951a2a9454c922d14854dbe1ff8ac2a5eb2a941ff8ac3085e4f44462923f2a222adc25fd38d0f090ffe55292f50e9a1df446292ed14864f1c53e92cf155e1d343c18ac10b7217f4934936f156e183c2a88abd259e2abc3a68783158216e42fe926926de2adc36b854911ee23cc275852b01aa03341ff8427151a0f8ca578171004203fc25f43ff81664b3c557874d0efa231491192ed0f062b042dc85fd039e231c42383ff03da056ca5783e30e720dec54654af831e4bfa9e3c1cf085659029b7d2cf155e1e0c2ab8ac0a5eb4b3c557878315822a9452b937114854bbe3a3842f039e0ffa957d2ab254f5a8c43852398b724bba901c7592e0d47562e09145a28a5efa8e3d3350ef14656031824ea28b5f7c100448d8bf616ec417848c903f1d1c40f8764a2774bf4438510d8b724a9a883c19100f6462a850d36f2f5621c282fc0cd01aa0082658c49f19613f2e7fc8fcb1fb20adc16882cf20bd3f2e7e58fa105ae0af416a905fa0063f1ca5f8ece9f97417c76782c305b63f1c801958b1e723f2cb4c505f8082417c11b826d06823edca2191951e720c2c7e3505f8c6a19cc80182c505b63f1ca3e8ece9f970c341878fc70f6a3eda7c1c6330c6a1b9a313c6270c56480c1114f818d0e46e27bacff91eb60e048034f6d8cd20e2c38287289dbf0acc36e4eaf8d0e47fa6eac6350d4135566ea8dd30b5d2016693900907e60fe47e446298ff646a4402862886870acc1a1483385ae20ca693c3f307ee3f2a676c6a70545201e33688069993072c40944e79fce139c7a04c9b81ae02840ff4c7f85ce56da617cc2f1eae3d4412b8f52985f30bc7d181e31d8d30be5d481e31d9a095c7644ba99fb6095c7dc4377985e0ddc5d4837f06e23e0a617cc2f18fe41e41bd905c98ff0dcc1c0905e985f3db47b883751ee92ea61bb8f8106f23e4a1bbc38306fa0ddc883411382263b324cac00f000e024a3bad54b2abe0b6c1628ede8063198c1c180310441168e0c781c524c604cc0e981fe89ef11ec0cd93b707ba074cbef96c70b3246e41e6863f06d513961ea835711860f3434791b8898315a4b0444bb8036003406d42b18722453a0aac011002e0412084c00709ed012e084804b0b460f9caf783e32ff60cfc24b815508220a9415382f70562033c8e596a70f090bde002801102fa4762084c5a307ce57bc1ee83e32ff6023419f97150b86042417b91d9037e06341b486370c7e1914acb91b523760bcc00382b085ef023419f97fb0b460f8c1f395ef021205242b3813f009653dc1ee97150b86054c8a786370c7e1a84a7484db097657440be4155811a15c48cc81492436042606791d509c9012e2d183e72bde1304bfd808d067e5c5402580b3019e0554272815b05ee0f9caf783dd07c6125c25a87750212302466c97e92d89042604685c32e0a1e0c2b881472c42038c2598109199e4f2466541098212301c66b8ced08ca21062a692e0821316d49e48cdb18165f0423281088eeb02342e18b9919d2300c6648ce70c0615c40c5884085ef5fec2d183e72bde012c272815b067e0234b8a84c10166033c0aa83dd092e0bdc25a87750f0615c48cc81470bea038c4ca8ba71a16))))) (q (q (q (ReplayFast.packedGroup 6 0x4449ed470196262d6c9c68b8915961e0c5c88605246228d48cc8b8d0e264f24360874327ae57dc3808b8308da52745c25231a71a1e0c5c886df0ab61b048128565171603b49ec92c511922144a094b138f064e34c0d8b1316162b849189237143948c63c18b130c124e345859199161e4f2438986c102d648c4afb8b03160e11cca4e8b04b0375db43c18bfb0fce2fdac0cc1cb2566327491bc6df23b71b04b7143fd821a03745fd83fd17ea1b7c91b513987aa44e2380d1db0e01605e2b28cc0b02b084c1088294af63180c45b56e3821a5ec240ec1cb01d65b8a3c0d1812645104e3a68413103a1e02158c7050561604e0c4933ea8af185423c81d70be6515c20b58119d0a56bc7db580f8c7e1cc41b583cc90171c64405521d811a4bec88381c7031a4872a14c5f928515da62fe81cb2ed149f693e92dea6bf00a49af56b986825ae2b71c32b01765b8ac06d09b04ca422ac05c56d0a5560261318f98a11308fc231908907ee4272849c23f2125601e1dd8d5caa53058ca9457b7839616dcbdb47018e022e02c00c5bb26a306249a8550ba63e542ca2f5763864a3f8ab77c24d1ab2092c32080050709424e2319092a3b7058c8ed5613ac265bba8edc16519251c060b38163171919fe33f9763300119febb187011ffa5d8c33f82bb1fb20acc16398071ffe476c7675807856646ac14186ef2001476e09d91daaec71c0433f82bb058a5d8c35e82b32ffe402c7ed827f2355476e28c80dc8e0319fc15d82c52ec61af4bff8fdb0e02227e13f8ff88e031af4bb197ff1d96010433f82c505763f6c32e82b304665a041b790150e023d747fc83871fda1c7441a87d1054237ba380c2c50566010411983931ff119febb186bd05663e6c33f8fcd1f8e3b2c7e4804105a23f0c13f870104660e4c7aa470180661c0238ec03323b519fe7e397631f360acc8d5827f300d0906028867f04c20902380d1ab1f9a1974020968104663f541b7857f23b620e444f8fc90ebe1c743808fc7070e3f12c03cfc305a23f22c02c00f01ad600e09d83469bdf05346f758019f420b047e3576f90521eac0384ecbaede3b4476582c51db15ffe7cd8fad058a3e8abfec57f203d5feebfd976385ae5d8abfdcfd1057a4042bf7c28b036a0fba752c03b1d495f7ebef8f9b05aa3f22befc2c3057e3e8abe0c39504fe4fe2bccc27f20055dbebb78fd105864042bb7c2db058e3f22b9ed7152e7a5d14167975f85723f22ba2ced1056e3b2ab9fc2b30dbd5cf6b8a8fc31d9a0b0c7ed5715856603723cdc57f00660534380837b0f3512b62bf80330e020dec2565713858e3f0ab85c18f257d4c0e0e5843b0bfa5d7a962c7e9119a1f94428930280d7593c8b592c480d301ac03456ffa7a616baa31d2070f72518ab70d13b28d15396a728490a75716d438993aaaa03389c3a7ce1b0ebe38aa1adc74f06b5122e30484432a0110de21b848aada705942c156c1a4ee46c2b55c46126b15a9e38994daad47180cbb756978876124a8c2c1650b6e4612b48c4431e2d59c600780d8acdb180c0b281e68a1b181c05d850caccf121c3c55653810a070ab27c0eb2e7d5906208841703b2560ab04c74d248e11ac46292ed278d579ebf5861e8f4f1d643c6431d863a1e9aa25c45d2895574622f957aab5b11aca6655978bde17842b684af01a2149aa15c60f0dae50aaaafc4eb22fa12dc293812b09ad553e29e86eaaa2758dc37554fb88d611d45ef51d5831e4752a67c5af098607129c8c21704260f229bccb7308ea11c45ac8a5d16e14d7e32b84a8a5e711d4962916b03e94afe1f292998122462a931d4f905e6068a8d7d3790c39453638c9530a2730d5c23b88c308220e74855c7b50939223634d888c834f043c0d344598396116283ac0a101b13dbe83a8f6e8837085c10a841a9edf3dbc60550758e2a1c6461e505b9d9a043c7415041a35e03127b7c713180d380e16c865f1c05313662680529bd7063495f4c4d8e26533a623c1fd2d212b0eb7f873495831a6c6f54abd8b82586255bd13522721bbc89e4aaf955e53f4a7d90aa955f413c83a82bb20812a9607d957e95331c4c9089391188d18660c781c524c604c430c4a8d81225f2253ec1d503fd29aea1b965694af101c436487b9ede21ecb694a4386fe416a515c37520d50de6830837921fd23de141919a91eb01ec04388f18042472cb38475b8c064d7a3a2c60f0dae45d2388c65f05b245321ffc18f25e50c5e3a181618ed2544c44940b783260f32029ca43062e2a649678aaf07fe014ca7b8a57016e2b043c18ac3257a231c94d8161263e29aa386c60b2e25173630484432f3105869678aaf000602dc56087831586182418b8a9907fe014ca7b8a57257a231c94d88c5247e1d0c239818b075a0d349c68ab70d8257dc3b3870b0e2a110c54693f714f902de9678aaf07fe014ca7b88f714ad014e05b8ac300a60c5c54c8a2b03124f64b7088c6816f014c18b8a99145606249678aaf0f062b0494c8a4280a70c5c54c8a2b259e2abc52180530f064abc5604053a59e2abc5158a4302c62a340ad83171586014c56081610d3602dc5358a7d0006110c3619113271a1b7a0b0c743062e2a642de875a816f4b3c55786950d3629ac00182250676594a029ca430c1228ac0b192ab10ea211c9498053154a29f2029ca2b062e2a6452192ab10ea) (ReplayFast.packedGroup 6 0x5c8c4e7899b06ae0f649a1839b089a089498d8980a12305ec4f9893725aa21cc8c38a07266226d430b860f13fa1f942ec922310e2468ca60870b0b8658bc1b68967039642448ad972311de273c4cd95ef06ae0f649fb436d8c96190410f873282f705ec4da836d14161e0c50489372312281a0bdca07242a24440bd89cf03120db450587831412526449b417b86da282c0bd893707aa11dc90a89110b7a281c9f581650e161e0ca6d8a08a42b05ec1b68a0b0c8253dc3c183e312ce282443289cf08ee49640c9827711850db61b68a06a12b16e439c436d926e0db450485b925a25f8443a48818b725a9a1b6c93706da24440bd8881139e29748db896691030db4488818924ae281a1b6c75902f6192c31c94f712ce072c391836d2566273a1b6c00d003e577c89c817c82f7277c4408a0b126e501c4ef8881141624dca0289cf212a259c304842f08ca4854488817b136a0f8c00f864b06da51c290ad3df2429425649b8881141605ec4da89df212a24441f1818f140e2a64a09c15b25fd42564408a0b126e1f9c5034881a12a50144e789df110217f449b540593be501450492bb126d50164ef94050f06577c49b8a0b280f056c54c8a06a80b24444ef8937140e50143c18a0aa80b4f7c54c5103a49a22d20bdc17b140d42563c18a0882f7007c325836f06d6277c32080150e325e440bd89cf069e440c001898104a208fc84a417b803e192c1b7836b06de5e44006801f0c72501400183dd047205ec1bb540586de5e4438c800d003e24dc0be816b1f154fa614497dca5b75fecbff5091821a003400d80d913fa02ec50485590ae63b5a3f2ca090bfa063c0c98967139e072c84888ef08de1f92848c9cf21224b6c30f8a08a123152484853df82ca281a3f2c937030207d43f287bd017654e23cec1cb0f3a07d29edc0d1010605229ebd7eb0c354e26215971a8cab195438e52cda316170c9c4525d811e5d228edc2df1d4946f61428f72a3270f9c94c516581c645928c0c39322960bca8afc1111ce5144604f851101cd3b960be80051dc943c60ad949a99834f4438993de920f1d343be925d23610d9e1b382388c8b464c156864506d1104e48381bd074e08fc20996ef08e23eea65dc69b1975104e0de841308f23304583909383124cfc844d29b118e22e2660c1bd047e11349b98991918e4a6c99997f0920f104c0de8907031208fc660844d08f20ec4a738990998306f410a8213042e33544c89089212532ee2a88992993b063c97d4413831e53dc18b80f3037a32742388413196f16e4653d6a5264d328e14994950539325e1a095a8882732ac2098c9481e70c5c44c92cf03462e3c079853788e22e0c52e846b170903ce29b8b850ea6075c958847929de168420b80e301f603cca2d8b8b108258045c44537a48e232446588512506325c5c1957f154a038c5c585512b0e14dc2e29578992f325c5659377248e325c565818f193a2e04462918702b658cc5c64c9d87c64bea64bd247118e4a6c4238189267e06f400192350d2a0ec4649c23d2d7132462a896e0932f119c4cb937297eb11c4abd481d8ab620725c8d25b2f890d6e38f835a962745acb274a8188d6406a53cc46b1ebd266693b92aa932f20640c4915e91330c5c3c247818f024cba42ac0bb265e46040f247018e322212298c3dd287513961ab84e5118513fe2a4946287fb1bec3a4874b23790c5e380938d223e1e0c94686df07fa2e245c88a350d82156c8128623062d0ff69c6928d01ba1e0c36f83fd14f22a0427f96f729ee3b6452581cb256629ccaef815b2792014a1fed38d251a03743c1885507fa063ca7b88990a6226644cb8cbb194e5ecc64e940b08ce1f4c20993951922056c1f195848a6314c405d940491334e343c183fd29ee1b7c44c80bb1db22fd42b286c116252fd63608cc091334e3465b8bf5194d21569c6928d01ba1e0c2e081cb10aa0f740c994a12bbe07140de815b00ce328c64b85652c1a2c4c2fa874311321de4462922303ce07a48788441293a324a651c0ed066e1554b094c978dbe325c65b4855a71a60646518cbb1626062c42a981696272a045898cba992f476c6604c93992e4f2464952c58d821d0ca43979c8b171d0c2a684e327b2162c9f94bfba46e1de25fad38d0f061b7c2e085652c1a176c2f08bfb19762fd465c818f276e2a649d084972eb92fee05d855b1e5e1b045fd93b709324fa227fd28d14ea28d43c1938d039e4a3453c8a8100a61d3427f93d8a51b4e342e08571250a023424d81c52eea071a929c15b153148deb08858b8b1623124bac45512e948c696280ed03f145262da871324a51c06380911fa59e068a65ec03f251a05da589c55b26d92c2e00181bc8e032c4c3808783161632f48a491990ae213042f08cc124de153465186eb08e2447c24b9140a2931e0c9c680dd150202ec2ad940726d932f65898b0b0c0e1e0c9c686df0e021b0465e87432292037450e80bb0ab61c94797856516194526360857109822c342a69024997b1e0c9c686df246215c426086eb0d821f9c65e854d229148c6360938d01ba4b34621c7e700a52c2e589938d16164e343c18cbb27b21e0c9c68cbb118a461c6218cb896274e345c48acb0f062e4436087430c0a16f45c687132ce50c5e36087430c0a16fcb06862523322e2c2a48a3527b2138c39283171192)) (q (ReplayFast.packedGroup 6 0x1e24497922913ce54d44d64133831e18542e0962f0036005410081ff077a0414099941a8f1346649c688e5276a361476d4539831e18542e0962f0c9619043c1873313da577c4f3815b2791143648e86150eea05ec32586410b7214e428694f7031e170cb17892f0bfa1ccc23d87d7040a239407185530a5344ec30d450d8f1214a4286847929de4ac42cd890314ba075c3208639119e325c35049038942128c26a813309b5233e325801f06d254ec4de450d8a521e2423c81d70c96007c00d80150a1a26f43a989de8a1b05ec2a887890a1a14a4006801f00360054467959d0b72234c31088752526281c30b84a1094a15e42fb8713125624fc53b94c52c0224842bf80030ae64472467c789140e143429492ab10ea4a4c467805327fe2382467d2ab10ea4a4c42385fd140e185c006801b119e240c4e88a1314ee48d445589830d2a019c0019101133a035c05c969092071c4c9ff89d6919f281c25285792c02266c006801b01b215cc9b6450d8a521e2430b817b001a12942bc801f0036233c2a989150e2651a448d88732c0220f448780d902ee240c28680bb0afe282a294c17b0a5225d44dc893a92eb17dc4ba45298f1211e425084a30c82272495894ef0b36272c467856d09ae1354095808f240214a24e5c5b902f6154c4d8c9b10c4127262dc817b121e59dc4d8c875108e42523c4c7750f1226c24d9c16529b526c648689e70b722feca6d47898eea24344f38bfb0eea279c8ac887525261c644d6890d0b72003400f94c513920f540bb86470c821b947c44539923a14e43ba89db136224ba29cc6170a721e224d8d2d512cb2e4443845398b7205ec25285792c0214e44f7893313ea59dc4399187266226c410f8bf5139514e625285792c02259449a8a0125aa21c4439925b230e4cc44d9821f0a7227324b2d5d102f51cb6396892a923b259448e497387ce50924b2c17b12ca25c42a885b90bfa186c43a929310e6461c3ba896112e6273c482800d003e006c00a869b128e25b40bb93312d464ffc4a9870b2dda58524e7c17b12ca25c42a885b90bfa186c43a92b7120925ce0bd896512e215442fe89930d2a1a6caac894692cb25cc967896492e725b43c189730c9618e44e7515b86d2486a7a0c0f11e8142c630884a50af21834af250918aaa48c27f7c67f1fc93b1605e8f2e9b0b24bc05d89dc9a4f27b4497860508764b12652d2fd2f45277e20a89df06d12fee0b2892e9487075c9884a0b8ae63b12504c4711e9d281e00d801513bf0414987477582f61dd42a8924d133f21c4aca48b78bfa22da3bac99f001a007c00d801513be56743ba89df140e1e0c5094a0782f6277c0e786090b164e3450049cf8eb2273a4fec6470c821b947b249df8eea1e0c4ef86030c0224fa4efc7750f0615d40bd89df127e073c3a68779118a210c271938d1409277e32586390eea1e0c4e7c7230e26191c32086e52065267e507893d0c0615d44cf81cf0eea05ec3a68779118a232446591871086214444b92272662138c4e08a0307c657c447f8555194a22344b88a8d1315267e49e81cf0c8e05ec250800d003e190448c85bd139e277c372874d0ef22314911918702ee283c0b296a30e163e44215899f285627ce059966c93bf246449e8a151222283a4e7c93d039e280c271854d0c0e1d345fd49b5a45e1d9a4cdc9cd27fe28024bac551299523be86190b105924112476c2872d751f5e2e196192bdd1dd647787d702f6266c4da89cf039e25d447f87750e9a580cb6188ec92eb25d44e7c8d3067258c24dac93b0fae014c4bac33912e9266e3eb817b0aa24aa24c0c7132fc9259e3a685b92cb524de38989f49223059454c47d78fae23a4477d5f30f151f963b2923f268d1f5e0bd85550e9a1de446592830fae56544fb47d782f61d343bc88c50c8e1904372810d001a006c49981cf0eea27bc06c84e30176181c6c288428eeb128400684a50036182c2b587870a4e149436b80d689ff40246938fee88c357ac3ba4459a0d6290c1bc436d8746267c112898a82f70db448884610f9205ec4b3978b27be24da0bdc7d7141613fc30685d913be11843e9836d122205ec22c89f288c313fc3eb8a0b0c1a05ec4f9925b08c2259c3f285d98ea61762230d1a306da24440bd89f3030a11840fa89368faf281cbf1817b13e61f5c21d89368faf281c3008713242d13fe0bd89f309fe282c1b68911141216ecb86887124b61d0c22f877c89ff0db4488817b13e628242dd893725565aac438887510fa259c92d9293106213fc4ef8a0702ca53144e7821f136a10cc92544ff82f6580c4f94459940e499449b436d926e0db44e7898112ce05ec4f9976508b20ce4477436d82f627cc4c0896708c20db450485c12eca23bc49b87d7136a48a4a828a0702b6019c92f8a0b0c1a13fc31247d782f627cc4c089670fae281a4c0c93706da28242e08981139e281c0bd89f314ba277cb0188c5230e488c3019331136a49fc914498186da282430885c1031e0e9cb67436d82f627cc49b92d510e2496c1b687e5ac06277a1b6c93725aa21d4423836d1416525c503436d82f627cc49b92d510e21d4c1b685d92ea6259a2ecc61503ae51d21b6c93725aa21f44188873230e488c43891a30c2e17642f0860f13fa281c3f29331136a42440ad898112ce170c1b6962e930305ec4f981cb22b6) (q (ReplayFast.packedGroup 6 0x15e4a30422d852a243c0de40c1893a068a058c0b10a0e085c6f1829f063202cc2bd857901820bcc11882f9070e1aac327868d1c0e553c1858d9481830ae405880c104f6141c6f1822d1c6a37c40f1838f171a553c1dd8d95284204442b68a34845b0e1caa7822c84f7369c1c38dac8183141c0588de30572026414f80b306de0864016862f074236b41c587971b72198c11187f10f5e09ec06043a1842e0ae42f485db07420e2c3c98cb50c551e5e18c8339066e2c2c931479384320a7c18c80b31bba56fc001832924c51a8eb8f82230cc639aa1d0c2b9005a02641b78e350602078caa78d950222474c70187b11c7e46a4b8f83a08c5f086414f831901660bca13dc3010162378c17f83030c5e078c13d8dac8c5f391470497bb1b3118a6016802b1b4d141e0588de30a0e18a46d88217196a1bd46d946299b621bcc6da45078c52141c0f18e490de63932316c5052069141e15c80b30bb60a7c18c862905f2179c2958b89016217a4283838b0c571ddc44c45079c7e141c71d46299bb602c410b8de3196a18a40f186f51c9518a604c802b023e0ae406087b123520c0437a83a1842e32d41b78e550c5237ec10e825707423832314c3871c7902c60588dca8777390c2bf8e38841b198c11140b181620fdc2f585e9053e0d3420c820d1b4909ee6d483031b6e083c6c5420d8572026414f831901660dbc0f18b8505e608945b9832306423ec40f7c827088902c610680b107f239140f7802d05720dbc6f183a12b1a0c0c3f88dcd0f520eecc03820f04f64c946a8804d0c4f046c03743a18d1a095413198072b62357a151c57b0af24eba116c3031b1d083617f8dbe83df08340f782130af615e418182a31c823654346958f045a09cc3278e3d0d560d563788e3e854709bc727958f1b3107be10680b107f237c46fb83bb060637fc0f78d8e84a3097c6fd40b18162083617f8e0881630ae404c836f016209446d68df100560534106425181620ae404c836f1b5e00ac0a6820d0606363c6ff820f8d1a5d3c8dc420d8c4e18a415140b19b5e08641a682b901320a7c10680b30056053410788090f2e1ff4151862d06021e6402680b104a20eec722425187423902058c0b1049609bc720420f829a00ac15c8099041a0dbc1aa820f0c5e18ac15187fb0f2609441378e3484a30e9c026824a8163084c2f585e70af215f434681ef04a202c4a0b43a1841a20243cb87fd19da0a8c351862d05fe1e640268dbf0af615e4109868d049e193c11683a10cde37f2858c68d0c9d355e17f8d56a14f16842c981c4a1430a1cbed509b8b3a164c26d84dd0a32508284ac57f19e9423e2be9760807b00f4bb34cb58d0232d2129c3d704a532d62bd85790cce32d283fc03f2fb141ae01b85790afa027cb9445958b261652783c2b71e493bd683597131dea0b14783506b9e1e42cc16190e8868f0acc1a3503b903a30f281cc1cb206f1d0c0354e598a12396281ac5071cb93d0600a801b020128aebd6915888b3124490c877c86f311641bc906a88b328ac22c4eef8dce48248fb4ee98cd21ca2205c40b2bd13afe0a981769d573afc7854abf81d62afa751c5fb0b7253849ec43bd86660ef2474c329065623a23f6c7ed04453a7623492249c0700b4701416d805605b2084c09f0211114e22990a09d3316e4a2347a186561e823f9c0350fe526ce2d989b29bdf16f4a624d858ada4f6a3cdc6610f35349e2db96d297f70b2c7744bf585ce47021bdc37b1bdd2e462db96a290670df4419471d8cc21c7213ec27d2b712c2681d810a94ef00ec8de4a1585d6578a505c2f12b891aee05786ba940f4e0408549fd8c1e5d5a4fac1892cc506ae2db81aa93bf4e448d949dd87ae3a624edd6192e49275e30696e893a316f4a7547a181de1e824e7c2912c4d27361eb8b089397156cbc049c9831651424ded213264526b637e903528d126762ac97ec933700dca2147558eaa508a4c1c2871ee525d63538099106a20ec41487f9111e1edc15186c9085e03123f9c6650fe6082249fc045072608ca48ec4711081096e48e825b20a6097c83f425b84b6095c87b491da14e423c13290389237246c74e908b04d2426a48dc91b04ba097c755491b9d46098486e490f9236243c777491bb01a40da487c25704b64372486c6150be616841004903944e28b42ad8b4c919f0854003801b01520e12416c235046618d400382ae8faf4094284901c8eeb170c04381be8a73066cb63450d9f820bfc7e9445788f203eca77417b844a467a099c18525e5042e32386410dca04cc0f8817b003600540858f40877b02e4092436d8d360cbc37e413382661dd41b6890d125e279c0b2800d003e05dc4fe436d8a1a04cc1de8919123a12942bc85392c02280c50787d713ee0db410f94d313810db649e8919141e0594006801f02ee16f44ea95230312531438587190f924a4c4e092eb105a115c1d883ad086e08fc1a6836c8faf143409983bd1232247429c893d141e059452e89d50312075c3a98479082a0d342de94c50f921e2697593fa8a730ef4286893d0266246450a87e7141d0ef648e81d700360054af983bd123a075c8588786877b04149884133923a04cc0c7861514ba170cb674133923a14343ba89e90eea14e44ed81330c1a182c69389dc82671dd432386410dca063c30a85c12c5e192c39986250266) (ReplayFast.packedGroup 6 0x1784175972e8af3207c3b5849b1ff60fc419d93790af223cc3b88dcd25f21bac802476b89363fec40f83f106761dac4c2d3790af223ce23a8bea917b11d45f448638aba155c533485f903e0cec24d841105be0b847fd95a5079241a4402c68d1ddd15e62208ff889ff13fc402857907ea3f12035c74d00d5207e19d849b103e1aa440d94fa903f126c7fd41f781d607440fb92712b29206ea76819b040a14e4c0791b88d5311ac2388c5a8cfb11c457a45d79e76078c799458180fe071a232c1912f1d0d469b9842f11e5026e4de938a80ab01545f48bdf16b24e1c5f340559b5201546378b7303965d0a02acda91b6e2df44c28989190a10bc304846503a21d1c0c585750b6a1c4c54c92110fca207c0b4815f116a22f41a891a31036175c431885f2faa1004354809b00aa19f42c08657270936dea0a8da89b6313cc5bc4da996e2318c62d938718c1367ebd588b49b3b170c9d8415582aa3b92115c00500060d041158ca29b370d0465149b18b7226c26ccc3e72906071a6cad3d9266e1bda6c8d29313ea056c6f748378cba22dc41b86c89b1f05e475f839c9b170ab4a2c82ab03b617ca6b0c1cb16d9357e7cc8fa507523e7a2d6c5ad0b3204f40e24d5187ca594a45fc609279922de32e802f0951045e08b8e8b1e7e04547f04117822e04640908e78822f3a0c08b8f3690933f84745811b1dad209e33982ed1d4a145c17691ab050613723fec55715b51fee00291ba8faf18cca8147b38c1e14aa3cbc60d2c191e4e8e5819d2ef51a8e33682830d4119be30785268cab1f5c76b462f8bfa5fdc0f2462d866e2f9a315c42f039e2122314cd5d2235189e1848fb88b9f126c7fc4579900a3fb2297d2931bdd141e12283d082ff05fc45b448982d6058c5a1444b800e4efa224d0cf0e4e4052211c46f152510761ed8ac8880f059c5e043f382ce1c647c543bb8bfa4c221d0c46910390d560c985ce8547058c7ae425f883a5c22129c43b08462e52128c62d1cb23982026c04d1bc508b673686f31cc5083e1d2876f2bb507be2bd872282870b4c72640c19b6a39c42bf8e5c81631d7c73540978bce176ca1084c50a55025610a857b0af21ac4339864e809b36946e780b11b8208540268095269a566418c80b305fa030465a83f1056618a40f18097060a01340588dc1042a0c649a680b32b320bf465a862905660fc4060809703de0dbc0a187590892208c8d4958d1bee101c3b783a282875c1c0a18633009a02c46e0821506324d34059959905fa32d431482b307e2030404b81ef06de15ec2228823235256346fb84070e460e8a0f7c25704a1050e0588dc1042a0c649a6804d01660bf465a80a905461ba41d1853d2f7a394c37a8e54812f0dbc04b8de9043a1fbc412844524061122060c68d041e0a8c1d2409784aa563c12f4095809a030416781e3028607bc12a80951b1e3644131868d2b62354204ac04d0c5202c46e0831901660dbc04b811123a61ec48d4825305fa08b404a8de91c06383a129c255042a32d412982a30d1a097e6f482651c19094e1b783a3074a1a8c6f483b51ab907be0a182cf009a18a40588dc10d6e085418c80b306de15ec2bc825323a61ec43d991a9104a56346f88de90d1a02540f7864f05fa0fc43378445074612248eb8df684a71adc10a831906de15ec2bc8d951b1e364410e868d012a07bc3f7864f05fa0fc4412866f088a0e8c24491d71b35050e1838d8c8183141c060804d0c5202c46e083190166050a0f7c68d0dda003c129824e82870acc35b821506de15ec2bc8df31c120bf43468cb50c9e0a8c72586a30ce239443f88e4710761952060c0b11b82141c71a8e09012b1a34371852f001e22fa026c0b11b821adc10a862f01820e1c1ca81ef074202547178e511b5e392c704825f0a0e00ac10a85790afa02a49a69599045e0fc4010837b009a015c4048d610f52189a04ac0c10162370410a86b70c5e02540a18db307764d34173862a82870b3c1ca8387042a1adc31783190af215f42ce859303c60d541f9844b171a0ab4183857f001e3674a1091ab06560a140a18a34889717a42ed82e7044a1ddc225825f060e367a225cb7f060e1d7c6d043f3860e368a1aac2150d6e18bc1b785e90bb64d34acc82e7044a0fc43bb83551ce21bc4735435583c60d547188e3304be564a1aac1e3059e0dec3e8882108921d7c6f04095859e03040f783a1016237041ca838706de38446d48e0503c602549a6959905ce0fc4707837b0ebe4b9204ac1e3059e02541f88354874309bcc034355805638447028d9106f6474c190c7af101102560f1802b059e0dbc2f485db06aa52f43768e111b220b9c112809502221ddc707875f16fe0c8422541ef81820e1c0588dc106de17ac2f484152b320d543c982cf0742382c6d48e051b22122401581e307e607bc8e947938f2636621aac6b7042a15ec2bc868d0c9e08c4a5e40c19c6a0d5471b80b11b820c6416784890182085435b857b0af208c4327868d060a381a1aac0b11b82085435b862f1c7a1e5c17383548f2f1adc10a857b0af24d34a5e8d95080e0c1c1cf8e070cee42c23c9c3071c1118be2bd85790d0219b4327462b8de236d2283c3071b310eee1838d8a87430c141838d9a84f7078c222422d8162370435b821506320e6c1d294bd06ae14bc13d822d05960b3c6f9427b8af6)))) (q (q (ReplayFast.packedGroup 6 0x97a129c2531742108466d44078912101c56950b199a233942178b96a153152c30e5069a5c613ac81e50598216184ca3a50579dca4e3a7f5c5e108313f4681a90ed056a432a7b5cf6b07024162477c8ef1fd60af47e84feb9fd641c2381c7030e65414e1f39426a09b3564ad7813ea093282c1f0814aa07b001400780dea06b0af4164837d1eed16662cb85990d253fb63a984188f37078c3cd4feb91de0adc8294fd1a1860ad48734fb39f663e6e7cd8fc5857a0b247e14f9b9f3a0adc7cd4fb39f463e967e482b51fb53e7e25184a50a82042a557caaf1f3e3e9415b82d120913e9682b82c520793e7e55794fd05ae44127ccc2872b813e2e1af95409e770d748e14f358ea65f2a157c0a3055d3ccea6382369e133c7478482c91dcd29de53b8f732ba604fa783c5bd2e993c16782906121720ad486d4f059e0a42a4164903e9e0b0af415b904c9e03301c9a28b1e9df34d1456c4e6da5962c8270ec00b003a05dcb224e158396061493e966c9c270064ae44d7b88d639b26bad0b51aea3ca415c90ca9aeb0b3c15b8f049ae335c470e8d750586384a6b8cd7b1c2a0b3c6b84d7b85720adc6bd4ef59dea3be478082b91e0d3c0677c90c7059e3c0277cc2d105a60aec77c4ee5802e002406f4c8d992a2e04646937117d93afe005801d02f906c60db97d9036139e6008800502f939b623a8c229cc719fc8014e5d82d6058c59c4e59821612d2729c5672509391633f8fd09c83570c7704c9b806e266c64d4e3d839e38ea154c2a9282202b605681fe9c771d34150846b2892491a71cc1c90baa53549db4e31a5aa33fa717d28f159938460ab81dc9c1f041407384ef0cdd3836355917e9c1711ac2388cc49c13059458b4e058012055c8f34dfda346593a6fbd37117b537c6003942e99db00e40ba497f85a63862431c67727cd0f362d0859f0799208601d8232900b000c14e47f98c664eea359c0b5093919f61ca95528c4f19b435045cf912e223227fc6872b62527a26fd6c91c0907de2ae846903ed0e46036981084f7056cb3040b586761264634827b016a3f241c895a50d5253bc6ac86268723137c13d80b51f9231a424c833b24ea53ec0cd82050612404cac78fb8816b0cec24d897f18d211ac634833b072219f40d0886326f2078c05a80bb04f60acc243875909be0dbc22388210ff20e4441191a92b1a20143c1867d0342218c27f86d70d6513fe13d82b3090e1d6426f836f088e20843fc8391104646a4ac688051f061bac8d687830b9e02cc19d867d0342218c24c831905f608bc27f8ced116e3cd47e6853f2a9e3a6c29586b289ff13fc1c68f62900b0acc7e98faf19da0bb4817468d8aba51b48aa45cf87220cec634827b0cfa0684431810f061e0c347d98fd32b3e3a021c8c33b18d209ec33e81a110c6126426f849b07224e442e7897f01c62c24187830d1f663f4c3468f8326fe093c6fe8005070a53ea2e7c3190b9e25fc3c18df68b9f1574bf59154872312643548dfd0ea625fa13dcc690b9e11ac17082df05c631a433e849909be0dbc24d833b0566121c8018fa11d9e56343f78825088e111413d875f1eb6401c1c88df1079220148024df1a00e0e447f582152b4a1aa46f892b11f6e06041d492e918c137c6b7795a492ff37c43c244e5a4b2139233ec49909be126c19d8c690cfa4e4470485c309ca53ecbd9846b12fd13960c984e49c1311ac23a8af714ba2b7a33ec67d2b4a53dc35444ff882213fc6ff8c6e9c07015c083810503aa4edc4ca4c6989365a62359c33b09be126c3599699067631a424d833f0d1a380a702c30f1e71380e7ff8fb7061e551c79c4c698aba156c63e46b3a4121b9c35986ab0f0a12646344dff8aba559a634cffb1bfa53ec354926d0eee1c2cb4f85d50e9a31a4636918526f137f6208841706ae075cad24dfb83ae105a6fbc8bd08d629746374df1a71a40146f4cf831112378e3758f8328ed29a6077954290c70cfc19d8a1b06760cfc4318a6914d9310e6c888c694d3310c3c18a6e90c70cfc19d8a330b760cfc19d85fd1bd2218c2a88a6922fa038c30e88712346496c8b78a491172378a6f4c5fd0b760cfc19d861b10e2468c6f48a4908ea54826f4c5bb0bfa186c438925b067e0cecbdc8de3a48e298452e8a629887310c5194db7a3aa1704b05810a9b532fac9e48be694cf05e43938f7489bf126426f481f8c7e471226fc49b0676207c26f8a6717b629746288d5f88e23fea533c33b09be0cfc52f8a6716dd317690388930df5299e81c8c590f06315cbd692d48ed71c543a187790c1257d2383ca670d8229ba2bcc4110e0e105a26fc81f093615e4a768a5d09be0b7c20895830ed5137e40f857914ba335419d96ef03ae53b41f8849b067e3fec4c289bd2b06137c90d841505c60b842f68ecf23a24de42968c5d1abe3fe41b88fea98bb298405d8c5c8af30cec24d85791ff60cfc6d482e11d9e36dc23a8a4901762d626dbcffb08ea2f8a6d4c49b06763fec7e38309200a3edcac7830d1e7126f67fc89899f420df47ad476b9eea26140a997608af3207c24d833b0af2261417582ed05be46d43b5857727e2105a4c2d43f1ff1217e307978c8af3126c19d85791ff6207c1f889848af3217c40f8579081a07241f8849b06761e0c3b7876b1ff60bec9bc88bd016617f4a5181e703d60df47d0476b8bde) (q (ReplayFast.packedGroup 6 0x2e320d6c55d08ba529cbca8bcf0b8a161c9f9418788a62eac9b988c7108e06b40c38ad9031e16e4993919316f5114e0c38ad90e9a114c5e084550b725284b578b7a88a706b40c38ad908a324e449d97b2830f061c3108052830f061c2288bc108aa1d34194845888a306b40cd8939127611ec25a95970401061e2dd83f117564e0c9b9818711962f04941915500a64dcc463929b108e0624a59932707621a545bd823d011e113e0018341053506b65b381d108da113c22881f700a60d545e0926b2f56114c5ea882b0aa2583c0d6445196ce3a7456c444f96ce4f0c5d541ad979e5d6c5c64187891a2f540c485bb089e1d349229255132e061c228841f118e2e740298b8d25264a6cb9a81ad076209745bd47658bfa529a13dd2ed04f5124e95d8046880700e44514327885638ea13dd23f24461d1c21793950eca09ec0e7842f064e100a247c1cf271110ce217842719e90c9e14f8492808f10840238327086511762ae87b910e2224ca5385f5256910ce5db845d17820ca4219445d88ba53dc5b385b906aa014cbd6979488bb51145d594f716ce16e422e805328be49c4bca445d975616e445c88c7108e4c9c5bd8003011616e439e84378d2a15b4966443388be5392193c3270bfa011c210843318421174690843712ca187a22ec4331842279c4f185fd0b7210dc30d887124b622e4bd98cfc886f15742a88053258634aa219c5fd03963184690845d13fe0ca493c8d2f091e10dc2198ca919ae4b5498d887113c231b2630c5fd25ba20be4178cfc98ab0d540294c318666579a06ac0d52cb10c9e193944493c3468cb9a944b00a518be1c08738864f011c19389e10c5e1cea4b5c7432bfa5c5a4b4d40b116918bea7b83dd08ee1d6431784e5180d18be4b4896b06aa014c2ae832b25aa559c438887724b6225c3bc948d111a1d2c3a486990d2e2f9c434888b2e061b240ad80b9087a18ba4f0c9e1064d279619580b92bcd27862fe882f86aa20bc0294493a44648fc0f58767016659ba21dc69522010c9ea7b845b182a079695392d4839b280466541839402327a023c1e5008e2edc52e8ef916cd011e21080471862348496a887d1062060c66b81cd087634ba0e6cd2108be4b5443e88312636498421b8c6d064e07346544183808e30c469092d510fa20c44399223092627944f085bb0bfa060a618c1e514ba011c24992cf0b7630ac0c291532eca03ac0294bf78aa24bf2023c73b09260794210804714ba2fdc23d92ab10ee225c438925b0842183c2fe948118da1de464b874100a6157419586fb0d7a1ddc38589b097ef4aac439922310e2496c0238a5d0bfa335c0b1950d0e16183c3bc8741266a1ddc21e86d71951011e0238245a52e3082121c00329023152023d2ab10ea211c23b8bf707aa4fac385929708ee4d0c2f783d506ae0f24307835b19aa25b439f8be72f9a0914121839b22ce472c023803f0a592fde0bc92ab10ea211c94b8c0702c62fdc21e8f5c97ef2fdc8ae870b0e8927fe22e8329260514a690380528927079459c8a5d09232bac22dc475255a21c49688589262e07d20f2c1e50e750c760659340840716ec9cf41e5840651120e6d73500a5061e22d85bb0921060e21981632922124c8d781e503d2060c0c380250236073418e4203840633f45db92af1671080e4ff87530842183c30b94df0a5211e40eb8203121a038c27084eb18622f3c2a8958725fa214443888c92972186a618c0e3255621c442692af2b0e3442294c4790ea6075c307861729be2b642fe852894031574bdc45298406243407184eb16a2154429449ff93fe28049578bc9a52e30525a5d48118c12bc63a9847903ae105c20a92d904061274ac1958b0eed28065d5886516cd27fe596886515d5188693b915488a316ec92a84510312231c4659293250606b40908620884327fc69284211a8a152cb6049ff884235142dc90a910e2496cbc48c3114ba22e4685482f8aba5eb430f477b88ea4ab2248c4510922171c417443b86525a5a210c43b1a6a46cc6188d9d1a8e2f242108d0b08f629745788d24884311c42108b4b031210ec69a8d9d1a8e4f7467385bd0e861dec93388c5118e1a5434d923f253631ec2e683b107c232e411e80b52ca910866ce8d470c1210ec69a8743236630c450089ff0b8210840c794f71a1634940e7842f26e6119c91688c519ce488c976923f07c610042e6876723aa070414f8cb90d7a12648dec15b2e720be221dd1b31862367421d51b3a366014c6ce8d4720722f228d9cbc9259e34d48d98b4b1b3a351c8de83551a1546f63a19251118a48fc2e6804b197146ce0c28d9d1a8e1d0c9798bc89b3b1e0c9678d3487f70a841fd443b8876351a620c08d1b39108650089ff14ba46b46928d35084246cc1ef8c4118f546ce4ff8a01235a34d42e0819323aa113421d8d470c1a18942a4832926721a6c94c8c7aa35b170429888a30072577a210c421179146962c4922724f511469be925488771d0c5e4843b248a342c52e84511a49467e8d2916ea30b0f8c754513b8dd6139a205c6bb0815447623d84b49037297440d51058e86062c2399251118a231c91f929b0ec24f843b350f78d7617ca86dd24709c648da863c5bd261542d6aa0872707e542c612990b0a1670da41bb491b921e246c01d968e89130104bed4435842e08441bb425f886a) (ReplayFast.packedGroup 6 0x1c2c5a8833f163e44e42b48b2d031607ec0718145028e032498f8afd00064fdc1ae81e082c31154210824500a602ec0b08c3d0ab609ea0b0c24500a6115421087430656058213dc0eb233e54da122c13303065db461e84590e864664a4e85bd182a11c43bf9267118e1a6c2e2413383061e0c09941df8742014a0e6c8c51192210c42896d88267115421081331672061c5aa4133830604cc22a84210c0e07340ef8d2f1a3216f4a598189245a4dcc23386950d3633d446288c7190e488c42392932536000c1d8823d2d72014c247848c83bf115421086070e86077c02980bb0c5633f4360855b0e4a4f546958c6d0aca000c7ff41df8e86115421086070982091467e8d2b0d821de42c58725118e077c297424588aa10840e7860706a2162c68841cd830604cc23d926d039a34bc8cc824502f233d421982a2848b014c0c1845508420f5424e960d0632493c6a542038dbe0374b7d8316839b060c099926f039211ec93684550842181c0e6858b2c1a34aa0e6c4550842061e21794aa826704cc5758b3916aa10bc22a84211b3e5442099c245039a04cc13d8187040509ee61092b319f9061e41589a9030d09160e581cf184104ce22a8421039a04cc029862b20723082099c455039a080c1ea8743048a0cfc13d8133184109ee443827a848b108436f86c1202210bc2218ca88407116444392b919ad0736697963b1879060e0c1824504061d4c56c8bd30b7611540e681d708f210541a6849117560624854878910e1080e0c18bd515b22f4c2488203175512461228a5d039b060c5b38ef917a5060e122818316a6115421086070aae073452e97b91659090e05d899c839b060c2488b52830709143c2824308aa10843dc8a5d100a11542108053255621c492d85bb0c0e060c0e6816310ab5baca4d418388aa1084029855901764aac43b889710fa1f0430397b90ab20caca468b4b0252272c34a80672202060a402ca5d255621c442692eb08f21d4c0eb8415069a53bc958845701c606049fd8c9e8f7759242b947b9848a1e1412184790ea6075c20a834d0f72345c0c48471253a22e23dcc455084209143c28243100a014c2ad80bb261e087c0718cf302c60cac09287b90f76496c91196eb2609201623c94ef14ba115c0718d17123a3522316d29326a1090e122878518aa4aac438925b100a25b402985bb08aa108423b862d02f2115421080530176181c1218f0102c654a442a849b01ba0bac4c4462d88ee0d5c1ea927511864d0c24e87b5039243c41cd42438b761274001824302c6503c3168f56900b3154955887124b620144b6c8b91791201662a8455084209143c2880502f23c040b18557255621d49498871109a5244bcb858f265250645f38c370006159c7c3480588ee0d5c1ea927511864d0c9f581d90e1625b49558875108e16ec39f87350d2a20124b6c7b5067e0d041cd886b02ed201623b929712da2f9c04789cd1009327eaa18d1095e3104c64f45ed8bda17bc20a4327a6a251e4c09424588aa108419385f915e22edc122817919ae3974a408c6d00063d6a122caf1064e2edc59c92ab048a4a9c67e424595e20c9c5db8b39255621dc44b887d0f82115421085f90aae5204636824508f6325c0298cb91952523419586952efe555265cc4211396014a122caf1064e2ce41228bb698f702fcb724af1864e537c22a842124ee37622e2cd9100062f9a246c8991a3248d499388ab0d2a5dfc64343279a5a0c9c246846b15e10c9e5e9845508420c9c24685c518d2014c2ad924708d60cac46493390f7a1a5434d95552efe3212634c33f141d318692687d29627539cc094af196a62f4c0bc8cf31022058c68b847b1ebd117681c805288ab4e3422e84f9008e2f4c22a8d2d29ee30ec23a81cb0efe232c9138af11a2e062c0fd80e301e245f46a44af1a9ee30ec23a83dd08ee31a424e44e587c611dc27244ed96261dfa22ec4f9008e11546968c6109da297427c804708ba55043078af089db115427c80471a5a318495885a114ba345c23c81d70f0a183c3a9960125f2105427694570dd611c43a2838b2235318627c804716a62f4c62ad76d187511766a68bd319e6110422e4c07a37a0e7a507c47b07aa127222cc459180d28361ee847b272246b24ffc9e1201111569c6845493eb1e0c5ea445588aa13e4023832693c312647ed4965a9ae3fe2193cbd3039e0c9c6614455a71a1152415c46708da305222ac45509f2011c5e9882b10630f741f18d17245a33ca415c4f9008e2f4c22a882b1a2e4dcc46388cb108e4a6c9138d17271630ec0c7883111474a646424831a64e162499f482b89f2011c22a8c55101b283c50692471196489ca2a97b3187511765e98b5302f21c9cb808cf302c63e4a22ac45d08aa13e4023938d0b89061eb1d8c15030e119c62145c596a6537c68b94b326e652b423386950d36231c3858c850006089488089f50112363a13dd247187a2314304827a891b2d4cb1d8c3a88bb4e3422a83d509f2011c5a994df2c7630ec23d849d26d202d222ccb6715d64f7461e445582f213e4023845508b21e0c25f445996a620345e9445589f2011c9c68cf2830f4dcc60a40478842011c249818688a703d48be41ada8ba5e520c3c3f10e9a114c5d5938326e6231c46588cd24b6211c9418831030e2f040d680530b724c9cb078b7b2ed6))) (q (ReplayFast.packedGroup 6 0x2eac22a84210d82181409981df16ce53dc5db8939127617049c195f726e61c544648b9d112e4614029855b280107b6091813303be11445b341df8246077c3c18bd308aa10842fc85b903da212c5d541ed8246077c3c18bd308aa10842fc85570b72186c43885c50a51077e0918bd508aa108436086050266077c1ee83e3175644145ce41df82462f540ef84550842014c2ad83a083bf07b40918bd508aa10843608605127224ec09985c517564af488288c711922e7494d88512c4a077c98f96df16f62f3c1a0808b01ea1e142b4814683db048c5ea8133176e07b41ee83e31756490c5ce41ed82462edc5ea81ed00a6115421096571192225cbc241ed82462edc5ea8455084218140f885c52cae231491f842d171a0cfcb2e412383da04cc09194f708aa1084303858b0aae14bc09981230b16115421081ed0ece014ca7b876510ee225c438925b0176155c3bc888d0baa2f9cb2194a48ecf07b4099812329ee162c22a84210b8a30542dc92a71bb117161aa81328b1707b422a84210c0e155cbd4861e8a5f5ee460a448d88ea4cf213bc5c3011a5c12101c23f214907b6099812329ee11540f687831876080c02982450841080e09181ed02661e0c1018d1708aa10843c194f7187611cc0c581cb27de3524a7b8c3b08e6062c45c88c711964a6c913931f03f63214071808d0ace2162101c123026653dc0f68783187611542108355048a014a0f6c133024653dc22a842103da080c00183e304ee14bc029848d187a33d4a6c8d190396062c04d89c906e61e72246c003026614bc029812329ee115421087630ecd080e099812329ee07b422a8421091a080c29780530f1217140298133024653dc22a8421093a11343608607103a3dbcafb448d8266048ca7b81ed08aa10842c58053091a17143c4d4d920751716029845508421b042e280b50ec7156c360869b1b2912360298123026653dc22a8421093a113481d86c10b8a1d8c2468767a0722f9a246c55b066e12323b1c225220e1d860488ca28c5f0894b4a862b936e0bd22e2c42100a61b7cb71458b8266060c3c2458183220712298d70f028d123605d86c10d3658d437f42779a9a33cc3b18c8484071c9c6a68cf329fe110488b41ed8266048c1ee81eb832611dc27287850c221704aef8531007205f4bec83610792482c13b41df82e616020c3c15b20a5048e0ef84550842181c099818704061e0c0f68d2d00a61d9443b889710fa1f0443a884710e6488c438925b084202ec2ab818f0c0e16e471c949b197207ac0ad862f1952335c1f181c7091a019c63680b50246089450780e3032a585a0f6c1330f0634b422a84210aae063c2dc8dd929c621c4226884d03da0812101c4550842061c69786c113ce278c0ef8133040646b467e852f00a602ec2ad832b08e258d43b4452f830604ca101cd2f1a5a155c75141ed81c603ecaa18d2a830f04cc0ef84550842080c02981870f06156c0c792bb1062203468b93731192225c44688a2830f080c0ef84550842014c09987850176156c0f6818f030e3464916937319ea23241f18897111a4a6464341edabbe28340ad8a13039e181c21786c10fb207b2101c1330406077c22a842109161e0c4188c9c840704cc0ef84550842080c0c38a1314223464923922d119633d494191850b6217046ec8d4c88b301fc1f18c4884070f7423d8aa52722042c8ea878483bf1154210820300a6077c61084590f0634b4248d7ad265d123619b812900ce463222cd0391a5d077e22a84210406014c0ef862b187a1e0c61d9277265d077e101845503be1082101c13304061e0c22a84210c0e11646108d2d0aae187c43893e3105d1166101878308aa108422c8c3b0917491c465928308bb16e46ec44598266080c3c1937108da1d34b2b88c525da4f1c0258cc2840704cc22a84210c0e080c6108d2f0e861b0445988c5247e1d9c2e684411952335c19f83e3093a0d54242420388aa1084303874d040630f421786c122061d9a101c13308aa10840c18202883708944ed4203a6e21d343038d4d116610bc36089b48307012c94641338266060c4fa81330306080c22a84210836290c52e80e3175622e423888c91082225c5e784c108b1106e0998455084218145db9247118a231c464923f2536214444b9511085a10a45c68b9d08361166bc28052883704cc0c1820315b2115421084c118d22f3c5d595433026038c5bd857124b9080e0c1878308aa1084099820300a6156c5b38bd507431b041958c5c840704cc1018b6684f716f4b574203830604cc5ea845508422b642b891990bba22cc46388c9108e2144b6f8bcf287a48d434a8de282c30014b38413388aa108413d80530ab602ec0b08133030611e48b081990b56290c3c182030742106c2ee86230aee4db42a082e1241252fc3408fe1204a10ce3789022883704cc0c18161148611e48b0819904f611542108053017658341d0c6eb01ce3b6a101c053084202ec101427b83061154099816103ae57cc23c91610b56166c52e8783084209ec2ef8623083612d404184d7008615dc0a4833f09360d04b658af10d8a400a13dd199030505860c1878302c1091623a881c82c304cc0c1845502c22d54575845d15d6072c2108b550d82245448986070e8611d445988c5118e2324465923f25362144913848b0ece1d84b6f8b0f0882) (q (ReplayFast.packedGroup 6 0x5e452e8cdb08f629e23eac8bf24de07243ea8122941b048c0b2875c917f0684aa08ff890c3226493781c910c1229e23c972a91472a749168aa891330684091817921691f7637590128e5f1cbc1b1939a8e631c540b188bf114e45721ffc3252aed0d461a883ff0e6222644518c090fba30ea451d4f7031e228c23d83dd27223084bd949d788f6127419d881a9147063ca7b81230b6a54d47058c9f2326315a44cc35107fe1e2a2a7c54f01de4b82398c35107fe1cc2430cb6d02451cc69678b4519fa2c821ffc7310f064b3c1ff8c010f064b3c61587dd82d64cc442b886124b61f748e3476b820e1bac7a643ff87fe011c3c1860d259e22643b59247118a461c998879719bd1dae967876a9133170431292cf1132491c0e688c5230e4cc42b58cdc91334b3ca9a8cd08ed71e5c68f4535a71a2aaa1ffc5c10c1a18943c186110ea6483c0eb83ff2a9e011c071844d0a924b3c3bf8e4f118a23242f98bc9230e214427093310a6a337a398d2cf0e621e0c57447318f064b3c58c87311666491c462918726622d0a398d2cf16321834308875303ae2d0c0bc84070c061c646d795251f2217cc34a86eb09d6275a1a8c89906a21e1439888a30ed61e1c5068bff181611ac6624b4781762a1a3b5c787141a1dac6908c24941b0f740c9847b18422832451c731259e228c58c8b1708d6332c09148a38e62228c3b58d211679228e9678b3319ce2d1a398d2cf0e6229744518c0b18021824aef815b0eba048a451c8a308ee0f7424e833b016a1a6c88a930d2221228e9678a5d0ed630b2398c73114ba2b8a398ca5d0ed62bba1a8c351187e1cc468d8ccd19ce33fa398c8a30e62182466c9247118a48fca7f9216987f32e41a88cd729ee302461f8731182d335e5978b570e622c8265cc351259e350c68492cf0e62338a1a8ccb90f0e0d4468894f3198a306466b8c0a998b4e346624cd7a45a335c6124d21a48e231468cd1871a2f4cc40914d11831e33f47058d11024616d464f919318b134466618d0b8e26048a67ed53502450d4665c8351164a2c545988ce788d6335e38a8cc286a3335c58b8b2306a24e3458d4cd7a45a4a7c59e84711985332e58b8cc116453316304874327a2330c4628715247e547c6014cc38c1248ca65cc7870e4e048c80a87191ede1c4ca7b8b22995302ec63947318c121c5423892328a0f1cc4283493b8e1626e2427c225109d221e1ab893a8e3f1c7c4434c9fa5ce1dfa1d5d3f7052a0d3411e83aa990f08f414a4c85821603ec5844c5d8e16217a62ac69b2ef131263a185cc988f183c486481590022052443c35f27ed213e6c796b48ebb16d4389888688a3138c2a684510eba163c8b493f32ea2213a12fc3d72f99094e12f8252916f142445b499b8256266a0f7c66903dd30f617697c0986f180c6934bfb8cb22fea5e0c1231781308600f912491eb335447a44f7a9ee13da60ac5c3299d2f9e300914897a7128490e4bcf8b4e37aa5e4c613188d2eae1598fca971b084cb774b678ace557a5aac16722992d4ea54905b022a457a5a8c609242d2d2e30987312eed2ce62a98ca4965b0bfc7dc4b1fa45a315a3c0c0530f02124a587c4112a56105a57ed393199912f625e91969147228c6984af19a1a08fc63e458b8d82162a534ccc5047e314a509c6ad0db51e263c4862494231bac7f349f5ad9e008249cc9390739279e48983d093c70b6476849db9c32018484549cd9c6e0184ab749b78baa4c124dac913079d26a6069942a933b020465149998072328a4c4c19100e607124b6c60f251124ee11293f712734d2c1cd45618ac24f0248ad3931491244e2d7920b2329228e9168cf6910f53442c2441b8b82106a42cc0612119106e1f2841a8dab1b54acd483182e63542417c0fb1cb120ae38589b2901b3d74805857f202907f60fe86ac900b168405246ed9f6a3f8c1308e82815b1bb4acc80ac8fb30bd424482f88f7357540e343a9a1fe425c1d4910e853303bc2aa8315024e1bf411e806705311e762f581fe8f1317840ff405580aa32223b3c05517d5171607795868b17155c37d452f90b603fc01041cd89c6153430381cf248e1d340e64047a59e011a0f6c23f26664c9a099c0f700c9011e0f681230266011c306919900a64e342108245185614bc3bf88c910a21e5c5348d3a8a5f1134235920f1a4113b60e5845588ea13b21d0c3370a15011e09181ed1a7e011c2dc8dd910e2496c22d8c2b248e1dfc690844d264107b69678455024607b46838b4302660e846908753258e014c29784210a5234ec4eb86952d4a48d2297d38d08a90e860918b43039e0e8430392c700a6156c9b994b3085a231c34a8d3b25265474b1b45298656493a1d0c60d08424b1c02985bf0ad64dcca5988c711921a5494988510f7a225c455806724820e8469d445582462d0c0f68d07255e34fa0f6c1ed02462d0c52e976d185511463e487cb24b6488c8e341ed824604cc69081ed0c1a048c69081cf271a1084303919900a6156c2168d3b248e11ac19588c926721ef434a8de3244110b63a690da87430cac2b581de83db048c5a189991a7d077e2aa80ef0df614d409286bd273104ce3c38123824604cc0ef8b6729ee2edc22a842103da2f543c1848b17a507b6091813303be2d9ca7b8bb708aa1084302874703da0e845e985b90aae4e0c93443a18246) (ReplayFast.packedGroup 6 0x3a769938a6498574b3c6154e97a59e2a7a73bc5c1287539662e0941a9c7b3a0c7f182671f3938ee7ee8ed302363a221f9cba107e62b7271cc7150b7a546271bc74d1bd7119cb574daf8ab61b1476246058c0a10826cfc047178136763078d469b2b0b9c8d54d61830a16ec8a943c1801200fc85940e18d5603821dfc3bf078135467a382bf1e85352e6a58e769a9b43047bc857f2195352e75082bf1d2d351e3588d4710d90d9600483648a7714ec35d4d498d623cca165cdf31c360b2c6bc4d478ea6362a6a2c2f1013e4fb25a2cb451c35350e7608f1f0afe3ca269ad0731e460afc8624d2fa0da42fc15f8f1c9a5b5f7c7684ba997523e8a02cc05903660f740dd96d09a5735646ae8b1b963643aa693c6330c6a56f41274d25800a6012690c2b30559344605182e5291d14f6340853c99e700ecb344cf18566035a037c05100dd33ae7438ed1023a4032665d4590dd648249a68cca99cf08d41198635298d22862ef88a0880f101c58c4cd7a172444c160906099971a2c2a14cc596da47ca65cd0971d4e09648304cada0ee0b0486446e981321ba261ccc39226d11fe1d9847e985b30b48994c61a0c244441338ea6989709341258633000a08da61fc24b049a003cae54c39a0e60b0486242d9a26641c416c8f20985b430c160907098432dfc11f8bae980314243744bc98cda22225b6c6152dfd081e9e9820696a35fd42e183ea80df00940374b45809a35e25a1ce511c8e15fc6d74b1ba1920c0c7a64afd8d6e0b86170947c87830f042d74ad98ce60bb475240c7805e047c2828cad018d1ba60179041095114f629e86e88fcb1f9456c4ae9806e5a121a5c2b306952a260778bbe88a3117c2284a7994f203ac0788aac94f3294c0778c2892174eac5bf47e5a7562b72392c0eb01e22902228c46b1761112e18c86ff0d3602d2151ceb91daa15fc76e40dd8b82063c0e0409b8f5a03740d0809b259e0a8c22592c719c633cc0bc816512161f92225c2a30f5a03740d0809b0566114454780b91da2112c967872519c527fe0b2812288a306840bc92cf0f061144670417582ea5f1cb4949e38cfe40424f0c2d920ed0a8e06e81a102f20a8a4ebc2cb1f45270678b9061057e42e24b4d01113c63e8a485c49b1f091f9618f8f7c8f5b03743c381a102f21c96091845182ca3d72225c44b27c90d469ee8a5a81bb026c06e87e50f5a1c941a880dd0fca2c841aa80dd0fca0d4459094f71812026c66684511216315a228c0dd0fca1c941a88b2129ee11443a98c09199a11cc0e589bf1382026c829808b0682056c3bf831f118a43ac70d92230dd64b4cb6b8ce9007e183c2b1490b88e60cbc4ff4909892e438a228c7e501ba11446044819904208cc02281c68fb711ec24e47258e4a0d4406e809b121220643ed87ac92131c940e580dd013620645478ccd017209149f185c718952066392881906a11f4e67e8c088e4b1c941a880dd01361f4c3f2ccfd06a11f4e60494f70f5b38f466c432d84360cb47ce47258136037451680b916420d44be781228ac7158c275974125f10d463c580dd81360d443c187250fa620649c68183056603743d686df0fca0acc06e87271512313405f8f309033358409147dd8d8a3c923e9c7d3271a048c0bc87270fb91c963c18725271a33f415986df0f5a048c39388191ede300c05f8f310306037240cc2b30dbe1eb4a7b913f0e2638f466d47e581723c922e6c9690b991c96091860302f20acc393938d0dbe1f74591890912162b8c58d87ad0e861c4c2da8cc3017e1f94392844d1e621a5434d8b1d29da0374b25948915e51f7615986df02d652dc7cb86c30d8a2d3a3b5c19b282208123aec153271d112636186c51a710d4604d8351271a1704224860d0c4a1d742b487dc8ebb0acc06e871b0f2e1d6a38dd2cf0e351d6e3758f2688934b3c224471b817202fc555470da0ee3c9c15f90c886a34b3c58c95351685026e1a8976d01360d4423a896488a32bf467b40ed9172206498f409b8f160d4404d878301d90916239929081db1c6c2e092cf08a25d94543824519ba1c3466f810d03e203b43b5471ba59e2c640e592cf16da2d0a228cd61008d026e1a887870eba0d44091809b2bbe056c228875b2a6a275a228d5df02b6048c301871a8137170404d845119fa275e0c18a9088a3048c393845081371c9c09184510e4e048c0e590151ac2333c239809b212233ac3868cf088a3072c2289393296240523edc47708ea402238dc1cb0e3607a23eac47709391d763c3875d0fa72c8c0918713295d1d763c381230e4e05e40b594b71f251d6e301875c8e37481c3e9453f97a6135a228c71b0eb61f6c5a8435186a2114429f878314f2302464a87d513ae297466c85bd00064da462b49d793ae1f566668189034255043ea8cd9039e1d342339373221e231446389e125da4a6c20082ff076114fe2288351259e29e46718c01259e33840b28603034205e4574853f19a2073c63081e88a7f1834308875303ae4c3c6d785f31f2214fc3754ae982ca06841f48f8494f329e41a8442d8a9a10b253cd527008d283640c98128fab11e43ea499d918e22fe94d933e90c30014113899c8fab11c488747318db255d2228c3510f0e1e143ea84511816182450644518faa058c398952722ee4e34b068c3508a230e23eac8610faa22fc09181650342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a6434b83fd0ef12a065408aa1a312048a540ca2725762c5a467c5fd0b664a82433c4e10cdd1f1e2138d228c8b51145138a81119e191455080fb255621c492d886729221dfc0c087c695431bac9558875108e21cc911887124b616ec2fe886702c63d9494087390ef23fd42ea935a919f289c5408aa10c8b075c23c92d90af2233c32295412e552a8654085fd15422cd492381cf0e9a231494584e1108615d40914aa1944e2a042fe8ae9166a48b45508b2a95032974abf8aa501c62a0437592ab10e2496c2fe8bf7248e520480283db18d52a0655286eb2afe038c5528a5d144e17f45748a81084e2be459b4a81954a55fc52e847b15f62c145408b06960b297423d833f0fb644ac87583db08d60c9457b4afb863e582459b90eb026a402a57cc55119492ba658b8b1d154315444b34867a55621c492d88b910cd29d658b842f16451916322857894e74aac43a929327fd25ee010857d16d91e461d196f3073d01c6195824312f603a4072879100e1289e0bf944493e72c04517931d1661279611f8471211926e66388d01064e2aa24bed151299225ea2a9c0ef0aa617f44f2497b8ab25552437c86f1a551df63a3877d118a488c976923f080125e607194ee92eb4aac2dd89b90e1625d24bbd48115ed25d643a8847246a1a54647491b98b64ffc636417f8c2e05fa02cc3e700b121360978d44906f41a4692482b824630aa413c12b15d1077e19581de87230e9c1c845d1802e38120d8c039036113fe27f8df48b8b0b1c4ba435d84aa246a1adc827284107962848836807f08bc1d2803f05e505fe3c281e510564aac43b889710fa1f0443a884710e2496c2dd924711721de43bf85d50ba21d04226835b12ee0f840bf833b044a28a44708a9311be075c1ae417fa55621cc8c392230b8a075c20b9459024630dcb36817f094e21346238a72909b02cc18f954d05b619bc2a495668b8b4aac43b889710e221342dd8a9319320cac2e29041139633ec071917d19f125de955887124b61de43a4874b0baa17f4a4088b910ee225c4399187244629844bc8977144d0d6e955887124b61dfc2268779248e21dc44b887d0f8221cc911821f06b60f540cd939112f6141c4be833b044a27cc4728a298aba2c124f9c5d50d9a048c4f9969492fb0f54955887124b61dfc22693910ef21d2c3a085d5248e25f418f832b14e925f69558873230e488c3ac897d0aba559c0918165186e59b498280b9106d25f69558877112e0d6c4728a7512fa58b455085cf13f925f647285510aae2a8c550860f22ce3e5a4bdd2ab10e2496c3bc87490e9617542fe9481248e21dc44b8873230e488c531897b12fa289e195855d291a559c34b869910d220d40918c37116e59b250ec3251fcd20ae95588710bfa20aa508c49b1fc520ae92d924711721dfca40844d192e2844354845729de20ac62f4a11843e55fc55280e317ee31aa415c0e317ed173e415812283cb1e1450e8b0d0bfa284495d85b90b9e0f841128a27065607945104a278676289c30d94e310fa21dc23887c1112e0a745104a278c2a15442ae8a2714522884511860f09d611c423c81d70ea6387c2f94a118bfa28441928af9166a115c23c8c9715ea2bec2dc84710aa2538a57cd24711964a0c2dc89671bb215242a88af894230cfc2fe8b49166a115c5084b4988d6491c46592830b72259c6ec85490aa2327c57ccaf92e6a2d2407d925c95f32be4bad8afa961b28743c28c6907aa087c95d8a230aba1d9443e88770f82225c4468af706760894582c32b0539287650e8319063e41cc5078b04943b1e1450e85fd160a41c42fe903b08f2075c3a9841728b2537c586855d0eca4104bdc887701c6225c9e2962d0b4258045944b0d944211c4a7185490aa2289c66592c11451173e2fe8b0d0aba1d94bdc88770b9e2bd2586ca21194e286a582c5fd1f962cd4b048b0512ce301c20985490aa2023ca168b0c9f97115c23c94ef0dd6325c0718d5902463f2c64890a315f52cd659285b908e2538c2a88557166e4b0c59a4a1d843e17f4830903b143a3d7c583503b8bfa582481d80b90aba559caf386c501c603bc59a917d166d418623d83d50fb655fc55281350dd64184b04846b161a15448a05061aafe038c5528b371922048a1aed061082a105c1ae82a520ee00e40108057040d41de11283e12d6a083c38594bb0e6a00dcaa5507386562872200c743039e10bc20092ee980f0cfc1a084128803485cbce8401069a1c2c35e829f180d418623c82250676328c8df9060853b1bf437d86950d7a0a74bc982fca0e328745008b0487ff4c641ff506d9ab2092c830c1992789416e9178c48a08317f405c855d27ad40eeb048a22a017154489a4fcb99222caa7cbc4eb0abe45f499693ac8387170c0e14f93ac762da27c8c18f228927de96789f684574b3c6844081810208aa7c3c10b020a01747c2431386261df27a1c2b31e853e169c8936f07a13dfebd491589ebf15744b34f43855219fa3fec7fd15a93c967bf90f50afe43f242cce1f10b1224610a948b112126b62a889ac9e471b0c18f86f89e3b1c4c8704f0182b62a640914ef9a6ce37d48454edb8d362b7a76acb910245070e1ec819302e6021c0e14d4f9a9e01346ad4ed38e861d345dd4407a59e059420346058c021812762c74d08013a9e2de8b550e3255b2750d3a10209) (ReplayFast.packedGroup 6 0x458c1aa910702e2303401092a70ec910ee1de85fd15ce45640b289b30fce5204438887310ee1c2c3878717184a2f7c92d9223230e225c1f0834112ea023c61b8c0d077a17f43bc85d50e821d2c0f3802f1122155c05f850917e210ec37b489192c2256c4ae8c1d196219ec4fe482f8d365d8a3b2c61b0aa2592c60f46ff8aba30c2135c23f04d51a0e32086470dce3e7a1ffc3ff117118ae0778b388a1b057cba54507a9f2449c77a4495842e08441ce444b8c560bf21dec059288906de01d81b6840f063c1028459105d072619196991fb106de102852f1c0505566608a9c80d3497c680405980d201641f38a8c80b3081c0e4815500ce016424a83bc80b3072424d80690392055430a93b70bd6016403381b682ab072424b81c909360554034818f040a081ca7b844b0d523a247ee8121202e553c80d444b82aa07240348207021a0f8c46a43bdab5e06de0db8154839307240aa84992cf50d762868fe6839301a40c7820501c6055424e81230632456443e87c10392019c2ae8126839301a424e81550246456443b889710e6488c30b8785276e07242fe81c702b622140f3870b01724dec35e83190aba1bfc2259562836f01a4a7b818f0eca1574195887d28d6038c7da84e7061602b47e1415580d2063c8c9806929ee081c0db80fb0a0e063c30a889102aa0d740dd96cf092e06d40c78615276e53b4102920d0bd6015c0108059006e00ec24d8c2e86bb0d7424c815500d253dc10381b701f6141c0c7861529da08149068057010e170c4fa435d82aa01a4a7b8207036e03ec448873b031e1854ad7807b010e170c0e097d9077a243c1ae8cf304724dec31986371be207fc3998ea0877b47743418c1482ab055424d83bc82ab0ef424b8069040e06dc07d93b70bd653dc0aa889091ab4edc2f58155831e170c0aa81be9123297c531922d14c10ef6be4806881f701a40c7919301f6012c03440fb80d202341de849b077a125c07d41b98b724da207dc3bd00d253dc0c782a9036e1cec1038615276e53b41028b8d0bd603ec375889111aa06e446b83530d5206f487990d1056a41f246bd1dd0d0a1ccc9c794c3029123569bb8068912317c42f0955327f21dda1decc9d00d106de44885fd00d2081c39d812311b60ef40c783e325322364a7b85b311aa0f8c24c818f29da081402b92ff02b606dc0b988d71f22491c47148d987c653dc24e844d0b6623540c7807b010e170c97f815b02e21dfc46288cb11ae461c94181ff298237642f881d50e16217c475802091af038c64885b3118a232c8c392830b06186c6ec84a70a92235c29784b72d9a135246bce0f15690ef6034818f07c64a644488069031e236c64d81230b66081ca7b82a9068a235c1de94f7031e0aa41a288d707c623540ff819503aa4bfc0b9807b00410ef603483e3031e0ef497f48d7842253e446b43bd80d22244a7b83bd11ca582446c43bd80d205cc0b88891031e048ca7b80e30a5e0ef4648960914f5236e03483e32f91235647088e508ce327c46a489180d20f8c64e479d8f3a2a442178a848f3b1104451472f8c2a35643ce806082ab53b4bb082050c2a2e341a991dd0d0a1ccc9d081548c8b085c31d82110c9a1c8c1ce45398c7e1fe4ab0450791b6238c91688de877b32445514207954217f40348207077a11eca7b83dd29da14e40c7980f0c2e1e143ac820501c649bc0e481230b6645644399223230e141c0ad81e70b06127424f91b9067602e44c782428a0f063c23d820529ee0f74a76920d27220704b44836b0c96366427b43bd81fe53dcb608a84840f01a40c783dd01fe11ec10280e324de4834a7693910bfa283c10081230632081c8ac8f8710fa14bc3e086410c8e1b9c7cf8549024e019c8c54201831e05cc100420781fe49bc2f7818f08f6483410294ed07ba4e44a7b8f870a5e190425186470dce15042a4896711c908061ee92fe81ff0f7464e40698c2e1e2c54080ff00d211e40eb94910302080207fca81255621d494980ff02bb4ffc09140ff80d211e40eb873b0ea6105c1de82a502ba2a049558877112e21f43e08cd501fe1d6451389a51342268c2ae948d2a82555c121833b1452038c1138206877b057454092ab10fa1f041de8a7302450ef651380ff00d211e4645855d12f20ef20aeca81255621c492d80ff0c8a289c45c8a8280d3057439d85fd144e2a042dd80ff0c8a01a42834699847a4e8a283ca8325922a1207fc0ff02bb4bdc09140ff94ba03fc540873b144e01a69558877112e21cc911887124b61d642ae850700d2491c4d589a7136d01a6283855d255621dc44b887124b61d640ae832b248e52344d589a70d2e1a643bc824307fa1d2c3a480e500d225f2283c55d255621dc44b887d0f8221cc91185fd091e0ccc1de80e301de58b466941e9a90206f207fca810e764aac439922310e2496c0cd847b0c8a289c2fe88db11ba520452f80030a0e2ba40eb8753261e1cbc20a841701c60d84054920917ee2a2c3bc80ff0baa22444ff81e903ce02cc538833b0d9a5e0a538ca71035e0b6c0bc8f948d1b01b419b868c936f1de44db83fc8af30a942bc4ae9a48e2a12540cae91502289c2fe87650aba21cc8c38d172f722c52574c645144e33f450f4a8194ba2a02121d2d510ee225c43e87c110e2496c2ae832b077a090c1fe49f3a0da27ca1fed48d0656)) (q (ReplayFast.packedGroup 6 0x441b4420388de080a3dcc76508e24eac575479588ea293a3c9c32513c91de665b8ace87971d0c38983cb292d1d960c5899d25791d2e0768bac8e9311c4572474196be1bfec0984712536231c9e846f795922d646228b708d2f11043d646618b7a59aa329d5a716e105d601c817486c3020c03b819d00420d841e9400f8036003c003801702d109967d382639c7a09941318e8c875f1a6c1d7462b975a2b6c9ea8a448c4f2eb498f8b688b9f4bdc5c98b5d2a1628da2b9cc572a6a2df22a9c5510aba2902299c5f72901123e24d848e8a1b2bb43308ac6891f11bc11f97e688cb16e439c88af25065ebc30e43fd95da305c0c48471079b22e4463884725364f848ae436d9ece40540f18edc848716e490f92d083cf3d0458441a7847e11bc831416999aa23c20afc2f305fa0a9c36c41298a4a52fc29340e9877a53ca072c3d5073d01c616990e68053079409185b30bfa187439d8759005201c40e5855280e316cc2fe861d10e6461c998855d10ee225c911887124b60ef44a8894d04860caca4680e901ca1de434b85d50e961d242864029824616cc2fe81e50c3a5eb40f281230bfa16cc30e8873230e01c42c1849f034e1cec1b687530eb200a450083bd12aa0ff2014c5fd0b66187443991870b0621dc44b883d24460ef405c81e70ba65b9c0148a010ae500a62fe80b90dfe16cc30e887d0f8215741998129009e00a407182b310ee225c43a9293108e183c1e6932727fe14ccbb7935e80e30ef439d81a7024616cc2fe81e50c3a21c492d8873230e0db40b288d702be05a40ad8877112e21f43e08875108e1d642e79327091e11944a2807088cb0f8c112833b08c9123e2fe83bd03ca048c0b2815f02d216cc30e8877112e21f43e0887124b61cec3ac848e8b9f17f41de81e5034e048c2d9861d10e6461c1b6855d10e2496c0b288d707c6056c43e87c101720ccc3dc457393963042299c7352c7a5df2038c94100e1123e4a4894b00e10f368be83cc88cb11943b041a783ca048c2d985fd0c3a21c40d381cb1bf9069e24782b30bfa048c2d981e50c3a21cc8c3873b0eb20ef40d38583093e49dc4ad83fd8aba17f430e8877112e21c492d885507f9069e39d848f056617f409185b3034e079430e8877112e21f43e0887124b606843ac83bd02d2057c299895f12b601c62ae83fd291a1a6c0384533919e048a247c1e5024616cc2fe861d10e6488c43b889710e2496c1de85fd28ca02e4247855d06661bfc31580e32c5a307c8be8c1c834f079439d81230b6617f430e88732446461c29981651276069c61b84a70ae6173c1f096b5109e4fdc19d8225007200fc24e91d70525173e1de85fd0b9e073c0f3949b016650aca408be28ae7048c2d985fd03ca18744398533034e488c31383e10ae5189e1de85fd0b9e123c0f445cfa9022f7a2b9c1230b6617f430e887124b60ef45d594648a67048c2d981e50bfa1874438925b077a14cc0e585fd0c3a154e6fe88708a67491c573437586ea2722286c6fb0dfa194c434850d106a160c45b81e6879b0ef45f785531825097e2fe937110962c920d3c875252621cc91188712346072c0b2818522de069cb3641e58246097c0f28f7f079910ee3079754879b0ef48c48a4c83cb048c7bf81e48193033c06487932c55079609195350246097c0f283cd077a254c4a7843b17b6022c82983e7068237c473c8ca3008a0084229c18d25f510ee1de88d917f90f368c483bd15c629cc5fe41e586aa048c21d825f02f20f34550875307e20ef42fe8ae329022f6c00183410bfa46c44399187186e21dc44b922310e2496c4d987170e1e1c2c0b283bd129a25443ac92cf0ef217543a593352cda114c5f6844703ca217c4118c030f2a155ca424453859e3dea1e6c25f02f2048c1de87271ede26cc571944d15dd097e229843b02463dfc12f436d86ae11dc1ea88c30b9e49d212fc5b3077a17f437b825f25ea293a12fc3e30b66185c1ab847724b2230c939927503264c1c2f683cd28725e9c90585470c3a2954438887310ea1544299925b230e211c3bc8ea304be24e43a08a5b1492189c34d836d228e1cd45258c5d0ae51bde1de8a1902ca26cc955870b10ea44e49498def149d097e1ea8357127211dc93a888704be006caeb45cfa15624e2229c6f70876235409183bd0bfa173cb12876511b2114c4a1808b06823012229c45907c616cc229808b0682325c22688db29c6152429891070041236e08585670d05114ead2894729c615442ab8be508a62f8a46cc5b3194d1d9622c85b312ae25643b28bdd01160d0464b844d29c615242a8814701ea304a3b2c95912ae1a6c19289ad182603d48be82768b9f10ec46a81230b9e0f843b283bd0bfa0594995948117b91d961de86618bfa520456f45cf824616cc2fe843b11aa187443a929310e2496c1de88d727fe048c1de85b30bfa1874438925b11ae26cc4399187186e19842e7816510ee225c91189550eca1c3c18f87790baa1d2c99a966d005e02fc16d8cb10d2e1be246bc8b915c9235609184e51efe185c3c283d508ee048c1de85fd27d61c2c2e7890507aa0d5c2d9861d110a21d40ad884707361cd412f8eda912354d46054765877a2fbc9948bdd0102213a37bcf7f024510ee0918f7f2576048c1de8a51087654d45ff443b877a25844ae81230b6617f421d83e308b2) (q (ReplayFast.packedGroup 6 0x48a02dc49b00b5017e3298b7c80b7000c0af80ed07d653dc08495a500be016c24b901b103e1a242e18d5482bf290c0af425b877a29b463e832b0a15057e0768003092e569412d815e81db000c07694f707d503b600180ed02120bdc1f540ed948603b21b6d0a3153503b624b80ec83770bcc17a81611c1a4ea41a940ed802e1d4c001878301da10445878855103e173a076c01700060fac584875301da56446ae881f1f061a2490488890d1606ec90d841503b21ca43a9917505ce23d41a941bbaf360da4004818d047216bc0dd835281db048c31385ed002e000c3c1875306da0f2c12695af0496473c319863f000a151c07683af05d22d4a313c00310aa005c3c185cf82460db41e5c5cf21462eb21b6c5b5005254d46538ccc8333229445792eb2506456431340ed8e5208e442f844a802f005c3c292b10332166c52180e325b211e466a94f714ba000c1f8836d016a0fac35f84c1190a58ac95184b5024608bc07682fd0c061af41e581650bfe1f9c632891d19050f2e1e58b008d7f005c23c836d016a53dc52e800307e21ccc09180ed0e8229bc35f8c648e83048c958818124ad1cce5808af508e216de9d5812286db126c00b8785256206642cd92d908f233540018a5d20da53dc1f5836d190a58ac95184b5045e0bf43d2808306a50db61b6801729ee297400184792562060409189f30b6e329c9808bae881f16f4a8d812286db048c0d2c7130b6a546200bc78500060fc400b812301da06943ca8beb11e65eda0d2c123034a2c041f1953518b106960d283d507ba1d2457941a58246185cad2840d07c61a5c43e40eda6f2242a00bc017024603b41ea81a502ca180ca98976d1edd06960d28ea71741069630081a516aa2d72076c123002e000c07687e70fbe424c60c40ed81da2dac5d78c2108e642249d140ed8eea1d0200bc785002e048c20786030c2e03b41ea83dd0f5a1ccc3ba8b23296e54ca076c017024603b4025836c81db000c00b87750f420f8c0768b308f43012c1f54775834a048a207c40f07ba2b1c23a87e4881f012c20741a588ea4eaa00bc003002e0f541ee81a506a21944330877517b64f745f54775a07231644798f068cc3297c9ee8a6e8ca328cc5ac946716fd0d465648a1b15be40e458041a5802e0f54328866106a21dd43d08c0b02c6069468c87ca8f43194433087958fce048a3bac1cb0e4b01b407585bd22e50d463308651002e0f54392835114991c961ea81cb236e2a440b1847513a11986328801707aa19845608b6b1c722d72330ca3714621984523465189361e1400b847707aa0f7439286508e93048c0bc944e8e4b185c3d6872506461ccc23a8fdc8e672b8c2208aee8e4b287c2208a2e8ca32b3450b8add158e22cc23a88cb234a53322ebc1650b6e5edc9ab87c923464e2c3ca41a7942e2b3c0d38ac68af3293c37f8a5a86db1d241b6440f8fca2b3c2378ac6881b4eac58043c18f2628ca1d7ca3114721c945044017892e005a1b6d3ab15dd0c1e52386ff1471080e080914b16a506ce083913a8127041c2734061a7562e8200bc49b002e0f8c3c2800300c20e241c98411054a024c0d9830706a6080a183d55b049506ce9c6914b178d024e1f180030072556c04940618f0a000c03081b304075694101425b9aba406a101d01b1f061bac4449636836701843c2801707c6000c1018d5d1bea048c0d9838708220b9c81641b3849a092c3fc8d591bea0e8c1a6825b060e06cc0b282631ea1096e6ac824b047a096c183cb53271a058212dca17075e28e2101c0030f0a005c030938d07c6048c101838728421044172830704b606cc0b28f571cf609747a943078f26096e5a996f5020d080e1a987a508960bf4b1c88dc836728bc3dc8a2080c3000c00b83e30f0a56bc4ca96c902be121c030812282bf56947dd8fdd060e3cf2030c9952d9256bc03083870bda2352030c995271a55142df95af06de0fc415982fd05e6057c61786bd0f4a00f4b3286511d760e8c207840d0f26018431185791686111441191a9044637e46d3857f1c010186312825b0bea156c1e58bcc802f126c00b87850006185c25f81230366018473c824b0212452c5a988cf189a1c9c3c988d90f5a11044488203153901860d980030f0a0fac39381e7002e170466a861700c21f340df95a5119e21f40c8818d1c76008402080430782477426d41b380061e141f584bf0b8206d40d980610c2e233cad280172a8a5b24091872710fa175c8da803b04723e347c1917b06d9175e39395a505fa235cb3e968d007a15f43998f8d27420db62eb8b7f16f21e845bb401783b6005a030c00307d61e142e08775037e064408486112866018425f88df16a60db2084c1090201237e1f585c1037e0644308943300c21f34b5988df00822d4246fc3530f4a112c46ec0432dea44ea46cc727189a29341018a8291af0bf41bb967d06d11dd600183eb036656bc25f878503ce335417b87752396005caa280212f4a15f4896840f0af25b242ee88d5a2f244ea2ebc44102d6224455f85d71d710db6393836c8af31844b0690f6802f005c2bc48cf946629bc34b8a5e90fb2dbc6288bdb272631621b6cc4d06da1e4e3c98a38902b18dc1b44311965e2bfc5168aed047e11bc98f832301d62054188485994b2305c1938323047e11c42d88e2110b12156126824b0c7e) (ReplayFast.packedGroup 6 0x29a47058337019d09a68ab87e325364c7a132cae714a24f5460642638396108c23787251649096e5548c25103a34a2041c49b010509265f981852cbd080e5688bbb0dfe2e8a041c083001e080a121c467066e3f7210ec46d08ce2d7a101c49707aa095419281a708d616dc61080ce8107003c04141d9a7562eea0ddc337146106ce5688a3b15822d82076c46728821624a664083864a020c1ee849701da2eec9b58adc81db0c940d980ed036610a49b58acc83672b445ca85bd1da61c54a8b4083892e069c04180ed88d6438a041c25501da020a0d3c25501da2e8a0cfc62d118d0676b5f8b3a83332ebc5d0899715b905862358fdc82130c8c11f80ce81db08fc23880cfa11a35748794083975e2e8c2148b9280bf0c8c51c405b97ae2eb437f8ada802f026c00b8d31084e33da00bc441085e3362007c00300be0f5452e80170f06016c0b0800f0e1603b40418243117a2bfc7838be8810711945be405b801e1c2c0b0805f14ba0f5402d808281931ff44d8408382460324084808322b22214438816724b658fc5ae40c98052032496580ce82034774774405b80b6017c52e800f067e005c00186d72eb6034c53b82fc80bf04040b0800f002e1d4c00183eb0716541c3c1805e8203058400183eb001e0e2c00b8395072e016c19f8753092e1e0c20a81d7020256bc6fa81699c7a098c73e82691f550586025805a801f125c00740f98e962da2055cca7165d020e0cc8ada801f005c0018783015629741ea83dd01b202ac3aa805b14ba005c19f87530006003c1da921b082210548ba82a705d2076436995a30c8209240b48083027e05242b395d2801f02ac1ee83d500b6297400b833f0f06000c0918179001e00a40648165019e5edc7a983051ead033e7538c0881933154590400f82f21d4c08480c9001e05242a4946910ee225c34d934e801f236c03b8083001e33540ce836102d2472c1dc815881931d4c42f81090a96537c0bc800f19aa0584067875310be066466a80e3025e1a0c06480f90ea6069c9bd841705ca067a0d3c2f1033f3a4c39e8b55114a2fdc5cd40cf819e2c24064819d2c4506665668ad50e323a7a0b0c179104e2c2403b80c882132e7c7538ada8157016c19f8cd5002e1d4c42f80ab1e7604240eb845729de321420b84150d7603dc1c3890d2c561dcc17e4109802e1d4c0558f3b07c6379402d833f0f06217c001805f0212486c208841522ea17ac17482e7209a0e8c0bb955b0072067c0a4835323ba5aa2084c3e300be048c1c3838902020934ad78df5049618cc0d34101a9be048c0808029185e02cc0848e1502bf329c60b4109965e123c576410183324c9a055c05b00061e8202dc49b002e1e0c02d83d507c6005c3a98003020202ac1c5950700bf0edc02f40ab892e005c3a9885f0202016c1ea8de506de000c08481d720da10541c4835f070e048c3a981d7082e0a9c66a885f0eb20fc424394ef0b4a4ac42d085ab02be1dcc36982e920b217cc055864f0a761a4c12d869526f23a645be415f85660bf42258dc500463e9c40691f1043904261f183ae8203125c02d81010716005c38583d507c61d4c0018411082a0a7c0eb876f021235746fa902c8213048c08480290622059462788588203125c02d80170ea604040eb8415070e0e241ea800320da0f8c091875303ae105c0078cd510be37941b7875907e20acc24394ef0b4a4ac42cd81810b4216ac0b0877305d217644868c2f198a14ec3c980231752057c01e8849120601b43d1862a82bf3e9c3f6866302bd05861b782b3090e0bf4225804300462ea47d38447104646a4111865f0cc640c2080c12300b6005c3a9885f06de1d641f882b3090e04048ba921b07120e1c17e844b0086008c4068fa7088e208c8d482230e2e057e33290208203005c02d83e30ea6003c42f83d500061b4c1018411082e46041c385ef02be05841258101037659240d94203802e1b4c02d83e30ea63cec007885f07aa000c17382e902be05dcaad80390496080c1a983c1111200a41b6415f8246057cad78df50496069e3fd826482bf048c61781098782069c315952f170d016e24d805a81272d649b18ac880b7016c1ee801700061e0c52e809301b103b662b8af316de4a5c5ed40d982460edc084409381b2005c02d8a5d0f060f743858093024605e40768029074205ac1928f568127036400180170ede016c3b8878307ba29743858477024605e40af802901260e867368c0882bf05e452e870b02be024e1d083b501250e862f68f59236a5b54296415f96ba28dc6578acc81271c143948f832582024a084cb6f25ee2df206cc0170ea6217c02d83dd00061e0c52e83af00b629741d096390006005c3a9885f021201743c18003002e1d4c02d8477001e0364bd283dd02be0b9c11c90a107973e0c81643a180b6297400b87830ea6217c1ee800307420ebe1d783b7824600a45f48aff117a5eda1d7cb5914662ddc2488b7c8743005c02d878307ba1d4c42f847700060edc90d85ed082245d41d782e705d25e9c7fb87bb01da00a454783a119d10ede00b878300b60f7423b8003076e0ed41d785db0bba15dc27386eb1f064824444868b1696150c26783ca875f1d4c42f91750da60ebc27391eb037608e401d83cb864a1bb21d7c2e705d2057e0bc8c2f01db048c0768adb1796534c5cf40ed8a66)))) (q (q (ReplayFast.packedGroup 6 0x308c59d869b030a16f439e88af037648141ea81a902c6336207dc08302ba043407d81a7001e06cc96a887124b606b41d7824507aa4dc49b98bdc835b4b5443a929315ee06b41ea891a83670f741f181a10bfa16e40d9937117b648b45ee41b38366212c5ef41a7a6520576041833f001e05741ee8365034e0db45dc43659242247c5b9827b2afe2a9488e80e308d62de44208d8516ed09ee564963b16b1069e041801702ba0f7400781b915a216f434d873d114a22bc92d92831bb22eccbad8bb5297232ea0aec00f034e0f8c0ae8b7d17722eb45898ada82bb069c1f1800f02ba2dc45d1936b159d05760418017034e0f8c007815d16e62b249b985bd296a232c38592831bb22ddc36b80d30ada228442f415d8106069c1f1833f001e05745898396834f0ee41f5415d892e0c940d3405b86ca0d9a00bc083067e003c02d873b002e31bc64481cf085e05741f183d515fe318c3549373118a231c976929b1d8a4e8c17f890882bb322421787ac802f003c02d873b02ba34c400b83e307aa2d5c5898d1a802f003c00b415d801e016c39d8083067e05741f183d504f610bc9b58b2f08d621bc11f8497213909ee59d86ff19fd0576007805b002f1cec00b405b82ba0f041f183d508d6016c13d8add16fe2ebc5068cb280b7016c5be427b82ba11ac13d83b68897155c5bb427b82ba1d1c1e083d508d60f8c225827b159d112e1e083d50b7205741f1846b047e0e5c9d192eb114a4c9a1e0c15d07720f045eb8b9f1c722b6a1e0c5b90782108e9b48b7e878316e4429936916dd0ee6025808282bb003c5b9815d07c60f54101415d801e2ee40078bbb172a2dcc38a97312df1020e001815d0f060f041dc8083001e112c21183d518ca10bc35489648847020c0ae83b90782003c211844a88af108c1f183d515e9112e6388c5b03660f549ee8c528783000c1e0426584ca2cf21e0c15d0f060ee40ae80830782108c1f18123081a062446092de881b119c20644238c2e107604d842f084e3162201c4671016330462c43c18772057430b8083001e31c41e0818924ae048a1e0cc7115ee0f8c34b8c528773000c0ae8083001e2dcc1dc825f16e21e0c2de83d516de56b45bf43b982ba1e0c041800f16e6119c1dbc90b024503b61f1878316de03b45bf425f82122dc20cec3b707b60f9c597415d80060674041800f02ba067c12283d50052318a122c00f04be0914637425f877a06b41dd8df6835b314c5ec8bde833f28cc5b9862116f905760ce8083001e067c0148c6f26e6231c949815c833f0674041800f14662dcc5be95dd22a90676041800f033a067c1f083e307aa286c57f8af715ea2a042dc81ad15bd067e001819e848716e412f419f801e020c0ce819f04860ede57f83dd18c5090e0d983bd04860f741d7d37115bd090e9b88bdc8367316c1ee8af6833f003c041819d0106003c0cf81b3048609161348c5684875ed40d9cc6f077a16e42ae976917bd067e5318a6d14be0ef4a9e8a48833b000c56483e302122dbc5b98b7d16e216e4a568719024505fe488812282130f7420e408381061e0c0cf810907aa0f8c007824326d605fc0fb819c82ff06cc0bf8aa684870f541f1825504861d341228b2f08ce1a6ca6f9266848b0ef49b8850c84872cec2fe8976833f042400783d507c6090c1cb82450b7a067c0fb8bac872f1d3456d8acf0b7237aa122cb131471090e5dc8a3b15a22e8c2dd9801252a5e52084c49b021105865dc81f7147504260418783021205840078243077a026c1228249884e4dac590424596762a9c66c869b00da16f40b187cf0e79090e0848161001e090c994809b07420dd421382491641090e9948b3b18462b04553410982c2020c007878307ba125c12183bd013604242138ccd08ce1d3434d97e924cd04261de8cff02122a9a121c243072e09140fb83a18136109c60442458e9a073c9b8809b048a109c66643978e9a1a6c1ba85b926e2499c2338a4e86eb026c2138a8e848706cc12181f71845090e34d81bb0e6e1cf42dc809b19fe0dd466c41bb914a22bc9f192831c6106ce5538a9310ca29420b0c0830f06090c0d9816103750db69b58ada82c309541f5847b064a05820fbc5b90d364dd4bca41bb848606cc0dd8b69148a092456d41bb86c207dc56381bb00da3a0c2ae869b1fc213445084361942e58ec51841b384aa090c1f5800f15a22ee451d81b308f6066c10280e30d19090e00783dd092e0c940b081a68107126c041416b8c06336c38c816b2805033e54e8a2f10222a42041c0830f0a003c067824307aa0d841ee83d50c2e1eb41b6842726d629d21b6cb3d19b627ac4f6806d02c60cdc5608f571d06100c61243618c2e2a445548269884e026a121c00f019e09a41f1831106c2125c12a82430b7a067cb93930a833f067c9b9424384862cc21b0c255167a16f44dc4311953a28bc5898aa884d3003c3c28083019e09a430b84970f5a0c442138243199d0c46680810988e20422134c8a31521099634b8b16819f020c3c28617001e033c1ea83dd04ca10bc04d42658c2e1eb42208b1704c71d0c34d85bd2a2a1cf2067c0830f0a003c067410984aa0422067c0cf07c6098c21783251fb5098e24b82630f2a2c92131c30504aa098c1328b8d2691098e0e5826304d10c1651186ff1525033e30b8255092e1eb43ce842f0882) (ReplayFast.packedGroup 6 0x11ac3bf88c5247e5f5c9c68b2882bb017c0078785002605740d3820300da0874521823f9ff23a14b42882700723b3c0f18f5a843b01b41928fd930223a1424c899509be3fea101c2631539057600780130f0a017c0d3806b001e004c3c2805f034e05742bc85d70245069e0aa8a2116620cdc81c8ae52562166c9ec88c9112e22343b485491652182c312415d88f241b4a3d4155847e22e4238899080bf1e140aa815d1472017c5d78ba308d61dfc46488970ed24e345d3415d802605540d3800f064a0574238823f075e126477c41a795a22b3c2339373118e211c0d34155801e004c0aa820304c62eba101c15500d60c1a0aec06b14621d945234155942e2b3c08480e301d6290c563410988e20ffa035c23f0721004e0ae80b500260424007849d089a11ec0aa86172bbe01a40dd81cb040629bc0358c7084073c0481c8a6282ab003c101873b02aa32245368069039e40da101cb7d24722dfa0aec0130f0a577c0ad800f02120574226847b0246080c12d9253043a0e5c52d421d8b82087212dc20302ba11ec22695df02b6497c9c6825a8407057422695df06ce080c5234367889a06de0ad925e82bb577c0ad85c106ce06dc0ae8f01043a296c2358397a67a156c9c68c34843b073c3a6846d2cae2314465922728aa461c99e85490c4a048c2fa860b0aea16d4421858309f62aea0aec3670b8218440c9815d184a11d434d8dd32032406c3428dd4836f0d9c10e81b686cf4e449368db6843b05745b58a4708da080e99e855b2a590576aef815b02b906deaef815b177605769e4812282ab34c455390391845004e0ae800f002602d424e844d0b82184430b8155021201a406e818f2d9e06ec0db8f01220e4e3420e898d01ba396401c815b031e05c42ff8021039a216c64141b782ba003c08481550c2e004c05a849d089a01a406e815b043a31c2034cbdf17d62d64304842f0efa1eb2009c1b702ba170400786110212080c06e818f02b65b3c009844d0e5e51ec34d832500d23c0454e93390ab64e34687406980d2048a009c00f031e4edc8ea97bf241a1784009960d0209080e0848155036e12140078203181a3064a7983b0840711c4314956e836f05740078109036e03740ad820317462ebc235821da4be048a101c18f0b821844b678203064a08fc1cb4203a3aa24b4b6684670d3644620dbc00f02ba05540848b61036e1264b2e41b796be1704308800f043a27320aec1550212003c0ae8767016a06dc39d8c6f191210bc30480b5001e080c2268366840757e42b98122836f063c5be8b7f16e6214c5b795f902461134a09925e82bb0554084800f02ba1cec1018d1b182e33fc0db844d0763330409141b7831e274c4ea8cff29da3e442d8812315321c240ad8ccd038e06dcb0b42038406048a0aec10902ba2e8c5d68baf0bf63d7c51c415d82ba32dc5eb415d801e04240aa815c875f2e3484c415d82ba28ec496892f16c20c8c11f86150b863e441cbc49913b50556084800f03e2055405a965c80ab1cec02a4155801e04241cb83af039607c409183b100d611a40aa43b19a0253cc12143af83e212146af4397848a048a1b3c77d01350996304877c83d70c947ec41bb96fe28cc9e8832b1192225c9c6876916ed042600781eb0212048ca7b85b504ca02d40dd836686db329c60c4367824616d439d815e84cb0424007849d089a048ca7b878504ca2fac30087132bee4e3443c4265824616d40ddd38d0375042625f800f0212003c23a9698848b16d423a8243194e2eba121c5b504850426091849d089a091412486030396099481b94930211099653787072de257da124cb7f16ee181438986c12bed09160e485b504062a74121c69b01d906ee0dd820318321d8c60842038b6a329a0ddcca7149d06ce6538b5e835b441cb59917c8213343c40e8a9c81f7165c2d581c481db1c4ca1b93d0815702ac57f400f8006003a041cb3b04862b9a00bc6f5201d003e00b87830106005c07d800f021203b4091938d035705940e78603122217fc98a842d1b52130464141098f06048c235890a81db1e0c076812308ae100c1f1840c81db04245b880ed1591003e07d8083002e048c0078b7300962bdc3c187e718e106960e7860323324e342ee8911034a2c4c687842d1a2906962b88de9287906762da89811c6e2cc20b5c16b033a2c4c5d7419d881e05ae5678add02bb048c38985b5295903ee07d81230b6a4da207dc0170246003c07d83e307aa05743c183d507c6003c0b3c167034a2cf20b3c1670fce34020b3c189260105763c1820281f7020c00b800f01f6012c3c1815c82c73974704415d8246185c132879502d503ee00b8123001e2e541dc8ad102ce4f243c18bba802f03ec007816318de020c00b815d033a2bfc12283d518c6119c0c49373118e4a6c1d89293118a461ca598695296a048c0d4c70b18c606240e78603186e129c0d589a90ace2bc42168c80833b06841f18b1f0339058e07d808302ba012c0b181a907aa1a6c863874d165e119c9b99267118e162445f41a98492026a0b1c08301f6058c025800f16761a6c2de873d114a496c0d483d5117233fa0d4c33f07d62a943758a1c82c703ec0ae800f0772058c0c283d50352305c5898aec8353003c0b1818507aa5a6cb2b97ab2c76231c4528b2f034f4a6c0f6418581360e8421396b082c7)) (q (ReplayFast.packedGroup 6 0x21c443b925b112e1dfc446822881ab11c40bd40ad80261e0c05680e50462017c06a800f002623fc553846b06ea32cc46388c9108e200444b80fd08f6066c9378a0f019e081418c869b01c61be418a86bd047a4dec7c2870b0e7e28b207ec0ad01ca2a9c2358cb3118e4a6c423823106ea003c02f80d5153607b405a8a6d044a5c2c51694b327461a5464340e580be02b406a801314ba53dc23c8783153628b484980ce81ab004c3c18a58815b017c00781a7015a035402c819b08f649bc46888d329da12740678205241a0cec0ae8f8701fa080427b40d5946217f40cc40ad834e017c0728059061e28e4091801300b216e451d8cb311964a0c6ec8a3f0dae231c4238ca7146602d446988d12c3a51a451b8553044a5a5406a92c105ea03349e980ac834f017c0d3847714ba033c9948a30834f017c072805908f228e465b80ce81cb00a4518405f81ca13b402f80e5034e004c075878310fe2ee202fc05f08ee004c00787d506321e0c06780e5034e13b434d81f108ea4ce456085490aaa156c56d8bd1179606b436b84eb0f650396009805f034e06dc11881cb03e2079c23a877f0f062314553820306ea1d3498985890b1a048c301884301ca528453640e589c223ec47e88f908ea1dfc4648897118a461c009875905660c9434d933d0df229ac2a484fd0d7a1a94385865b0e1e2ae4364860f10be14944458751094e21a42c1867b02b60392118c0130f0629120dbc0130f06291423a877f2eda2314516918709ca345c54741a7836e004c00782310b7207c43bd887125a23764aca91b1034e28fc2a485530bea1b5c0d693ac8463004c02f8477019e08c43858745265212342ab8a3e846316e434d87350ef62292114c44d019d017e009878300bd06de3bd855d133d017e02f80b5036e003cb3d405f836e003c276822900be2eb2114c471039106de0098783036e2194a498a44836f28e422d8a9a836345b42ea845481cb003c1d280e504624eca0ccd6c114a10646238854e82f71574a7140cf801e1aca030c69f2201004e0678061001e004c19d849d032205ec3c28225036d0646007801306761f54067417b801e004c06781932531053e1128539029e591a067c17b019e1e120bdc785001e004c19d80610b8201e418840cf845201860c8806100260cec00781b1019e1f6c0bd8b2319b658ec605417b801e004c19d8199019e1f6c0bd819100c20c1c1828c24860f05ecbb6817b033206c40c88061167a0c1621382958c2e1eb2067c1b102f6064403080130676003cb3d80cf155106c60bd819103320184009800f2942185c3d681b1199e336c9b988cb244e4e2c5468c0a8363109c6809493151a30920bdc061001e004c19d817a83230644007801306760184b3d8cfd15210646007801306761f540308ba10322226456e419180c2003c0cc80130676291c0c8832b21be0244a89419980c2004c19d800f0e7659ec562417bacf6291a042c199177501860bd8060807f089419d800f074a0c1caae8d8f2e6e00fcb45969480c3004c0d88225010a01843c2833b001e12740dbc1b72d0655d49c69664836f0e941ce8d8f078e0f141e1803913b905ee3c280130676003c24e844d00c2048c0db95de810b0184009833b001e1f52030c01300c2089404287850676003c29c9647271a05ec1828013044a0cec007862f2cfa5994ab041639ee241bc2bf907880c31e14042861700260cec0078295093a11340918a6702c6026c030416380c210bc0b1925e852b1e1404280130676003cb2e80911cb102163c28085036208a60098089844a0cec007822922020224b2386330ff2363caec4229844a003c19d814f82f6556c651869d0b7e184426180891b1e05dc0f78703029e16ba094c5ed02521042113cb9308e62d720e2c07d2cf106c63c281b1271a048c3938de30e2640ca0d8c0130d2a0cec007849d089a048c2da80ec810b003c3c28013067618442e094f703ce01e418881c5302a0214114822723964e34be1809125324b3437585a10c461abc8164085801e0cecc0a85c100f2184465182952c8e02143478691036256140c68021054a0bd4179905f2d19071600780130676170403c8311038a003c009833b0b8201e43b04311844a1d8203cc0790b010646009800f0b8206440e2c2270512071c0e2818d02f90646007833b062206443b04311801e4a62187c46b14750c1e1d2815307390c16002899884cb36443f1426382aa2cc212dc155165d08fe09193a51e39069e1b08a3a80bf1dec2ae88931119004e007805f047e02d43ea8013093a113423d825b0e760d440d380692a421fa44669039196631c212dc651159108fe007821d8d364014986900084072a9c516963b14b105fe235933c82bb28ec9b58a1680d7491c5b0405f8026003c02f80b5093a1134035815d02fe069c00781bb816a59ea0d3c66114de0994531417f80be02d4007849d00d611e40bf8bdd18ca40e4530417facf62454537415d889a003c5808af50c124f4446288cb24464bb491f922727162b7c23c8af7245a1004579406b8f0a003c02f80b5093a11340dd405f82ba017c00787850026069c035832502fe01b47ec9811047e126479c830f1ff505fe54e8a9308d61dfc462923f2fae4e3454b406b834e057402f800f002601ac188817f0609069e0ae805f0f0a004c0aa8b31164a) (q (ReplayFast.packedGroup 6 0x12c034803f0f06020ca49976d165d021605a8cfe810700fc3c1806901062ee4009833f001e02145d687db16d2012cb1d8ada810b00fc3c1806901062ee40428013067e003c0258adb0b7a2c4c0438b7c810b012c041803f0f0601a4009833f001e2e7c5dc8adb132e2eb43ed8f928107004c19f800f0faa01a401f878300962b6c0738b690026003c5d6847301f222e45be88c7108e4a6c91a93a30d2a324a034c02901d202140258013007e0cfc00780830fb616e4034814f16c22b1c65988c71196211c941805f1bb209ecb9a8b64829f03a40258013007e16e4034928f15a25eac4388dd915aa5d6c0b28ad681d3004c19f800f01061f6c03480c988ea11ac5b040858096004c19f800f01061f6c0a74083801e01a4042804b019203a42fe83bd0c2e46c44838875010636449ac8c0c8193004c007803f067e01a4042804b2e5611342dc877f118e232c42392831bb203240b2c55128d2048a064c5b90192017c0b28b771766021c5d34165ae6a5d6c5bc40c981925d6c56b4085805201a40428b95024653c45c940698052004c19f800f0faa01a20a7c08516ba03b69a28acc80d300fc09185f701ce012c04286170026003c076806916be2b1c095c8b908e2310a034c06908ea03243bc97350ded03b6113819881cf004c00788a6810b00a404240dd83b60a947f64085807e004c19f800f2e56113404286d72eb61bac2dc877f118e211c39e90df0de2448a042c04b010903262dc861715aa1ff445440858c2e048c2a5871916aa032201fc0130f0a048c042812b001e0cfc01f972b08f611e464284bf03660374073814f01da06940d540ed8026003c01f972b08f60cfc3c28479190a12fc0d980dd01ce053c07680850246059c638412b801e004c19f803f2e561e1423c8c85097e06cc06e847b01ce053c04280ed0246067458040e780261e14091808501ce0594007833f007e5cac23c8c85097e06cc06e817909821bac7c440e781da003c009833f007e5cac23c8c850f0a12fc0d980dd01cd0216076800f00260cfc01f972b08f232143c284bf0366037423d812b010903b60078013067e00fcb958479190a1e1425f81b301ba048c226847b02f6053c076812b801e004c19f803f2e561e1423c8c85097e06cc06e847b029e11340b540dd81ba39640c785c11d52168c045878902565f42073c0e7164506ce31d82110c921cc207ed187244659b42808c3680d703f42dd861d10e2496c034806a81fb2b449b28ac68113072cb994069af52492201fc1b301fa004c19f800f0f0a185c24e8123089a022423b804b007e03b403486030aea06dc0e7874d1966231446388c91086211c44b805f09c24cf4192869b0a921be435e84fd169e034c305852a836f2cf4bdb8c24807f004c19f800f007d03b62da8cc101da497c0b2971880d331c4034963b160106760ce8b3c8113012c0098785024616d419f800f093a11340d980fd011206ec0db81c12eda2c020e0d7b704c506ee091824324be059457a949315bd06de1b68bea836703f4009833f001e06cc02581b7007f089401f96832aea576cb32955d01a655aa0dbc1230b6a06dc2118bba836f024c009833f001e0c9434d823f21b905ae091890b009605ac0ec41b380260cfc0078785093a113409180fd08ee06cc485841b011106ce2da8245036506b6237826525ad0186009808f00c1069e1a68359080a58acb6e419996ba38bc5cf40fd81ce004c19f800f093a113409180fd02f6302c025976d164505ee0098123067e003c24e844d01ce1c4c07e86030b6a1c9c07695f70de23fa207ec5b51742180438980ed2bee1a6c3608b6f2ed62e62073c1232a6a004c09185b5067e003c24e844d0e4e012c0bc94cd07e5012e025801281cb1974600409381262d640e88b72819f2b6c59d8269164103362dc979510e207dc5b997ab16b102d61348ccc815b1c2c76a4087844a4dcc463929b0e9a119ca5692670e161a541d5405f8b7a4c9a009c05f001e004c23d81990939004e0098783001e02b4072805f010e06ec34d825b0b7a1cf44579205016a1a6c0aa930b19fd02d695881812c0d021e009805f01ca003c3c194f7010e11ec9c8849d019e0cec34d881b01fa190432389e92bfe450a043c05f031e004c3c180e5015a003c05a80872532318a043c05f0026003c05680e50f0602d4067844d0efe23148c3818f2532004c0c794f70f06003c5be898718de262cbe485c3220e48b404381c118ae056c0b88123004216d4301858303aa216c2c284a703fe3204073870b039a50ac63e40b5831e53dc0aa89d513a633fc235933d0aaa156cbe485c3220e344c6868087258212dc42d881f0d1225ea02fc0130f06017c072817b019a069c00780ad05662da45768c231af60cac1d08cb3118a23248c387bd112e06b45f480b5044a0a747ce855b0fe630dc09141ad84aa08720d3c00f08ee1f540ccc0cf06760872066c00f002605ec0f380e5015a017c3c18b6912de0cac0cc8c231af6073c3a683a1196623144648c3b112e52842e19107038615d43018be92452210c34d933d02e2138437c85490ab6008435e8c33019a1eca0ccc0e500be004c0bd878316d213943e9417b80261e0c07280ad00be003c60b8471039206ea0aec5b91326171c93340fd833611ec906820529da49bc7c382010a5d0396056855d2b2a) (ReplayFast.packedGroup 6 0x4b3c0d1802919564b3c0d1802929ee524c5fc40d5862e039c96781a3007e0354abf8bf881ab4b3c0d1803f01b22c4406a963b1955036606692cf034600fc07381932afa2fe405a80d51956180c2ba81cf0e9a595c462884301b2138465f8455116229fa073d2cf034600fc1ea80d51956039c0768bf908f6442a076c0e310fd039e96781a301aa039c23d876a81cf0354441829f019a4b3c0d1803f1956073c1ea8bf901ce03b465f846d0e9a32ccb1d88c516224bb40c98405069a0f3c2d49411297a151a076d2cf034600fc5fc8cab01b358ec06c8b1081cf220c6559411297a11b4659963b11962c44913819301b232fc30985470b2e16a42ce89132c32515453f40d9a59e068c9fe835514fd035606692cf034600fc18b92cf03461d5c5fc976d09ca2c42066c0cd01aa14dc5ad40d588ea0332008c44d264203fc00840cd81aa036401f85b9170603b45ad818b019a06f434d932724ce057445285d50aa2155c8d181fb17165d1c5c440cd81b2039c56585b9019a414c0ad80f317021c0405a40f3819a022c06c905306822494491845902e202d42fb94e30a9215440a380f51715039e06c803f170603340738b5b01db03cc06640e78b724a942e488ab115e205c99392352746019c0de8695047a113a06cd44501ab0c5c5c740cd819a0c5cb3340cd862e2e3c0d1803f170616e451a80cd0bee0352067d16b03f1033609181a2816b048c88f40ad8d8a02ae9678d3680c7018c1df4093887a10942188bb0810f032c27787b281070ef404d407588ea2d8a035c06b05ae0b5476c406b9d8e0b6c7d64061856e3af42bf8efc80b30b3c1618f770afe42ba01fc05907ba0f5401f800f0c2e018403583bd0bfa32340438bd907762fc2035c05907ba018401f800f170a2b2cb1d8b5b01e6003c030805907b606f40fb8a3480c30e9c01f805907aa0f741ed80290c2e01ac5b7825f16e6067c212806106c901ae0358029063606e402c83db07ba00fc30b81610156038cabf406b807e01641ea83dd07b600a40418093065e01ac4dd842501d901ae5b08b5d084a0cbc4dd4059805201d41aa806b007e01640414075807e0164056806b819a5b0202cc06b08f6066c02c803f001e081407180cf00ea02d45c28acb0c4228d205ac31f016a28ec7a18dfe816b0c7c05a40cfa94201aa055caa500b200fc06780ab15ae2b442a8817e819f2dcc05ac46b0e9a0a8418940ab954a016401f805f114a06e45fb8bb480d701ac23d819b00b2003c102881b01c6283c1a28aa5024617dc648948116f101ae01f80ab016a0d5403580cd8bee048a05ac0ab007e02d406685b914625b1451940b5815600fc056ca3b16c228ac09140ab8bfa003c5d581e8813b3fbc15b8e44810f48ec570408396c24d14568407586821f6a01fc03f08ee01d41ed972c80eb11dc39d800f00ea020c1ea84e524ea230c9f5872110d608da041c07508ee1cec007955327f245d4673857680eb01d41ea835707360e740ad870b010501d603a8a5d024617dc1ee861729020362042c08505920b5c7f240859f3a0b447d64075810a1cec3a98a5d08ee003c5d581bd00ea2fb45c09297160502161aa803f88ee00fc1ea835724ea230c89c849d0e161ed41cd815b01072214091403f88ee00fc1ed8083010a0274043826d079205e48d08f74813b020c01480ed14ba2d72043c03f01060f6c0bc89bc810b00fc1ed87d48107528401fc03f0052003c52e8083146a2d6c5658ac10379020e0078345005200fc52e8087001e185c04291a72aa608cc9fc97590082048c406808305460b6c04e4087946e2dbc5ae8ac115990216042832d01b10216a378a3281074bdc51b40759f4226f44c281751d0a099c12c90011d5e3eda034cecd1da20b24763403f87ba11dc01f849c80c30c644dd404b9c822aba01fc00f0689004ebef95511a59004623584711745003e043804b002600fc19f800f00221f6c03080850f0601a46bd80ab002600fc19f800f0fb6020c3c1806915da25bc6118971039e1d3465988c525da461c03a80ad27ed02ae0438013007e0cfc00780110fb601843c180691af6021411297350096020c0e580ab2c761d3492397ab122e24645a688c510ae181c976807527ee0e6c385815b29be16140914075844a01d40d340abaeda2cea043c03f0022004c19f800f0fb6012c030878300d235ec04194df0246021c57f976d17d1021e34d80872616308a043c69b0c0615d40e597b716761d3492397ab064a4cf446288930a92210c37c84e10d7a13f45a680d30f6500460258061010e02141128013067e003c008808f1945021e009800f2e56020c091804b007e1e0ca6f806900c2004c22680ab0efe23144639187108e4a4c94d8b9100be31bc63194b327461a540d440118022556cb0b406180260cfc00787d50106012c01f878329be039c0348087001e00fc009833f093a021470e87530e3e0894430884f0ee21dbc17a82a7081241640304087810e5db4055408782be2fa2042c04b002600fc19f800f010a1f6c041878300d2061404380cf184633646bd8f06810f004c19f800f0faa0216043804b010600fc3c180690026003c067809b010a02d466c93731626119ca5988c718ae03a634a929b0d325ae205ac1890026003cb95844d0799021e0418069007e1e0c04d80e70096021c1fe8c08810f))))) (q (q (q (ReplayFast.packedGroup 6 0x16ac2cd93a6802b0dbc00a419b86de10f414a419985ae0b6c77141878dc603520c2d2cf184d05fe00792db016905ee71193971b5505d617591aa82d70bac13695ba82cf412c16a8f0282cb420416a8f2e80d701ac4b44161a01a0b6c76b415f820204fa0aec0392ee5055633f90248033006496789af042a085c498815512c6020c220842713f227640eb8fec82ab006496789312eca13b4473414f842a0844b4e94f9016904ae17a8aaf0169006600780b50256055410a821702c210440b28649042218ec0a7801902ba057c82e82c10db642da00cc00d042a085c208864d0c9200740058019042618ec24d89df0752271a0b2c43f084a27aa0a7c2150422003c05a8aaf02aa04ac32685cb029d05860aa812b001e02d432682150422085c24c8aaf092e172c1bc415582aa04ac24c800f016a08541088aaf0422085c24b816082ab085410b84110256003c05a815502ca10f44964165842a192432186e72192192410986430dce44ac184909e82ab04ac00780b5042a084410b842502aa05740af905d058242dc24d81618ede0de20afc15d0256003c05a842507f2126c887415d8256003c05a8425042a126c85c4155842a003c05a8211155e04ac3b7814f9d7e10d2095c00f016a04ac3cf8649042a190c37382a108d64342095c00f016a08541088499092e3c12085c5df2a1104060068215291503fe9fc8233008203a207ac24b209a312c02e903d155e146c0a340db80e639e40e340d781b600fc00d8029172605545b7401b801e0f9c1a09053011639e400d80d71945036e96392cf19c6003c05a8b9f013610ac66c80db29ee302206dd2c7173e4b3c671800f016a026c2158cd90ea60d54666818b01b615b430782f7008e5fa430180f50eee03fc9fc96b720a503fe1aa8ccd011a03e4b9d8c5681f30f9c6cd40f5811a170c385883f0d2a04040c3952481b74b1c9678ce306aa33340468b9f08e6003c05a809b085633642e18ce90d8a02fc06d877301ea03e482981c7046a41ea07cc00f016a5e7c82b8ee109323caa07ac5e1001e18d431b80f51be2453c1568fec81eb06fc0e3818d092e456a06dd2c7259e338c00780b5173e33a405f8355199a0234239818b0396026c2158cd90ea6036c8f480f50dba1ac458784991ca64fbc67740f58b86003c05a86670ce219ccaf6922b0936125c0df90571e11036e96392cf19c602345cf800f016a026c2158cd90ea61ddc06d86690cea19dc83d95ec81b7003496389bf259e338c00780b5173e026c2158cd906aa1d4c3bb917105ee1ca438280f52c823fb406d8497239608d4022942681eb003c05a8ce90d8a531c006857b0c7e26fc13b91cb0d761b9473785f281b7003c05a8aaf0932590205cc2d5208d007e00f92cf19c9007e0c18cf7003e0f7466783e718b22e841de8cc91815007e1aa8ccf001a007c5d0800f103202d44e180b9181653dc1de818f055233dcac28f050b82186205cc01f18b233245d0401f801e0d04829808b003639e405c801f01af5944bcf40b9807e39dc67b401f81160d048298e791945006e14d97a10525004600d94f7007e003c05a8011172a2e8c2dc801f07ce2dcc34d9327065e086c45687f704d5007ea7b818f253205545b940118036063c05c8011003e4dcc2dc92992fe6231a00fc01f017100461f380b9003616e406b80110e9a499c00f869b16dd035e05c801b01ae007c51b40d787ce02e40c794f7001e02d4199846305420aa41a28497215902e60d085b901720f9c9b4825e817300342e1803f1252063c64e92991f2228e45b8844d0aba4cf200dc3e3031e4beca7b800f031e0aa400d83e3016a464c8c583451936141a00fd373118a4bb4233800f016a10941a783fa8037063c1f1817325fd005621e809a801b4b3c00f80150216191c31c800d13f6003c05a801b0dc22814af98901097615946d7401b803e005432386390db6281a006c00d1a1624dc006c01b017200344f740b9803e042c32384a30c821b9c2b0401b8c72005427c86470db2007c32587230216128400686c12be65bd4a3b88e92bfe0a3c87e400d8c72005432386d9003e192c391800d0036003c05a95fb055a44fc86c82c31e6257cc06d401f8f0a005600a88db03cd005608584a1001a129400d8015001e048c00f8c8501ae03e41de88ff0172157c33740b9801e02d405c83bd0c8e18e450180f513d210ac36e87dc81eb003c323801b01e903e6007800d0036035c323893d007e24ac46980f928d221c492d9373125e03d63a980f481f3128425285490ab219bc49a401f8f06005600a89f7021615943414015801a007c00d8015077a56742fb83bd0b7224cc8ac910d10ea24bc42392f1124e087c39640f5855a11e46fd40f3a00e15fc7fe409d813a278a076c029013503a677a82f90169039e007831f0169036617491fc81ab0bec23080b4819b11d422f8c1a816b039c06a80cd062e3254a9a80b481ab0c5c06a80cd259e068c06c80e719422c4407680d5062e039c65080d9162216f40748a7f01e60c9c0de40f3a59e068c1f0812a81d34b3c0d1841307c2325c2388479117232ac46380e9296503b65fc81cb035a204c58540e7819a4b3c01481a281b30c5c06a80cd259e068c06c80291941036606c80e72e160c5c06c80cd259e068c01493c317f1039e05a81bd0b6a38da06cc317019a) (ReplayFast.packedGroup 6 0x5524099415d801e19f41c3815f02d208dc339849702b905a6007893f235619f40038041026606bc0bf415f801e24fc8d5867d016a057c003804102665a840b44183901a0a8c1618fcd1eaa15fc7ea405980b235d20bfc00f127e46ac33e80b502d3126c0b2cd750246016602c880c8267003c05a849b0265057e007893f235619f405a82370c6a19cc24d809d055e04ce091806182660a8c1678f2505b63aaa02cc05900c23aaa0aed21b22e904ce8728d4305a63e3c897857f227d03eead98220810b02148088fa3059a3f6a07cc6b700410036006905e81db003421d40db801a1b5206bc00d0639032600681e0816f00348c8408b801a58aa044c00d2b01021e00691ca8103003425a407f801a0e1203cc00d0d3d01ce006937e80ab0034754404b801a459a014c00d0d990086006864e803f0034010401b801e2eac05a401186aa00441a0808b07ce006c24e97c90909006e006801f00220f9c04590a706823014007801b01ae1d4c22c802900aa40f430785630dd6003c02580b480ab00441a0808b001e02d40a4813f2a9e012e18f8fe6805300340089053003e035c0b884e508b2022c1a08c0501f2472c010838d1fda028c0af401b801a00441f3808b214e0d04602800f016a1e1430885c12b122af424e807912e61b7c00d8081031a008429885690c46102c04e401f86de0d5400d801180960684008801f04be22e402a801107c6035c46388472c3a048a00fc029003d015639d801f8306007c00883e30096003c05a8c5719121b0c21f8be70245007e00883e30096003c05a878301ae00545be40118096007c3c1801116fa048c02a804b130e170c0468355193a4bec0e380fb18c62fa40ad80731902592c2b3853e80e7072c23781810c0603c49f7947f011231f42c387e1281a067202ac04b0022007c3c18987001e02d42a485c3011a0d5464e92fb259a071c85380fb09ae318c5f485a70cd60574b1091ab1d362f4c23780870a62351c8f5849920fa434415e912a8023170c014801100962d6401f8b71003e11cc48f818b024617dc2d98575021a22e446394e30b2203242a884b30c1e2de406d8bd316cd007e02a800f016a01cc24e807f0b8256244c486df033602dc076801e816f116432280b680ff00a4025800f016a32244c38c4901da04cc45a84e5040e496cad293d080e7012c5bf818312d62df202ac18300aa11dc226804b001e02d403980291912416c9e8407396fe2df45b8831f1172232444b858b1e46023421b8b7680ab012c00780730dbe562403f8055026600445be4133801e02d4014813280ff012c00780b5007e0592039c00f089a012c05a8073007e01fc0b2cb7d02675824637407f801e012c05a85c12b1239dc4c4812300fe09240b48165131901ce0c1800d001e012c02a818f055205fc10888191896116475481690b2e01cc0994169816e05a40d2849d089a012c124812282d3012c00780b5030600a464486c308860c7c874416588861c4c66140b7801a02dc8b1815b02e2008404680fb03060d04025800f016a05940148c890d86110c24c820722522fa4234846f18de139463141658246012c5bf8b7d277a036e2a485511b6102de05b8137038e05940ad800f0682206402581230eba1c9c1bc801f1102315a064c1e5089502de00780b506822064035404b811a012c12a800f01b6379422c83e3038e05c405b96cd09fe170c97d91070b4216ac0d195c704aa003c05a8cb9033205a40648e748347003409d831d2c4105a612a800f016a06640648ee304b23bca064d6bd001e02d416a82c320ce40fcb148d9d250d02de34d80db07c61164046804b04aa003c05a80b72ad208dc31a86732242444416d82c51e320b8485d40b78096126404680db07c6071ca0f8255001e02d405b9111019230fc6ae9085057a42ea064c08d01b60f8c02584992232084c1038e7709ca032207fc0ff21060af486a40ff85ae0b1482340b7871a02dc62540db8096126c06d80ff011a0954007881902d2318206dc00d0096126c00c80db0346114c18e41a38096023424d81c7001e415a0b2c00f2b12415a07fc1650d3603fa0b2c16502d309541aa81832d7a4774025800f11ee023405a849b0932071c8a7816908c20aac15681db082a3cd43c241698096126c00788f7250e1dbc4c280d682cb0954b5e804b001e23dc0d382e102fd03fe02580ff011a012c12a800f016a126c40c8165057a0b5c75694bf21750596025849b001e095440c8faa81ff095400780b50936206478c82d520c903d607a82d8819335ec01480c881eb059416b82db1dd5012e12a800f01fe023402581a72c5215b40a4404b801e03d402583e304aa03fc8cd80b51dc2028cb5e82ac81ff03d402583e304aa003c673808d02d103d612a804b001e02d407f83dd01e903fe00780b504aa012c1f180ff29f204ac0d181a7a40258a425c85210a3641520d1c25500960f8c00780ff011a0d4a025c04b04aa003c40c8459046e19b433983ca8097127412a800f016a068c0958ee101460ab431a863d0d42243c12684770095068e00781a30dbe0696ac4878483471dcc3b7876d093a003c0d180d708b20e7424a8a57001a003c05a94f9179e4bea07ad5af01e9068e3b7849d001e02d41b7837910f64ee43ae94f881db003c05a844301d9067e7b5904e8097003c02580b4833b)) (q (ReplayFast.packedGroup 6 0x136a079c0f3008234440ab81e71b8219cc6c68dcf056e371c0b5830b1b7d03ce0b180f306ca373a0b1c39102af344433f8de081e752fc6e040ed868a0b0c1ac408981da410c16a808880bb017416540ed9a5e0b0c04440a7814e0afc1618f70814f3de416a8f68811334bc77d82bd1dcd01766b982c91ad9000e00780032ae603cc00d806880b3003c0e383e1035100460b1870c8007000c00782012e7e03cc00d819b0ce603b43b9876f00225cf4044805d038e0f8402c84e880bb066c0078049008a059202cc00f2e7a066c0e3805d00b2021e0ab8151073d0166007812302ee016202ec4c7098a04fc14d805d010d022600780f31ae2080c1008265033619cc01086ad0afa048ca10936100b1021e04380a701120c240ee4011801e006c008973c82c7059c16182bd1de1000e00d800f2e7e18541328203040203cc0cd867301da000c0108233093a1dcc18f81631636386c0fe4163863e3f0c1618f1081e7003cb8a8011054e003cb9f839902c6282c3b79715068255c409184b101e5058ea5f800f2e7e5c54008828f003636f40b4876f072e010c0b14399a97e126c8248fb3001d03ce0798f5d1eaa0adc7ab42a1856a1ab41508edf0eda47920b1c19b001e048cb9b81631f8a3e9a1cbc2b52e7e1db414a42b58ee6148cb9f41638336003c09184b121ca353415a8162872337846dd82d71b9d0d161a28f16871b444c1638f168037126c00d43859bca0aaa1bccdd71b4a15fc6f343759f9e403415e8fa886db3ea481282d720190c562d0859d0afa0c521b4c5970b3601921b3cc2d06ce0b1416b904486cf434c15e908086a335441a84365857a36ea050d71519e2148c05080a506c31db4150434f8ce601140d440b99a6a02e4161834e86b340fc77b82d521710d5686b913d057a421a1a8ceb51d660af475b434f857a3bb207fc0ff18710d1677b82bd1dc506ae9678b96817302e477f41a7834e06ac0048814867f0b24821407588be01d219ec0112ec90cee01a971c85fb084c17e40f9842a03e219bc04110990cbe690800e833753e40cd432d892a006214cc32b05310a961eb82a4864f003c3c542498afa09220d1cee103450c762ef8fea8637483c22693aa8577370415d82b7058a389a15dce1b0576393218bc1770745033e23a80cf0efd0c56032801e85f705e443d411399ae044c81f82d72179044e15e82c520cd02c62f485e705f602c4725410180ae0402088c11102263ac408f8f368227046408943139fc23f942818fde86230fbc1ab83ec80d30c4403482cf13ad0c460348fdb05aa3e72187ce7f1d06095c73e430982ae0e7a183cf2f05a23c32182c3bd16e90bf604f805d003d0bee7348e670be50bae6bb897f1c7d03e634080f885270a14149409381260bac215841f172d0be668483bd17490bd655883bd14790bce8068ed705aa3ea2178c46b153d033623580cc85df4b3c2498d3e82233f8476b81111e7d0bb696785570aa234ca175d2cf19a10ba6967844685cf19cc16c42e58cba4782171c69300410ace1c983872739061e159818685c30acc79a42df8566600a16cc2b3239903761599548816b037405a42cda33a02d2006c00d0169003e00780b485831e4405a42af85664cea156c2b319950aae1598d4685530accada42a7856632f2152c8870169036e06d80b485430acc50941af856606ba14fc2b31e650a763ec80b4852b0accb0d429385662082147c2b31dc909ee1598e1284ef0acc41b426b856640f2134c2b31f31099615987d684c70acca6e425f8566218a12dc2b31b150936159899a84975d6c05a424985661742122c2b3250d090e77780b4847f0acc49f423b8566466a11bc2b323dd08d615991c884670acca04423185663a92117c2b3234d08a6a1580b4844f0acc47b422585664f9a110c2b30d710876159945884370acca7a4207856659d2102c2b310d9080e15991e884030accb56408b811602d20fdc2b32c5107e615995b683ef0accae041ed856652f20f4c2b30dc5079e159944283cb0acca3941e185660e620ecc2b3235500a601480b483ab1b3c05a41d185e202d20e6c2ed0169072611780b4838f0acc11d41c385ca02d20e0c2eb016906fe17780b4837b0ba405a41bb85ce02d20dcc2df016906de17180b483670a9c05a41ad844a02d20d5c2b3046906a61598236834f0acc11941a585660d1206fc2b301bd068e17e80b483431b4c05a419b85e602d20ccc2b30db5063619e80b48317217c05a41838dae02d2069c0d3016905fe53e801e82d337040b482b7056a37ca0b4ce1b057a37b20aec60d0eed04ce76682d11db103b6076876f001e19dcadd8133016a3fe476782db200503b600791ab01da19cc11b8045141602d40918183001e03b43398d4881db04cc108800f26f60574add86330c6a18dc0b4849902fe1d4c0769571082d05fe00780b5055e398a0b4c00f016a0574add86350c6618dc0b482af013905a6108800f016a1d4c076815faae202720aec15d01d2003c8d5815f008a08dc31a8d27055a02a47c184e682bb4dec0ae800f235612640af838d2a76003c05a95cf1d95057e00780b50246203415182db20625ff47b1415d801e02d49fc954902ba20b4765415d801e08cc0048007046a18dc31a93f926f61d4c0ae836908ee27120aec753001e5732099c00f235624fc33e815d27f2) (q (ReplayFast.packedGroup 6 0x184000839500ca3704036c1b91c3101960308001004a06b41ca80e500675a0470c402f805e197428485c5116d00960308001072a00940198dc100ca0844835859d0b3e16842c983031b2d01960308001009a0e546bb4033804a018402680010cee03cc2ce859f012200cc6c18095037631fc154827104661a4a019c57b0b3a164c01984d501f2361a019c4d10de23602012c061009a00041ca8025012235da012c0610002164c2ce84d709b6013418c8211004a35e401982bb196a0cdc58d4033835a5814727402580c200041ca804d1aee01846e082b7039206b42f485eb00020e3c20c83950b26167426b84db0afa009403282fd1aae0adc0078e071c5a09741fb803314c5019603080010b26167426d84d7071e370415b80251b820adc00785e90bd610646c68d531b9604541fb8e96804b06b4108857d0b3a1684045812f100e0192000c001004a379a019c33918cd000600080f30b3a164c50a81c109b604dcb8a402580020244079802502f636ac711871d006620a43d580b105765c54505810d00da0954047812f1ab656ac6c940b1801e386c2f485db03a21ddc713875f017d00960128dce80db08442be859d0b26135c26a81f900d9009600080911b820adc1bc8024812303ccab84025800217a42ed81d10eee0092036c0770115009600792cf1bc21d7c6a0400180c203cc108859d0b2602ec26d80b10122353c06e8001018232d46c3400181ba2d141b7804d004a36ac711871d03c620e44148bc1040e1f143db8bb702da05bc20f8001035a3ec40368b7a81bb36240268e2a8123164c2ce80bb09b603cc048828303f60732060c5db024617a43bb8d83040202fe9678d408163164c2ce80bb09b619b403080f3017e02c407980610b26167405d84db0cda03740bd8b43038e024604881b903f902fe06e817b168636240e38091017e03020e3d5e1039a0b0c6e040dd8632037205dc06101762b640e381e502f6037606e804d1b11079656c8b45178208945db841f035a06ec6e083f704060792112c5eb15b219cc01d85e9040e01346bb8285070e06a40dd8418840f0fc47158dab1c461c7441a87d106f6079670b83871c31071e03080bb15b2071c02380dd82f6013405840bb80c203cc2f485db0eee024400780dd259e071c0f282011a8234e405885e90bb61ddc9678d41009a05ec05d8251027a2aca100c2010ebe2d0c21041e59b0639340f18db481bb01840798091035a003c2f485db0eee03742108bd50402360c026825103ca389a100c1830a12397c3af8e46830735e43af8d8881bb03cc0308091018202fc05885e90bb601843bb80f31686030404880bf0ebe2f340d6800f009a09440f2817a817f2d0c72f8d89005e22dc32e8509009a17140bd81b91b8102462f485db0eee024406e8b43018202fc16d8d8881bb10845ea8bc10d8e10e472640918bd2176c3bb81c7017e048c0488420817f2d0c06082db016335942bf8d7c81234b3c05f8d41088635e2030c0dd0306018401d8091040e0a4c17540918af6024433b872881230374847800f00c200ec07980b12d1e02440478285259e367c5a18225035633742038b471ac9071e6dc8d8903c63942058d08f00c24fa405880dd030608043788de080c3018400785930b3a136c336857b0e52423ca1985930b3a136c0e3828707dd071e71a8225259e0de467040618b26167426d866d09ae423c0c180dd01e615ec0e3823b02ce273c6e087292ae6018471a80471b3e10c45ce42259c860e046d64203866a2f02100cdab1c3635cc0bd8e2b0702078c5ce41838afa5d8406e859d0b26060c26d8227037207340fecdc101cb35a46f08dd71b9e369404c81e301c9079609e834883070a040f2859d0b264fa426a813d02c7003c1a440dd8b3a164c83f80dd142a07040f284da81bb03cc2ce859302c6003c06e82250cda136c047971482c7052c2ce859302c6136c336857b0e5217a42ed87770f0d058e07982110b3a164c9f4906b09aa04e4a188dc102c60a14138859d0b3e16842c98d970616381a0b1c59d0b264fa426a813901e650c46e0821120d6052cb6a816302965b542f485db0eee060c0fe41638bd2176c3bb8dab1c36389c3a7817b02c502c62f485db0eee17ac7258db31cd6396c0588381212907f61818da283074b3c86741639c560e0467a40f381e6058c2af856d0bce16742cf85db0b26060c296867303fa136c56c82a902ce09c46e080950dd61a4a0fec1fd050606920fec67302ce370404a86b10d3a0a7a0c1c0f302c615b428d818303ee0a0c68882ba8307058c28d804101e615b4108857d0b3a164c26d81ef0576028c0c1801e83df0a040d24183ad0e370a0b5cdc102cf059c6bc82b71ae5059e16182b91c3505962b5878c81e7058c2b585e70bb603cc2968183001e1e32079c2110afa003407991d9220e0e4c17b40f3838637040e8800f02c615b427c857d0b3a164cb9b80f31bc2375c6e78da51aa6136c32e8027095220ec44782e50eb21d7c0f78de681e7375c108857d007613440bb8ddd1b4a195c07981651a2207048358dc11b8e0c0c6c641659bae13e42f385db0a5a35a40dd8dcf1b82078c37440f381e6055a0b1c5e70b3a176c2c985250a4e135c26a81f903a1055e2ce85931ad2373c16d82c3059e37846e08dc70ce60d6c8ed815705060d2a0abc59d0b26) (ReplayFast.packedGroup 6 0x3167ed82d31da103069c69420817f1dbc1c58630817b0e0c7be40bb8b3a15ec17140b787be478a05acca914c902c666f8555150d025e1da826f034d024612f80e881134b3c63b400b842e002c00e83168107432c15f8f2880f70224697405d86660cc401240538a365cfa01fcbbd0a9a2efa012c78b00a600fc0128a532eda28f2029ca3d00a62a5401f80b680a7014c51e87870b8218349c68aab0c0e00fc52981cb11ce0174543950507b248a40ad817102e61e5ca50807b155a299400f842d0d362a7ca9283570e1602d41ce834f22e90176a9a8a3c807f0bd40488a3d00ba2a7c04182f1007e1834b888549267a5c2c532403f80ba00fa048c05d01222a7a02ec0b1147a014c17a80972a6a2a1c306805d031e483cb88844d0a924cf495f8a6480bb025c02e8024812f28f402982f515660c6c3f380248123009451e83f10f0e014c04888c505e232ca01fca9f156628f401f81cf012e2ac49c38780812f2a7c55980970a6902dea498a528163297454a4083950e109c0414091a30e488c3a681cf01fa5ec4b368b91186e2aac21580b30e16129c114405d85ea183430a8a3d0312014c9ff92e90f921c2c92d93731d2e5bf429a81d7147a13e4303805d012218342df87970c4a2ab42a484e30a1e211492d93f525f9017652e8a9503121d4c0eb860d0b7a239c05888c708e2211c94d83ad274648d439c834d047a1a5438584151fda1e5c0ae840b0d7606cc37581a10b3e017405b40b194ba22e454a4097947a025c012891100a5025e51e97d71176211c3a38053147a1b042da93cb247a056c54394531d39024638d809081170d5404582c505ae412a04ac7530441024651e80bd1779022e656835480fb03b44e0406d860a31da032c06500da0b1c16d90b880db3bdc162838c80cb42f478d82c32225018609d9714807f4b3c01f405d89721a4a02cc05d05960b3c16a8dec809b1adc355812a807f3a5c2178ab2806710a42208bb0805721c422e4025804a003c0158a2f0e86173450b402b805628649678a250f0628b401f97868057285c96783bd144a1e0c5164025a59e2892006c28306850006006800104fe0092000c001001a0184036802b03b20a14143909b012a00ca015c001001a01b41ca8387009219e402c8065284208442f585e9005612c428c81c301a6370420c9501009a39347198e6107ee3a5c09081191ac641ac6d0404d8de639943af8e48805701b40d6800d072a0e1c03080650002508427c8b4501ba1d7c0268dab1c4e35cc70b802b1b2a078c6e0809907ee0314190837a809b0034036839500c203740328b450ebe0004a1082110af601346c1851701b6361c340809080db00040248679001a016403294210b3a164c8da90a1050a13742b587a680c30004024800d0afa0e4c0be400d8002508400681d9001e01943ac80c0804b00040ec800f2842179c2ce85db0b260d6c0ba8060801b01943ac8001284216742c9808b001a0a0c14080f2801b00940008049284208442f3857d0bb6025c00680bb00da0a6c263807d0a56028c00f406d80da003604b808b004a01943ac8001284219e4108857b035a1cac006829b098a4b3c8678e2b1ce21bcc732400d8bce15f42ed84c700fa00342954097811601943ac8001284219e4108857b0a2e02540d681d50e5601e496790cf1c5639ac37a8e64812b0004032875917ea02ea045c01b001e000401280650eb20124a1082110bce15f42ed80bb01160a6c263807d003e028c5fa852a8117019404a86c30116389a012c065000250842ce859304da09cc138909b09ba145c04b800f045e00cc01281e10306360a04bc001284216742c9827304e213742b587a700c901b600086790af6076404a8283017603e4727809700da389a04bc2d1011502460b28d8080cb01946e6857b2ac901960008049284219e42f585e91b9a016405884c521420a1c1c381d9031602fc0a18dc10832024470b80651c35024600094211b9a02c414381d9009242841c985e90316025c069800100920a1c33c80590121025e00081d9098a050c1088097196a38a40268d868163000402486791b9a0164a10811503b20a14058909b02ad04560008dcd284217a40c581150002131c0914165809a1bd46bf4143a842179c2ce85db0b260d6c0e0852a824716742c98ddb1bba1bd43778dc706b6378208ac001009219e402c94210b3a164c079c16509b900ce01280331689039600d834681834e343c640958b3a164c000835b03b202ec34e8094817f070c0dd80968177370415d84b102cd02c62ce85930ada5b6a048c32915660c8c63c4065a59e0192045c00103b20c6402494210cf208442bd857d0b260aec0128d830a32028c00f81c501f208b2036c00103b21af402494210cf208442bd857d0b260aec0128d730a32028c00f81c501f238a2032c3f71a450186c0583488003018400083931b9900ce6c182d11ae5009601281431c35009616782db1c4d0006030859d0b2600041ca802500ca136c0198a151c3100ce6e78033004a03cc0368d7302ce0b6c6e095731c4d01b66e78033000219dc0798d6905b6071c6f0403380c206b40008395004a00cc0308001072a0094036806100020e540128dc11c3207340724065804a0184000839500ca2b6470c4065804a000433b80650462386c71382bb05b602446b94065804a)))) (q (q (ReplayFast.packedGroup 6 0x1ac0089011006207140f981d90506013c0328053156d019615680538ade0452027c1d903e6004403240318cea00440f9803103b201241418e9b237615b4b9086eb156d00c6008806a804740444f08f26802312c433880110a2e1314bb3964d2842008c7d1973f03e657846a580b90cb2099c0188ec10162043409a83510ede013c041838301f500c605c8d4b2e7e07cc05382bf00621dbc8654031857e099c01887f10f525f4c7a3813501c900460f980530022006c0b484b103e619c428e809f014205d48be85130b2a038404f82150d62348410280791bca4d4a0b4c4b119d60092008c1690bca17ac33880530a3a027c00886cb04b60052008c4b10ce205a407382d9002105d6ac58015233204520b4c67100a612bc0d4889f03e502c607281f2813f17a42f1816880f316742bd807909b9014e258867103e608ccaf094210021012e058804a80270ad4009809f028e146c029826b01be1db4402817e8157075c055854d259e05d20fbd4bf0029012e3b7804b073e0d7c70841f3863e3f6a0e2d2cf038905a62f88360828b1dcc02c40958c1e02543bb406581aa09fc0324111828a0444012413f827e2d4c012401f803e3eca052cdbd02d21db40524195a0060b447fc417f832a05fa01fc189007e15449c6815683cf0dfc106417d833221040be4059833635bc02c82aa819f033c0d69540804b4b3c01241798d2a5f0a0b8d2cf02f1033696781708007000c06640ed800603b2006c0030019079600182ee807f000c01f4025800600920f0c0031511077600182f88357000c0d540938006024a0c2c0030309075e00182ec83ab000c16f40ab800602aa03ac00300e902b600180ac83a7000c11541cb800629e20e3c00308a1071600184488067000c01941b380065fba0d3c003279d068600189f0833f000c6994199800633720c5c0031a0506260018bbe8307000c69d417d8006337a0bdc003168105e60018c2882ef000c6824175800634f20b9c0031a0d05c60018b3e82df000c593416d80062ec20b2c0031a39058e0018b3282af000c5e1415180062e9209bc003177904660018ad28227000c1f740f78006331a077c00316310376001848081af000c5b140d38006303a067c00307d902f60018482816b084c10880b48013000cb5d800904723dcc1c3935d225a0b0205ac353052e01b2058c1512e6d02860008de51005022e00192cf1a3d02260e585fd1c4a07cc2c4858f283a186a040c56522f2151427886e70d02378a03fc0032ec901f6b85806c80f70c94036407781e2033a036d2cf000601dc0368be10112116c5ba407780061e1c3cb8003259e01ec5328c750aaa01dc639856b00060d2419586eb21f501de27c800300ee4b3c63a807b016a29941a4832b0dd603bc78885111e9101ee963807080ef000c9678b7480e3000c3c3405d80062ef41de80aa8017000c1088215001500867988f1305a2037200fca0b0139007610882e70dd6207c25e804a8033006400e80711e41007616d83068033404487c82cf1e5d0056001800b80161e2a009c57d03a60a82005c0190026032c06881630a2a146c00e876d0ede1b4436580150286183cac4800b0c4a165402e801f02ae09dc10783a30042077423f807e804302041888021048e1bac2cc401d81a6058c3b78019002a050c03b9201051a0cb400e807c80ef050c0698077068500762b691fb0da2379406880cb026e04b400e8315054101de321863f02c61b2c03c401d8ede034400e876d00ba035c29091df00ee135c2df878a80bb37940a882490745007600e96cd01420cb41f281768033050c1a38fb2802b0174058814302ce185cac480150032044c3b782fa80330174ac481430c2202c400c819b025605a4068876f0eda4794be3831f017900660a1800300ba56241f786110162006413a807b025a4a8c2cb80f702f2465c06b86eb01161dbc3b6824906ed01ee1f480d501c21dbc260817900ea0ddc1d9807a80bb02c400181430c1e05b43b7876d02ca046402e80bd833e3f4481a80bc823304640cd416d82ca04aa0b3c0030f1502c6001878b00065d940a186110006183c0b2819b025605a428d85210eda029447792cf055e5bd4058416581ca050a0b1d2db0285034e7d981428027004c0a140a1842e0282007c00f01a60d220abd7112e6d050e9c683268117035404580d282670004339838501cd025e1c38096824707dc0e140dd81ba44fa08ccdbd02d2098a08ac0030f1903e682882b7067d03de096813706d103ce0d28162806742c4129803281db4b3cbb8408186c63e2a00dc01b068501fe040807e806700cc3e38bc4801b00340e640e78d620662070c6eb0021037687682d31e51027e04f81e701ee007a050c3a3003101fe0f3807e802f010433980a08007006c07380dd0006028c19786b71fcd000e06e801b001e0274001851b01c23f6c7d28fa31f92282c8068b2d04e6005a070c01b001e027406e8f9b2092038415b8fc681c3006c007809d01ba282c07082711f6a03b41268f3681db006c1858fc281c3003c00d80dd013a412450580e104e638341ae40e1853603847f340dd8036003c06e80e981d203b416782c31f8503b6baf8fda81d35d1476640dd801e006c06d8d6b018a01a45fa800f0ee60aaa06dcd691b8e0b3c6e740c5818a40447f282cf1db1031606282db0265) (q (ReplayFast.packedGroup 6 0x3452e83bd01361e5c019402987a20f4c1ec836a8027059c0098070804315c401240138c1a004c8cc806480274e3400980770309004e96780710c1a0034009821f02ca11ac65988c71192211c3de8801112e008406697110a925c2c99e806c80430034306800100be01b41eb81ad053200668cc80248027185c00692cf013606642138a5d02c90036006801302ce02f4967847100e2183400c401d82f201b200cd60d23321bac08381cb1e9d004e00680131172231c94992cf27fe367a009c167001a01fc03885bf259e11c4009818f034e1e5c9c680e3008e0424a9a806d10ba05f2009c8b91192225c3de88510c1a009419592cf002600640bd938d019a02042ad916480330cac92781df0199004e967856b0aca03340c8817a801b4b3c00981d303ba0034018818b002f1dec015401380e218348cc938d004a4b3c038818b0a521e5c0bb400da59e074c0ee8031001a05dc0388001049645f401280e30aba4b3c30b85fd0c3e21d4423953f0b1235840b781f1002e0094009805301ed005e967800d02ee1cf434a8c40801b15440064013a5a221dc44b802501d61574446915300da060495f400d81e20222005c00100e600a43bb4003800618340b340038992131c31281668003008400080c50016028c00b8003055d002e0068001806e081400580210002005c00c8753002619cc6f28045003a05ac9a984f51dbd00760ed8de50ce600ec0d48271029e1ac405480af0be6167c05d81670ce600741194045835e00de010800101d1004e01080010289002e0108001002e00640054001a97e000c00980151bca000200bc037002e000c02281f72e29011600b8021010900de0348017806e008400b80e8806f005c01080c5002e008401b40419d06212408e8ecc806f08dc09f40178006379401b80018002005a01bc003004a0ccc01b80211fdd00de0018d108027000cb8a400b83f20162001c0210006027400180790016008402e400b800601e401080cb001602140098095072a06547ec401380060036010809c801701e401080d10006032c006800b0129003603c8003004200640958091045e1ddc8ba810b012604e4006400b84360212001c0790026032c0d7801300f21b44065800300160054505814b1bca013c064857d0ede021c150401380f2000c01b80df01b2004c0478a0a8027008400c80a48017002c13d400380f212c403c80610eda000c33380790042006404182110082282c0a58001008a09a434e8de5019647940ce918b0026012a001c019001a01e401080b509b248ac097851b04ca52fc00180451f65000e01085f10ea601cc0ff8673000501160008044810700847d940798042031401080191bca03a406d82aa80d30084034406b8a2e5d9a030c0a3035d01160208de50529008e9c68166804301fc072401b8aaa156c967819e803301fc3b9860f0036508400c85492e2a03140d282810506136200dc01b0ee6021200dc7730032183430785dd01ca1524055943d1162592c096818680330084059877300d61dc401080190036008c00682db0ee601e43368283044e06a402290030c1e50843ac838700c101e600c801b0ee60084011800d05b65e64036900300f2025c747902b04c23efa03cc60f00421dcc00d80190046003416d97992842400c11f875900c340c480f8f630f363fca011c13d03dd006e01080b3013d00663b980210166006407a80230502006a011c60f004202cc07a942109b2008405980f500460062010c7730c1e008404187730c1e018404e806100bb55c4042402180420c64967860d0c1e01745e0813702ae51a436287c280bb01e4306860f015a1b14210860f0bea16cc05387730ee2056c151942100d50086967860d0c1e1dcc0d1877128420084050831f1e1e02b4362805d030a04dc210857f2ff1029e1de9469281e460c43981850ba620f463d40a19e163cb41688f1e813f1dcc062408386da55c40aa40798ee63b62037c0bd06ae0372032c5290049000e00180dd01f1014e2dc861b10e6461c99881e5105650a40b9404f850a282a018d2cf01a500461948444801b00440f9800d009e2854018404f83e600348098afd00a6278c333804e80a7004400681f30063075426c400d81620034018801100a613646f2856d2e7e1dcc6e782aa80a7003401880b1035e08143588011048a08d43b982e112da203c7278dd126a50036768800d2fbd013e119801505b100c6035800d809e00440f9800d1e3e02c401884d90506089c1a78ec11e2e30f41c38f2903f6014c08a8f1509f21d6425640318a9207cc18c8219009e1af400682dd0ffe225437d400d83e6013c018800d002207cc26c867301ca04d42b682331e9900c6743804f0ce600c4008810f004a019403784d90ada08cc7dc830b219101be027800d03e501960278bf50ee604ca027ce870062004402781f32022136403280e50ace1bac898406581ca043409a85670eb622dc41487ab00ca3d2c7a2826100dd019645b88290f565f4c12a801a80a71a8c2b885bf23d9013e01181f2806307cc136801a80470a0c00d4011816200440f98023008604ec0b380c100624e34b0f4031a0222adc57e83670dde03fa011c1670062004402781f302ba1d4c01181d9050615c4a898ab6804703540f68022809f04540089011038a182c2b7852b043a030406a40318022) (ReplayFast.packedGroup 6 0x19e48da96bb070e3d843c78ff0801b3f840068025003e0744812801b00063f3c00e82730021007600e8fe0804b3f8400d80031f9e09c4008c2ff1f79000e0138ed7201a00947d482f3000606dc7f08111003e0b3400d80410fde20947ff801106fe0dc481480bf1fe100461f8900d00160042020cbfb20460a447ff4003804a3ea40138ed7204a068c0018e8b00663cfc01c8711004a3ea401381a300063a2c76b80331e7e00e43f587ef0fea209403880412b32409a020c75905e63ea480683f105d201b41bf837106fa40a47f88f611ffe0ac413a828d074e3ef4120902280770a347ff403984b2099c7de91f5204500ce071810f0095000e01280270346409476b8fa9005a0bcc01d804f00663cfc01c87f10f5e000c7614039804a3ea432f80271dae00b4179900d044620cc1b783711ec23fc47ff803900d100ee012802703460a2c7ff4025804e00940dc81bb1fc2007c812801b05120072012c027004900ae0058136804f009c7f0800d037a40940e19027009a45fc00e4029a01a0dbc1bf837106fa40a47f88f611ffe02dc158402795fa409a012c00102c22fd481240038caa000c038401f9092009200ec6f308650036006801f003a03a4291805d00550076a5f823702210036006801d02be031200ec01d001b0034042401f818a027405181e900ad00763398029003a404c15b8fd28037002403640139f9e0fdc7f8400984aa011c02280670036004c004825d1f7a04840128a0b00750026009882f008a006c0f5806704aa0024020805b141612240138058802720bc022801b03d60954004801f00aa016c02c8013053a009e1ca8387063a0182009c05500b60114417801b03d6004c7ab8027008e3ed4028820b00123f0c7ed8255003e282c766809903c6018c7eb8373029a06ac0e483951fd20dec03588091fbe127c3cc4063905e011400d81eb00263d5c7ed83871eda06ac1c08fe880b700247e181eb008a006c12a83f100b6543a02ac25500f5011600480550256011441782551792134402bd0271fce1bcc8174055864a20bc12a91eb1fcd011600480471d023a0c17f8e7e8013011c417825500120114091813f00aa015c29e8e9080af39cc7418025023e3a2a02ac00904aa20bc0238045024604fc02a8fb51d92046c012853d1f81015612e800904aa20bc0238045024604fc020853d1fcd01060208024808b0c3c00dc01b04b209747ce401b808e60247da40098012006c0238ba9105e0954022805509a2015c7ce8fe100c6132c7ef80350cca0cec3f8883b09520c4c28281bd1d99018e1b7837d022606d47ab405784aa20bc004804509a2095c7d486f31f5e47ac7d64055a6aa3e82022c047105e01142688fbc808b20bc0238255008a47ac7e04045808e3ed401dc6f31f7d0026004882f04aa048c0fc8c7f099613447ec90031ffa3b3c7ff865d0016031a004c82f27d207e401d8255024619b403184c309a2044402b810101520acc0678009008a58942f780552b321502031c82f09a220bc9f48387002600ec4c18c7f04aa048c0888101032e056426985e126f6189408a4047864a3f641928dc71b9220bc34382551f0237d4ad8824f008e13340314047822e011a00dc82f010a1ac400d406f82a606d41c48cec80d3054c74a405b870e3f6c02c805b07ea0ecc7ee4065801601d2030d17500e1017e26a800309b901762df856b0c490166967800b02d90156086810280a70434082404f821a03ca012c1490049012e0a08024808f051c0124045811a009201bc18d004900ce09880248057000408a401f803e03a2014c00101cd007600082e68037000412240138cda23b2006c0012e7d002e0b3801b00264b3c019800b006205c498a817a8017006c009800b009605c2005c00b0066073c00e800d008e16a42ba86030e9a491c46288c91086225c27085410a9215a4a468024801b00340c980290b824e82014c00b00660fc400d80dd08d6395a005c00d032600cc1f8801b01ba11ac3758f83103e0074005859f0afa39540148681111209cc13c804d0dcd002e375801d103e3e0c019803700e2183421585c1001a064c00d846b16961b9c324800b22e2207c30686eb032617045a58f830dce192400586110d6a48241f880dd07b20114036802b23fe0c942d490cd21de442407985ad09e63842022c6110c1a1bac0c985c116961b9c35a8abd106206b40a19075048500de019801b08d60fc406e9008803b1a6c00e403380660114038803308ea003401b877f1196489c4648897118e211c46291872eda013c3068001259e092c19e8163019a07d43038589008e0a9403683250d362b0a027c01300664b3c022976d067a05ea01bc0370065012e19e8044806f00dc022c4ed004900de96780470ef60cf442b976d266203ba019c0710036004c3cb81708057279c03789b48037004c006803300362974045401b80264b3c019801b02f6073c01b819f08d61d3465988c501fa060a00dc02b001a0f6400992cf006606840b385c100aa009401b801b248e232444b888d00f900de0098033259e060c0b3860b005600342b5971102f600dc4629187186e129c022808b08fa0d5c0944045a30e30dc25392230c0615d40e7874d2cda210c03880b310cd00de923808b043e01c2019c16700631e5c038402b877a004c0068a5d005603b404d402b82ce))) (q (ReplayFast.packedGroup 4 0xc7e78e8b09b2096401c8fbd1e7e3ffc186827d202d001e002800300020dd47e780071fc201b401b90271f0600347de830b1e7e003c00a84d90d2a1a0437e8243113602cc3df8124802b019c6b3812701aa1f0435e889d0df5003e00a8070801b0014ad091f909b1001e194800100060c640cd801b1f52001480e837504121fbc4128fcf201a00a4005830306020bfc2228f3f202e409c7de97bb002500160008003000e0014095852103350016002803b00023ea4003800d0a423b5c01680031f9e026427c800506ea403402780c30f62409c8d481e72c0a40a2006c00300020dd400780d4800f00040018007000a19ac00e80d4800f0014001800106ea001c0df90270d02090a003c003000212c40cd400580023ea4811865900060dd47e7900d003e035476b8671013200b4012800d04461fc43d791bb29d200f400280071ec23a2c7d880331e7e014c25b84dd0b7e059a012c01f0002000c06a80150a3a009200fc0030002007c00a851f004b017408a401fa04e3e0c00ec0432375004625b805e801b00047d4900d06fe0df4814918f1ec100060018fcf201a0034008800102aa0b0c56c8ed7142a1364290967e80233ffc00681cd204a070476b80031f9e4034008802f20390046006827f00063f3c0e690250d4e070476b900d0092) (q (ReplayFast.packedGroup 3 0x36006801b0ab601c499c86950021003600d800d0026210200dd2cf003500462df85650021006e011802a801f1134032920f00b100260b380210aca15ac967802b001a004c0c888410012019452e800e802b297402c400b801600fa009c00b03c1003e00581c6801b002c0c4400980160542003c00b0231001600580d68007002c0ab40019ffe00243f8883b0fde2094006800700023ea4002901d0cca00d40018375201a1a6c81184ab001e40a41bf87130e3a0ba47b0806f0025003e00382552c0a409a004c00d000e00240008fa9000a40740018375201a0cec1b7837d1ec206cc7ff400d800e00240008fa9000a) (ReplayFast.packedGroup 2 0x12cf00360014000848b0005001600d80070006002400b80048013006c00380030aae17e4a1a8008800f01c430680190016001c007832b0019002e03880110016001430681b1003100460058005268a000a005c01b0002000c2ab85bb1bbe21c492d80099172491c00a81dc800300c400580090001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35994 : (runProg 6 (evenMask 217) (s35994,get4 s35994 0) p35994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h56 h60 h63 h64 h78 h80 h87 h94 h100 h106 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u36 := (R u100 Z1837 100)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s35994 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3540,(R (R (R Z7357 u16 16) u28 28) u80 80),(R u1 Z12 1)⟩,⟨(R Z773 u80 80),(R Z4628 u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1490,Z5237,Z1490,Z1490⟩,⟨(R u45 Z2335 45),Z6342,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z179,Z3767,Z7475,Z179⟩,⟨Z1027,Z4811,Z1027,Z1027⟩,⟨(R (R Z1622 u87 87) u127 127),Z5398,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2602 113),(R (R Z6766 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4044,(R (R Z7694 u28 28) u55 55),(R Z347 u87 87)⟩,⟨(R u23 Z1150 23),Z4950,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1950,Z5661,Z1950,Z1950⟩,⟨(R u49 Z2902 49),Z6967,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z512,Z4288,Z512,Z512⟩,⟨Z1326,(R Z5089 u78 78),Z1326,Z1326⟩,⟨Z2176,Z6082,Z2176,Z2176⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u59 59) 63),(R Z7239 u94 94),(R u63 (R (R (R Z3237 u47 47) u55 55) u59 59) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u59 59) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3598,(R (R Z7381 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z907,Z4739,Z907,Z907⟩,⟨Z1522,(R Z5262 u106 106),Z1522,Z1522⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6464,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z225 65),Z3848,(R Z7537 u94 94),(R u65 Z225 65)⟩,⟨(R u23 Z1044 23),Z4851,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5449,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6809 u94 94),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z372,(R Z4128 u78 78),(R Z7759 u28 28),Z372⟩,⟨(R u23 Z1206 23),Z4986,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1988,(R Z5711 u106 106),Z1988,Z1988⟩,⟨Z2990,(R Z7003 u94 94),Z2990,Z2990⟩⟩,⟨⟨Z565,Z4421,Z565,Z565⟩,⟨Z1357,(R Z5125 u78 78),Z1357,Z1357⟩,⟨(R u107 Z2234 107),Z6154,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3337,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R Z7414 u94 94),(R u65 Z67 65)⟩,⟨Z960,(R Z4761 u78 78),Z960,Z960⟩,⟨Z1538,Z5314,Z1538,Z1538⟩,⟨(R u113 Z2513 113),(R (R Z6558 u28 28) u55 55),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z268,Z3880,(R Z7598 u94 94),Z268⟩,⟨Z1102,(R Z4889 u106 106),Z1102,Z1102⟩,⟨(R u100 Z1869 100),Z5492,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u56 Z2748 56),(R Z6908 u94 94),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z401 u80 80),Z4189,(R Z7805 u55 55),(R Z401 u80 80)⟩,⟨Z1244,Z5014,Z1244,Z1244⟩,⟨Z2043,(R Z5777 u106 106),Z2043,Z2043⟩,⟨Z3105,(R (R (R Z7065 u16 16) u55 55) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z614 u80 80),Z4452,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1395,(R (R Z5151 u78 78) u106 106),Z1395,Z1395⟩,⟨(R u107 Z2275 107),(R (R Z6242 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3399,(R (R (R Z7317 u16 16) u55 55) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3715,(R (R Z7444 u28 28) u94 94),(R u65 Z128 65)⟩,⟨Z999,Z4787,Z999,Z999⟩,⟨(R u63 Z1582 63),(R Z5357 u106 106),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u49 Z2530 49),Z6658,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z299 u78 78),Z4004,(R Z7650 u28 28),(R Z299 u78 78)⟩,⟨Z1124,Z4922,Z1124,Z1124⟩,⟨Z1890,(R Z5611 u106 106),Z1890,Z1890⟩,⟨Z2785,Z6934,Z2785,Z2785⟩⟩,⟨⟨Z470,Z4212,Z470,Z470⟩,⟨Z1292,(R Z5062 u78 78),Z1292,Z1292⟩,⟨Z2077,(R Z5994 u94 94),Z2077,Z2077⟩,⟨(R Z3179 u64 64),(R (R Z7182 u16 16) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z677,(R Z4529 u106 106),Z677,Z677⟩,⟨Z1450,Z5198,Z1450,Z1450⟩,⟨(R u109 Z2317 109),(R (R Z6278 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3462,(R (R Z7337 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3560,(R (R (R Z7362 u16 16) u80 80) u94 94),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4656,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1506,Z5242,Z1506,Z1506⟩,⟨(R u45 Z2339 45),(R Z6366 u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u100 Z183 100),Z3774,Z7493,(R u100 Z183 100)⟩,⟨Z1031,Z4830,Z1031,Z1031⟩,⟨Z1627,Z5410,Z1627,Z1627⟩,⟨(R u113 Z2612 113),(R (R Z6771 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4070,Z7707,(R Z351 u87 87)⟩,⟨(R u23 Z1159 23),Z4956,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1962,Z5667,Z1962,Z1962⟩,⟨Z2942,Z6974,Z2942,Z2942⟩⟩,⟨⟨(R u43 Z522 43),Z4295,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1336,(R Z5094 u78 78),Z1336,Z1336⟩,⟨(R u43 Z2214 43),Z6094,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),(R (R Z7254 u28 28) u55 55),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R (R Z7386 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z922,Z4744,Z922,Z922⟩,⟨Z1526,Z5270,Z1526,Z1526⟩,⟨(R u49 Z2492 49),(R Z6482 u55 55),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R Z7568 u28 28),(R u65 Z232 65)⟩,⟨(R Z1089 u87 87),Z4857,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1754 u36 36),(R Z5458 u106 106),(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨(R u49 Z2700 49),(R Z6840 u28 28),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4142 u78 78),(R Z7772 u94 94),(R Z379 u16 16)⟩,⟨(R u56 (R u23 Z1210 23) 56),Z4994,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z1992,Z5730,Z1992,Z1992⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7007 u94 94),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4426,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1371,(R Z5131 u78 78),Z1371,Z1371⟩,⟨(R u107 Z2238 107),Z6178,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3357,(R (R Z7301 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,Z7419,(R u65 Z71 65)⟩,⟨Z982,Z4768,Z982,Z982⟩,⟨Z1544,Z5319,Z1544,Z1544⟩,⟨(R u113 Z2517 113),(R Z6578 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z276,Z3884,(R (R Z7602 u55 55) u94 94),Z276⟩,⟨Z1106,(R Z4905 u78 78),Z1106,Z1106⟩,⟨(R u100 Z1878 100),Z5590,(R u100 Z1878 100),(R u100 Z1878 100)⟩,⟨Z2759,(R (R Z6918 u16 16) u80 80),Z2759,Z2759⟩⟩,⟨⟨(R Z405 u80 80),Z4193,(R Z7837 u55 55),(R Z405 u80 80)⟩,⟨(R (R Z1252 u87 87) u120 120),Z5029,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2049,(R Z5838 u106 106),Z2049,Z2049⟩,⟨(R u63 (R u45 Z3117 45) 63),(R Z7115 u55 55),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨Z618,Z4472,Z618,Z618⟩,⟨Z1407,(R (R Z5166 u78 78) u106 106),Z1407,Z1407⟩,⟨(R u45 Z2301 45),(R (R Z6248 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3432,(R (R (R Z7323 u16 16) u80 80) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z146,Z3722,(R (R Z7450 u28 28) u55 55),Z146⟩,⟨Z1008,Z4792,Z1008,Z1008⟩,⟨(R u23 Z1586 23),Z5365,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u113 Z2550 113),Z6676,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u23 Z306 23),Z4012,(R Z7656 u94 94),(R u23 Z306 23)⟩,⟨Z1131,Z4927,Z1131,Z1131⟩,⟨(R u45 Z1905 45),Z5627,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R (R Z2836 u87 87) u120 120),Z6939,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z477,(R Z4229 u106 106),Z477,Z477⟩,⟨Z1304,(R Z5068 u78 78),Z1304,Z1304⟩,⟨Z2084,(R (R Z6038 u16 16) u80 80),Z2084,Z2084⟩,⟨(R Z3184 u64 64),Z7189,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4536,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1462 u124 124),Z5203,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2323 109),Z6294,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3467,(R (R Z7341 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R (R (R Z7366 u16 16) u80 80) u94 94),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4686 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1513 u94 94),Z5250,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6394,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u100 Z187 100),Z3823,Z7507,(R u100 Z187 100)⟩,⟨Z1035,Z4836,Z1035,Z1035⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5435,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2617 113),(R (R (R Z6776 u16 16) u55 55) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z356,Z4096,(R (R Z7736 u28 28) u94 94),Z356⟩,⟨(R u23 Z1169 23),Z4961,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z1969,(R Z5687 u106 106),Z1969,Z1969⟩,⟨(R u60 Z2957 60),(R Z6979 u55 55),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u107 Z547 107),Z4326,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1343,(R Z5100 u78 78),Z1343,Z1343⟩,⟨(R (R (R u43 Z2225 43) u47 47) u59 59),Z6114,(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R (R u43 Z2225 43) u47 47) u59 59)⟩,⟨Z3319,(R (R Z7262 u55 55) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R (R Z7393 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z927,(R Z4751 u78 78),Z927,Z927⟩,⟨Z1530,(R Z5286 u106 106),Z1530,Z1530⟩,⟨(R u49 Z2505 49),Z6514,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z244,Z3866,Z7572,Z244⟩,⟨(R Z1094 u87 87),Z4863,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1782 u106 106),(R Z5467 u106 106),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u113 Z2714 113),(R (R Z6885 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z385,(R Z4150 u78 78),(R (R Z7779 u55 55) u94 94),Z385⟩,⟨(R u56 Z1216 56),Z5000,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1996,Z5745,Z1996,Z1996⟩,⟨(R u107 Z3045 107),Z7032,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z593,Z4432,Z593,Z593⟩,⟨(R (R Z1385 u28 28) u59 59),(R Z5138 u78 78),(R (R Z1385 u28 28) u59 59),(R (R Z1385 u28 28) u59 59)⟩,⟨Z2242,Z6210,Z2242,Z2242⟩,⟨Z3375,(R (R Z7305 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,Z7426,(R u1 Z91 1)⟩,⟨Z986,Z4773,Z986,Z986⟩,⟨(R u23 Z1574 23),Z5340,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨Z2522,(R Z6594 u94 94),Z2522,Z2522⟩⟩,⟨⟨Z286,(R Z3978 u78 78),(R Z7609 u55 55),Z286⟩,⟨Z1110,(R Z4910 u78 78),Z1110,Z1110⟩,⟨(R u100 Z1882 100),Z5598,(R u100 Z1882 100),(R u100 Z1882 100)⟩,⟨Z2777,(R (R (R Z6923 u16 16) u80 80) u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z437 65),Z4203,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1267,(R Z5036 u106 106),Z1267,Z1267⟩,⟨(R u56 Z2057 56),Z5958,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u109 Z3139 109),(R (R Z7173 u16 16) u80 80),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4492 u106 106),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1411,(R Z5173 u78 78),Z1411,Z1411⟩,⟨(R u45 Z2309 45),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3439,(R (R Z7328 u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3758,(R Z7455 u94 94),(R Z165 u36 36)⟩,⟨Z1018,Z4800,Z1018,Z1018⟩,⟨(R u63 (R u23 Z1590 23) 63),Z5371,(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,⟨(R u113 Z2554 113),Z6694,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4025 u106 106),Z7663,(R u23 Z320 23)⟩,⟨Z1140,Z4937,Z1140,Z1140⟩,⟨(R u109 Z1930 109),Z5636,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2853 56),(R Z6943 u55 55),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z488,Z4236,Z488,Z488⟩,⟨Z1312,(R Z5076 u78 78),Z1312,Z1312⟩,⟨(R u100 Z2093 100),Z6052,(R u100 Z2093 100),(R u100 Z2093 100)⟩,⟨(R u128 Z3196 128),(R Z7193 u94 94),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z724,Z4562,Z724,Z724⟩,⟨Z1466,Z5211,Z1466,Z1466⟩,⟨(R u109 Z2327 109),(R Z6310 u28 28),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3495,(R (R Z7347 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3579,(R (R Z7372 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z883,Z4734,Z883,Z883⟩,⟨(R Z1517 u94 94),Z5256,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6454 u28 28),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R Z7523 u28 28),(R u1 Z200 1)⟩,⟨Z1039,(R Z4843 u106 106),Z1039,Z1039⟩,⟨(R u128 Z1660 128),Z5443,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u60 (R u56 Z2639 56) 60),Z6788,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z363,Z4104,(R Z7743 u28 28),Z363⟩,⟨Z1201,Z4981,Z1201,Z1201⟩,⟨Z1982,(R Z5696 u106 106),Z1982,Z1982⟩,⟨(R u60 Z2962 60),(R Z6996 u28 28),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u107 Z556 107),Z4340,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1353,(R Z5119 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2229 107),(R Z6134 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3325,(R (R Z7293 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,Z7405,(R u65 Z63 65)⟩,⟨Z933,(R Z4756 u78 78),Z933,Z933⟩,⟨Z1534,Z5296,Z1534,Z1534⟩,⟨(R u113 Z2509 113),(R Z6542 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z261,Z3875,(R (R Z7588 u28 28) u94 94),Z261⟩,⟨Z1098,Z4878,Z1098,Z1098⟩,⟨(R u107 (R u100 Z1818 100) 107),(R Z5482 u106 106),(R u107 (R u100 Z1818 100) 107),(R u107 (R u100 Z1818 100) 107)⟩,⟨(R u113 Z2725 113),(R (R Z6901 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z392,(R (R Z4166 u78 78) u106 106),(R (R Z7788 u55 55) u94 94),Z392⟩,⟨(R u56 Z1221 56),(R Z5006 u106 106),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R (R Z2022 u47 47) u55 55),Z5766,(R (R Z2022 u47 47) u55 55),(R (R Z2022 u47 47) u55 55)⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R (R Z7058 u16 16) u28 28) u80 80),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z607,(R Z4446 u106 106),Z607,Z607⟩,⟨Z1390,(R Z5143 u78 78),Z1390,Z1390⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6226,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3392,(R (R (R Z7311 u16 16) u80 80) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,Z7432,(R u65 Z117 65)⟩,⟨Z992,Z4779,Z992,Z992⟩,⟨Z1578,Z5350,Z1578,Z1578⟩,⟨(R u49 Z2526 49),Z6630,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3992,Z7628,(R Z295 u78 78)⟩,⟨Z1114,(R (R Z4915 u78 78) u106 106),Z1114,Z1114⟩,⟨(R u100 Z1886 100),Z5603,(R u100 Z1886 100),(R u100 Z1886 100)⟩,⟨(R Z2781 u120 120),(R (R Z6928 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z455,Z4208,Z455,Z455⟩,⟨Z1283,(R Z5057 u78 78),Z1283,Z1283⟩,⟨Z2064,Z5976,Z2064,Z2064⟩,⟨Z3158,(R (R Z7177 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u109 Z663 109),Z4514,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1442,Z5193,Z1442,Z1442⟩,⟨(R u109 Z2313 109),(R (R Z6269 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3455,(R (R (R Z7333 u16 16) u28 28) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z175,Z3762,(R Z7459 u94 94),Z175⟩,⟨Z1022,Z4805,Z1022,Z1022⟩,⟨Z1601,Z5380,Z1601,Z1601⟩,⟨(R u113 Z2558 113),(R (R Z6732 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z333,Z4029,Z7674,Z333⟩,⟨(R Z1145 u94 94),Z4944,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1943,Z5655,Z1943,Z1943⟩,⟨(R (R u56 (R Z2862 u55 55) 56) u64 64),(R Z6962 u94 94),(R (R u56 (R Z2862 u55 55) 56) u64 64),(R (R u56 (R Z2862 u55 55) 56) u64 64)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4267,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1316,(R Z5081 u78 78),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6066 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u59 59) 63) u64 64),(R Z7218 u94 94),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u59 59) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u59 59) 63) u64 64)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4582,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1477,Z5217,Z1477,Z1477⟩,⟨(R u45 Z2331 45),Z6322,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3517,(R (R (R (R Z7353 u16 16) u28 28) u80 80) u94 94),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3553,(R (R (R Z7358 u16 16) u28 28) u80 80),(R u1 Z18 1)⟩,⟨(R Z774 u80 80),Z4632,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1491,Z5239,Z1491,Z1491⟩,⟨(R u45 Z2336 45),Z6356,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u100 Z180 100),Z3769,Z7479,(R u100 Z180 100)⟩,⟨Z1028,Z4826,Z1028,Z1028⟩,⟨(R (R Z1623 u87 87) u127 127),Z5401,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2603 113),(R (R Z6767 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z348,(R Z4052 u78 78),(R Z7695 u28 28),Z348⟩,⟨(R u23 Z1151 23),Z4953,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1955,Z5664,Z1955,Z1955⟩,⟨(R u113 Z2921 113),(R Z6968 u55 55),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4292 u106 106),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1327,(R Z5090 u78 78),Z1327,Z1327⟩,⟨Z2177,Z6086,Z2177,Z2177⟩,⟨(R u128 Z3306 128),Z7246,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨Z35,Z3601,(R (R Z7383 u16 16) u80 80),Z35⟩,⟨Z908,Z4740,Z908,Z908⟩,⟨Z1523,Z5263,Z1523,Z1523⟩,⟨(R u128 Z2475 128),Z6466,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R Z7543 u55 55),(R u65 Z226 65)⟩,⟨Z1067,Z4852,Z1067,Z1067⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5452,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2681,(R Z6819 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R Z375 u16 16),(R Z4130 u78 78),(R (R Z7763 u28 28) u55 55),(R Z375 u16 16)⟩,⟨(R u23 Z1207 23),Z4989,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1989,Z5715,Z1989,Z1989⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7004 u94 94),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z567,Z4423,Z567,Z567⟩,⟨(R Z1358 u94 94),(R Z5127 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2235 107),Z6162,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3339,(R (R (R Z7298 u16 16) u80 80) u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,Z7415,(R u65 Z68 65)⟩,⟨Z970,(R (R Z4762 u78 78) u106 106),Z970,Z970⟩,⟨Z1539,Z5315,Z1539,Z1539⟩,⟨(R u113 Z2514 113),(R Z6562 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z270,Z3881,(R Z7599 u94 94),Z270⟩,⟨Z1103,(R Z4892 u106 106),Z1103,Z1103⟩,⟨(R u100 Z1873 100),(R Z5494 u106 106),(R u100 Z1873 100),(R u100 Z1873 100)⟩,⟨(R u56 Z2749 56),Z6910,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z402,Z4190,(R Z7809 u55 55),Z402⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5015 u106 106),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2044,Z5781,Z2044,Z2044⟩,⟨(R u63 (R u45 Z3108 45) 63),(R Z7073 u94 94),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨Z615,Z4462,Z615,Z615⟩,⟨Z1397,(R Z5152 u78 78),Z1397,Z1397⟩,⟨(R u107 (R u100 Z2277 100) 107),(R (R Z6244 u16 16) u80 80),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,⟨Z3412,(R (R Z7320 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R Z7445 u28 28),(R u65 Z130 65)⟩,⟨Z1001,Z4788,Z1001,Z1001⟩,⟨(R u23 Z1583 23),Z5358,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u49 Z2531 49),(R Z6662 u55 55),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z4006,(R Z7652 u94 94),Z300⟩,⟨Z1125,Z4924,Z1125,Z1125⟩,⟨(R u45 Z1892 45),Z5612,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2786 u120 120),(R Z6936 u28 28),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z471,Z4214,Z471,Z471⟩,⟨Z1293,(R Z5063 u78 78),Z1293,Z1293⟩,⟨Z2079,Z6014,Z2079,Z2079⟩,⟨(R Z3180 u64 64),(R (R Z7184 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z688,(R Z4530 u106 106),Z688,Z688⟩,⟨Z1451,Z5200,Z1451,Z1451⟩,⟨(R u109 Z2320 109),(R (R (R Z6282 u16 16) u55 55) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3463,(R (R Z7338 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,(R (R (R Z7363 u16 16) u80 80) u94 94),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4668,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1507,Z5245,Z1507,Z1507⟩,⟨(R u109 Z2357 109),Z6370,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z184,Z3810,(R Z7502 u28 28),Z184⟩,⟨Z1032,Z4831,Z1032,Z1032⟩,⟨(R (R Z1647 u28 28) u64 64),Z5431,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2613 113),(R (R Z6773 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4072,Z7708,(R Z352 u87 87)⟩,⟨(R u23 Z1160 23),Z4958,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1964,(R Z5681 u106 106),Z1964,Z1964⟩,⟨Z2946,Z6975,Z2946,Z2946⟩⟩,⟨⟨(R u43 Z531 43),Z4296,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1337,(R Z5095 u78 78),Z1337,Z1337⟩,⟨(R u43 Z2216 43),Z6102,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),(R Z7255 u28 28),(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R (R Z7388 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z923,(R Z4745 u106 106),Z923,Z923⟩,⟨Z1527,(R Z5271 u106 106),Z1527,Z1527⟩,⟨(R u49 Z2499 49),Z6486,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R Z7569 u94 94),(R u65 Z233 65)⟩,⟨(R Z1090 u87 87),Z4860,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1755 u36 36),Z5459,(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨(R u113 Z2708 113),(R Z6843 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z380,(R Z4144 u78 78),(R (R Z7773 u55 55) u94 94),Z380⟩,⟨(R u56 (R u23 Z1211 23) 56),Z4995,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z1993,(R Z5732 u106 106),Z1993,Z1993⟩,⟨(R Z2997 u106 106),Z7012,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z589 u28 28),Z4427,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R Z1382 u28 28) u59 59),(R (R Z5132 u78 78) u106 106),(R (R Z1382 u28 28) u59 59),(R (R Z1382 u28 28) u59 59)⟩,⟨(R u107 Z2239 107),Z6186,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3359,(R (R Z7302 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z87,Z3677,(R Z7420 u55 55),Z87⟩,⟨(R Z983 u87 87),Z4769,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1545,(R Z5321 u106 106),Z1545,Z1545⟩,⟨(R u113 Z2518 113),(R Z6582 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z277,Z3885,(R Z7603 u94 94),Z277⟩,⟨Z1107,(R Z4906 u78 78),Z1107,Z1107⟩,⟨(R u100 Z1879 100),(R Z5592 u106 106),(R u100 Z1879 100),(R u100 Z1879 100)⟩,⟨Z2768,(R (R Z6919 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z411 1),Z4195,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1253 u120 120),(R Z5030 u106 106),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2051,(R Z5841 u106 106),Z2051,Z2051⟩,⟨(R u63 (R u45 Z3119 45) 63),(R Z7140 u94 94),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R u45 Z622 45),Z4476,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1408,(R Z5167 u78 78),Z1408,Z1408⟩,⟨(R u45 Z2306 45),(R (R Z6250 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3433,(R (R Z7324 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z152,Z3733,(R Z7451 u28 28),Z152⟩,⟨(R Z1011 u28 28),(R Z4793 u106 106),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u63 (R u23 Z1587 23) 63),Z5366,(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R u113 Z2551 113),Z6682,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u23 Z308 23),Z4018,(R (R Z7657 u55 55) u94 94),(R u23 Z308 23)⟩,⟨Z1133,(R Z4931 u106 106),Z1133,Z1133⟩,⟨(R u109 Z1918 109),Z5630,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z6940,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z478,(R Z4231 u106 106),Z478,Z478⟩,⟨Z1305,(R Z5071 u78 78),Z1305,Z1305⟩,⟨(R u100 Z2086 100),(R (R Z6040 u16 16) u80 80),(R u100 Z2086 100),(R u100 Z2086 100)⟩,⟨(R u128 Z3185 128),Z7190,(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4546,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1463 u124 124),Z5206,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2324 109),Z6296,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3488,(R (R (R Z7343 u16 16) u28 28) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R (R (R (R Z7367 u16 16) u55 55) u80 80) u94 94),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4688 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1514 u94 94),Z5251,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6404,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z188,Z3826,Z7514,Z188⟩,⟨Z1036,Z4838,Z1036,Z1036⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5437 u106 106),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨Z2626,Z6779,Z2626,Z2626⟩⟩,⟨⟨Z357,(R Z4098 u106 106),(R (R Z7737 u28 28) u94 94),Z357⟩,⟨(R (R u23 Z1172 23) u55 55),Z4964,(R (R u23 Z1172 23) u55 55),(R (R u23 Z1172 23) u55 55)⟩,⟨Z1975,Z5688,Z1975,Z1975⟩,⟨(R u60 Z2958 60),Z6980,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u107 Z548 107),Z4330,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1347,(R Z5115 u78 78),Z1347,Z1347⟩,⟨(R u107 Z2226 107),Z6122,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3321,(R Z7263 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R (R (R Z7395 u16 16) u55 55) u80 80),(R u1 Z44 1)⟩,⟨Z930,(R Z4752 u78 78),Z930,Z930⟩,⟨Z1531,Z5287,Z1531,Z1531⟩,⟨(R u113 Z2506 113),Z6518,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3868,Z7574,Z247⟩,⟨Z1095,Z4866,Z1095,Z1095⟩,⟨Z1784,Z5468,Z1784,Z1784⟩,⟨(R u113 Z2718 113),Z6886,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z386,(R Z4152 u78 78),(R Z7783 u94 94),Z386⟩,⟨(R u56 Z1217 56),Z5002,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R (R Z2017 u47 47) u55 55),Z5761,(R (R Z2017 u47 47) u55 55),(R (R Z2017 u47 47) u55 55)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7037 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z599,Z4440,Z599,Z599⟩,⟨Z1387,(R Z5140 u78 78),Z1387,Z1387⟩,⟨(R u43 Z2243 43),Z6214,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3376,(R (R Z7307 u16 16) u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,Z7428,(R u1 Z92 1)⟩,⟨(R Z988 u87 87),Z4774,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1575,Z5341,Z1575,Z1575⟩,⟨(R u49 Z2523 49),Z6606,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z289,(R Z3980 u78 78),Z7619,Z289⟩,⟨Z1111,(R Z4911 u78 78),Z1111,Z1111⟩,⟨(R u100 Z1883 100),Z5600,(R u100 Z1883 100),(R u100 Z1883 100)⟩,⟨Z2778,(R (R Z6924 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z440 65),Z4204,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1275,(R Z5042 u106 106),Z1275,Z1275⟩,⟨Z2058,(R (R Z5966 u16 16) u80 80),Z2058,Z2058⟩,⟨(R u109 Z3141 109),(R (R Z7174 u16 16) u80 80),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4494,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1412,(R (R Z5178 u78 78) u106 106),Z1412,Z1412⟩,⟨(R u45 Z2310 45),(R (R Z6262 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3451,(R (R (R Z7329 u16 16) u55 55) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z172,Z3759,(R Z7456 u94 94),Z172⟩,⟨Z1019,Z4801,Z1019,Z1019⟩,⟨(R u63 Z1591 63),Z5374,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2555 113),(R (R Z6715 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z328,(R Z4026 u106 106),(R Z7664 u55 55),Z328⟩,⟨(R Z1142 u94 94),Z4939,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 Z1931 109),(R Z5638 u106 106),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2856 56),(R Z6949 u28 28),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z499,Z4248,Z499,Z499⟩,⟨Z1313,(R Z5077 u78 78),Z1313,Z1313⟩,⟨(R Z2099 u120 120),Z6054,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u128 Z3198 128),Z7195,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4564,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1467,Z5212,Z1467,Z1467⟩,⟨(R u109 Z2328 109),(R Z6314 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3496,(R (R Z7349 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3589,(R (R (R Z7374 u16 16) u55 55) u80 80),(R u65 Z30 65)⟩,⟨Z894,Z4735,Z894,Z894⟩,⟨Z1518,Z5258,Z1518,Z1518⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6458 u94 94),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨(R u1 Z207 1),Z3831,(R Z7526 u28 28),(R u1 Z207 1)⟩,⟨Z1040,Z4844,Z1040,Z1040⟩,⟨(R u128 Z1669 128),Z5444,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6794,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z365,Z4116,(R (R Z7745 u28 28) u55 55),Z365⟩,⟨(R u23 Z1202 23),Z4983,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1985,Z5700,Z1985,Z1985⟩,⟨Z2965,(R Z6997 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u107 Z557 107),Z4344,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1354 u94 94),(R Z5120 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2230 107),Z6138,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3326,(R (R Z7294 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,Z7406,(R u65 Z64 65)⟩,⟨Z934,(R Z4757 u78 78),Z934,Z934⟩,⟨Z1535,(R Z5298 u106 106),Z1535,Z1535⟩,⟨(R u113 Z2510 113),(R Z6546 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z262,Z3876,(R Z7592 u28 28),Z262⟩,⟨Z1099,Z4881,Z1099,Z1099⟩,⟨(R u107 (R u100 Z1819 100) 107),Z5486,(R u107 (R u100 Z1819 100) 107),(R u107 (R u100 Z1819 100) 107)⟩,⟨(R u113 Z2726 113),Z6902,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z395,(R (R Z4168 u78 78) u106 106),(R Z7789 u94 94),Z395⟩,⟨Z1238,Z5007,Z1238,Z1238⟩,⟨Z2026,(R Z5768 u106 106),Z2026,Z2026⟩,⟨(R u60 (R (R Z3076 u28 28) u59 59) 60),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u60 (R (R Z3076 u28 28) u59 59) 60),(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩⟩,⟨⟨Z611,(R Z4447 u106 106),Z611,Z611⟩,⟨Z1391,(R Z5146 u78 78),Z1391,Z1391⟩,⟨(R u43 Z2249 43),(R (R Z6234 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3393,(R (R Z7312 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,(R Z7434 u28 28),(R u65 Z125 65)⟩,⟨Z993,Z4782,Z993,Z993⟩,⟨(R u63 Z1579 63),Z5352,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u49 Z2527 49),Z6634,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z296,Z3998,(R (R Z7643 u28 28) u94 94),Z296⟩,⟨Z1115,(R Z4916 u78 78),Z1115,Z1115⟩,⟨(R u100 Z1887 100),Z5606,(R u100 Z1887 100),(R u100 Z1887 100)⟩,⟨(R Z2782 u120 120),(R (R (R Z6929 u16 16) u55 55) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z459,Z4209,Z459,Z459⟩,⟨Z1284,(R Z5058 u78 78),Z1284,Z1284⟩,⟨(R u56 Z2065 56),Z5982,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z3163,(R (R (R Z7178 u16 16) u28 28) u80 80),Z3163,Z3163⟩⟩,⟨⟨(R u109 Z664 109),Z4516,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1444,Z5195,Z1444,Z1444⟩,⟨(R u109 Z2314 109),(R (R Z6270 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3456,(R (R (R Z7334 u16 16) u80 80) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3763,Z7464,(R u100 Z176 100)⟩,⟨Z1023,Z4806,Z1023,Z1023⟩,⟨Z1604,(R Z5391 u106 106),Z1604,Z1604⟩,⟨Z2575,(R (R Z6748 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z335,Z4030,(R Z7675 u55 55),Z335⟩,⟨(R Z1146 u94 94),Z4945,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1944,Z5656,Z1944,Z1944⟩,⟨(R (R u56 (R Z2864 u55 55) 56) u64 64),Z6963,(R (R u56 (R Z2864 u55 55) 56) u64 64),(R (R u56 (R Z2864 u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z509 u106 106),Z4269,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1317,(R (R Z5082 u78 78) u106 106),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6068 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R Z7228 u28 28),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩⟩,⟨⟨(R Z750 u47 47),Z4584,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1487,Z5220,Z1487,Z1487⟩,⟨(R u45 Z2332 45),Z6330,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3521,(R (R (R Z7354 u16 16) u28 28) u80 80),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3557,(R (R (R (R Z7359 u16 16) u28 28) u55 55) u80 80),(R u65 Z19 65)⟩,⟨(R Z775 u80 80),Z4644,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1492,Z5240,Z1492,Z1492⟩,⟨(R u45 Z2337 45),Z6358,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z181,Z3771,(R Z7480 u55 55),Z181⟩,⟨Z1029,Z4827,Z1029,Z1029⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5403 u106 106),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2604 113),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4056,(R Z7701 u94 94),(R Z349 u87 87)⟩,⟨(R u23 Z1153 23),Z4954,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1956,Z5665,Z1956,Z1956⟩,⟨(R u113 Z2928 113),Z6969,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4293,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1330 u28 28),(R Z5091 u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2178,(R Z6089 u55 55),Z2178,Z2178⟩,⟨(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128),(R (R Z7248 u28 28) u94 94),(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3602,(R (R Z7384 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z920,Z4741,Z920,Z920⟩,⟨Z1524,Z5266,Z1524,Z1524⟩,⟨(R Z2483 u80 80),Z6469,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,Z7544,(R u65 Z227 65)⟩,⟨Z1076,(R Z4853 u106 106),Z1076,Z1076⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5454,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2687 49),Z6824,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4132 u78 78),(R Z7769 u94 94),(R Z377 u16 16)⟩,⟨(R u56 (R u23 Z1208 23) 56),Z4991,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z1990,(R Z5726 u106 106),Z1990,Z1990⟩,⟨(R Z2994 u124 124),(R Z7005 u94 94),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4424,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1359 u94 94),(R Z5128 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2236 107),(R (R Z6170 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3351,(R (R Z7299 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,Z7417,(R u65 Z69 65)⟩,⟨Z971,(R Z4763 u78 78),Z971,Z971⟩,⟨Z1540,Z5316,Z1540,Z1540⟩,⟨(R u113 Z2515 113),(R Z6570 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z272,Z3882,(R Z7600 u94 94),Z272⟩,⟨Z1104,Z4896,Z1104,Z1104⟩,⟨(R u100 Z1875 100),Z5587,(R u100 Z1875 100),(R u100 Z1875 100)⟩,⟨(R u56 Z2750 56),Z6911,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z403 u80 80),Z4191,(R Z7815 u55 55),(R Z403 u80 80)⟩,⟨(R (R Z1250 u87 87) u120 120),Z5016,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2047,(R Z5823 u106 106),Z2047,Z2047⟩,⟨(R u45 Z3113 45),(R Z7086 u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z616 u80 80),Z4464,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1398,(R Z5155 u78 78),Z1398,Z1398⟩,⟨(R u45 Z2299 45),(R (R Z6245 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3417,(R (R Z7321 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,Z3718,(R Z7448 u28 28),Z139⟩,⟨Z1002,Z4789,Z1002,Z1002⟩,⟨Z1584,Z5361,Z1584,Z1584⟩,⟨(R u49 Z2532 49),Z6666,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u23 Z303 23),Z4008,(R Z7653 u94 94),(R u23 Z303 23)⟩,⟨Z1127,Z4925,Z1127,Z1127⟩,⟨(R u45 Z1898 45),Z5615,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z6937 u94 94),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z472,Z4216,Z472,Z472⟩,⟨Z1301,(R Z5065 u78 78),Z1301,Z1301⟩,⟨(R u100 Z2080 100),Z6034,(R u100 Z2080 100),(R u100 Z2080 100)⟩,⟨(R Z3181 u64 64),(R (R (R Z7185 u16 16) u55 55) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4531 u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1453,Z5201,Z1453,Z1453⟩,⟨(R u109 Z2321 109),(R (R (R Z6284 u16 16) u55 55) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3464,(R (R Z7339 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R (R (R Z7364 u16 16) u80 80) u94 94),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4674 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1509,Z5247,Z1509,Z1509⟩,⟨(R u109 Z2358 109),Z6382,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u100 Z185 100),Z3813,Z7504,(R u100 Z185 100)⟩,⟨Z1033,(R Z4832 u106 106),Z1033,Z1033⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5432,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2614 113),(R (R Z6774 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z353,Z4080,(R Z7709 u55 55),Z353⟩,⟨(R u23 Z1162 23),Z4959,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1965,Z5682,Z1965,Z1965⟩,⟨(R u60 Z2947 60),Z6976,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u107 Z542 107),Z4306,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1341,(R (R Z5096 u78 78) u106 106),Z1341,Z1341⟩,⟨(R u43 Z2218 43),(R (R Z6106 u16 16) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u128 (R (R Z3316 u120 120) u124 124) 128),(R Z7257 u94 94),(R u128 (R (R Z3316 u120 120) u124 124) 128),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R (R (R Z7389 u16 16) u55 55) u80 80),(R u1 Z41 1)⟩,⟨Z924,Z4746,Z924,Z924⟩,⟨Z1528,Z5275,Z1528,Z1528⟩,⟨(R u49 Z2500 49),(R Z6494 u28 28),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3862,Z7570,(R u65 Z237 65)⟩,⟨(R Z1091 u87 87),Z4861,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1756,Z5465,Z1756,Z1756⟩,⟨(R u113 Z2712 113),(R Z6844 u28 28),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z382,(R Z4146 u78 78),(R Z7774 u94 94),Z382⟩,⟨Z1213,(R Z4996 u106 106),Z1213,Z1213⟩,⟨Z1994,(R Z5738 u106 106),Z1994,Z1994⟩,⟨(R (R Z2998 u106 106) u124 124),Z7018,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4428,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1383 u28 28) u59 59),(R Z5133 u78 78),(R (R Z1383 u28 28) u59 59),(R (R Z1383 u28 28) u59 59)⟩,⟨(R u107 Z2240 107),(R Z6194 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3370,(R (R Z7303 u16 16) u80 80),Z3370,Z3370⟩⟩⟩,⟨⟨⟨Z88,Z3680,(R Z7424 u28 28),Z88⟩,⟨(R Z984 u87 87),Z4771,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1572,Z5322,Z1572,Z1572⟩,⟨(R u113 Z2519 113),(R Z6586 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z283,Z3886,Z7607,Z283⟩,⟨Z1108,(R Z4908 u78 78),Z1108,Z1108⟩,⟨(R u100 Z1880 100),Z5593,(R u100 Z1880 100),(R u100 Z1880 100)⟩,⟨Z2769,(R (R Z6920 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z414 1),Z4201,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1254,Z5031,Z1254,Z1254⟩,⟨(R u56 Z2052 56),(R Z5855 u106 106),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R Z7142 u55 55) u94 94),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u45 Z627 45),Z4484,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1409,(R Z5170 u78 78),Z1409,Z1409⟩,⟨(R u45 Z2307 45),(R (R (R Z6254 u16 16) u28 28) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3434,(R (R Z7325 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z158,Z3735,(R Z7453 u94 94),Z158⟩,⟨Z1016,Z4794,Z1016,Z1016⟩,⟨(R u63 Z1588 63),(R Z5367 u106 106),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2552 113),(R Z6690 u55 55),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z309,Z4020,(R Z7658 u94 94),Z309⟩,⟨Z1134,Z4932,Z1134,Z1134⟩,⟨(R u109 Z1924 109),(R Z5632 u106 106),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),Z6941,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z484,(R Z4232 u106 106),Z484,Z484⟩,⟨Z1306,(R Z5073 u78 78),Z1306,Z1306⟩,⟨(R u100 Z2088 100),Z6042,(R u100 Z2088 100),(R u100 Z2088 100)⟩,⟨(R u128 Z3186 128),Z7191,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z696,Z4548,Z696,Z696⟩,⟨(R Z1464 u124 124),Z5209,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2325 109),Z6302,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3491,(R (R (R Z7344 u16 16) u80 80) u94 94),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3577,(R (R (R Z7368 u16 16) u80 80) u94 94),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4704,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1515 u94 94),(R Z5252 u106 106),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6416 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z194,Z3827,Z7520,Z194⟩,⟨Z1037,Z4839,Z1037,Z1037⟩,⟨Z1656,Z5438,Z1656,Z1656⟩,⟨Z2628,Z6781,Z2628,Z2628⟩⟩,⟨⟨Z359,(R Z4100 u106 106),(R (R (R Z7738 u28 28) u55 55) u94 94),Z359⟩,⟨(R (R u23 Z1173 23) u55 55),Z4979,(R (R u23 Z1173 23) u55 55),(R (R u23 Z1173 23) u55 55)⟩,⟨Z1979,Z5691,Z1979,Z1979⟩,⟨(R u60 Z2959 60),(R Z6983 u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u107 Z551 107),Z4332,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1348,(R Z5116 u78 78),Z1348,Z1348⟩,⟨(R u107 Z2227 107),(R Z6130 u28 28),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3322,(R Z7287 u55 55),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,Z7399,(R u1 Z45 1)⟩,⟨Z931,(R Z4753 u78 78),Z931,Z931⟩,⟨Z1532,Z5290,Z1532,Z1532⟩,⟨(R u113 Z2507 113),(R (R Z6534 u28 28) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z249,Z3873,Z7576,Z249⟩,⟨Z1096,Z4876,Z1096,Z1096⟩,⟨(R Z1807 u36 36),Z5471,(R Z1807 u36 36),(R Z1807 u36 36)⟩,⟨(R u113 Z2719 113),Z6888,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z389,(R Z4160 u78 78),(R (R Z7784 u55 55) u94 94),Z389⟩,⟨(R u56 Z1219 56),Z5004,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R Z2020 u47 47) u55 55),(R Z5762 u106 106),(R (R Z2020 u47 47) u55 55),(R (R Z2020 u47 47) u55 55)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7055 u16 16) u80 80),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨Z605,Z4444,Z605,Z605⟩,⟨Z1388,(R Z5141 u78 78),Z1388,Z1388⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6218,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3378,(R (R Z7308 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3688,Z7429,(R u1 Z101 1)⟩,⟨Z989,Z4777,Z989,Z989⟩,⟨(R u63 Z1576 63),(R Z5346 u106 106),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u49 Z2524 49),Z6610,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z292,Z3988,Z7623,Z292⟩,⟨Z1112,(R Z4913 u78 78),Z1112,Z1112⟩,⟨(R u100 Z1884 100),Z5601,(R u100 Z1884 100),(R u100 Z1884 100)⟩,⟨Z2779,(R (R Z6925 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z446 65),Z4205,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1279,(R Z5045 u106 106),Z1279,Z1279⟩,⟨(R u56 Z2059 56),Z5972,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u109 Z3150 109),(R (R Z7175 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4496,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1440,(R (R Z5181 u78 78) u106 106),Z1440,Z1440⟩,⟨(R u45 Z2311 45),(R (R Z6264 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3452,(R (R Z7330 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z173,Z3760,(R Z7457 u94 94),Z173⟩,⟨Z1020,Z4802,Z1020,Z1020⟩,⟨(R u63 (R u23 Z1592 23) 63),Z5375,(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,⟨(R u113 Z2556 113),(R Z6721 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z330,(R Z4027 u106 106),Z7669,Z330⟩,⟨(R Z1143 u94 94),Z4940,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1936 109),(R Z5641 u106 106),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u56 Z2859 56),Z6959,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z506 u78 78),Z4254,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1314,(R Z5078 u78 78),Z1314,Z1314⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6056,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3201,Z7200,Z3201,Z3201⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4568 u106 106),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1468,Z5214,Z1468,Z1468⟩,⟨Z2329,(R Z6316 u94 94),Z2329,Z2329⟩,⟨Z3498,(R (R (R Z7350 u16 16) u55 55) u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3591,(R (R Z7377 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z904,Z4736,Z904,Z904⟩,⟨Z1520,Z5260,Z1520,Z1520⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6460 u94 94),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z218,Z3832,(R Z7531 u94 94),Z218⟩,⟨Z1041,Z4847,Z1041,Z1041⟩,⟨(R (R Z1672 u80 80) u94 94),Z5446,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u100 Z2664 100),(R Z6796 u28 28),(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z366,(R Z4124 u78 78),(R Z7748 u28 28),Z366⟩,⟨(R u23 Z1203 23),Z4984,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1986,Z5709,Z1986,Z1986⟩,⟨Z2971,(R Z7001 u94 94),Z2971,Z2971⟩⟩,⟨⟨(R u107 Z558 107),(R Z4348 u106 106),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1355 u94 94),(R (R Z5121 u78 78) u106 106),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2232 107),Z6142,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3327,(R (R Z7295 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,Z7411,(R u65 Z65 65)⟩,⟨Z936,(R Z4758 u78 78),Z936,Z936⟩,⟨Z1536,(R Z5301 u106 106),Z1536,Z1536⟩,⟨(R u113 Z2511 113),(R Z6550 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z263,Z3878,(R Z7593 u28 28),Z263⟩,⟨Z1100,(R Z4883 u106 106),Z1100,Z1100⟩,⟨(R u107 Z1827 107),(R Z5488 u106 106),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2734,Z6904,Z2734,Z2734⟩⟩,⟨⟨Z398,(R Z4172 u78 78),(R (R Z7791 u55 55) u94 94),Z398⟩,⟨Z1239,Z5010,Z1239,Z1239⟩,⟨Z2032,Z5769,Z2032,Z2032⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R Z7060 u16 16) u80 80),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4448 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1393,(R Z5149 u78 78),Z1393,Z1393⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6236 u16 16) u80 80),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3395,(R (R Z7314 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3712,(R Z7435 u94 94),(R u65 Z126 65)⟩,⟨Z995,Z4784,Z995,Z995⟩,⟨(R u23 Z1580 23),Z5355,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2528 49),Z6638,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z297 u78 78),Z4000,(R Z7647 u28 28),(R Z297 u78 78)⟩,⟨Z1121,(R Z4919 u78 78),Z1121,Z1121⟩,⟨(R u100 Z1888 100),Z5609,(R u100 Z1888 100),(R u100 Z1888 100)⟩,⟨(R Z2783 u120 120),(R (R Z6930 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z460,Z4210,Z460,Z460⟩,⟨Z1286,(R Z5060 u78 78),Z1286,Z1286⟩,⟨(R u56 Z2069 56),Z5984,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z3165,(R (R (R Z7179 u16 16) u80 80) u94 94),Z3165,Z3165⟩⟩,⟨⟨(R Z665 u78 78),Z4524,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1445,Z5196,Z1445,Z1445⟩,⟨(R u109 Z2315 109),(R (R Z6274 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3458,(R (R Z7335 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3764,(R Z7465 u55 55),(R u100 Z177 100)⟩,⟨Z1024,(R Z4807 u106 106),Z1024,Z1024⟩,⟨Z1610,Z5392,Z1610,Z1610⟩,⟨(R u49 Z2578 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z341,Z4031,Z7683,Z341⟩,⟨(R Z1147 u94 94),(R Z4946 u106 106),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1946,(R Z5657 u106 106),Z1946,Z1946⟩,⟨(R (R u56 (R Z2865 u55 55) 56) u64 64),Z6964,(R (R u56 (R Z2865 u55 55) 56) u64 64),(R (R u56 (R Z2865 u55 55) 56) u64 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4271,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1324,(R Z5083 u78 78),Z1324,Z1324⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6074,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),(R Z7229 u94 94),(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64)⟩⟩,⟨⟨Z764,Z4624,Z764,Z764⟩,⟨Z1488,Z5235,Z1488,Z1488⟩,⟨(R u45 Z2333 45),Z6334,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3522,(R (R (R Z7355 u16 16) u28 28) u80 80),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3559,(R (R (R Z7360 u16 16) u28 28) u80 80),(R u65 Z20 65)⟩,⟨Z776,(R Z4652 u106 106),Z776,Z776⟩,⟨Z1503,(R Z5241 u106 106),Z1503,Z1503⟩,⟨(R u45 Z2338 45),(R Z6362 u28 28),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u100 Z182 100),Z3773,(R Z7483 u55 55),(R u100 Z182 100)⟩,⟨Z1030,Z4828,Z1030,Z1030⟩,⟨Z1625,(R Z5406 u106 106),Z1625,Z1625⟩,⟨(R u113 Z2605 113),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4062,(R Z7703 u94 94),(R Z350 u87 87)⟩,⟨(R u23 Z1154 23),Z4955,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1959,(R Z5666 u106 106),Z1959,Z1959⟩,⟨(R u113 Z2937 113),(R Z6973 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z521 43),Z4294,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1335,(R Z5092 u78 78),Z1335,Z1335⟩,⟨(R u43 Z2212 43),(R Z6090 u55 55),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128),(R Z7251 u28 28),(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3603,(R (R (R Z7385 u16 16) u55 55) u80 80),(R u1 Z37 1)⟩,⟨Z921,Z4743,Z921,Z921⟩,⟨Z1525,Z5269,Z1525,Z1525⟩,⟨(R u49 Z2491 49),Z6478,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3859,Z7552,(R u65 Z231 65)⟩,⟨Z1077,Z4854,Z1077,Z1077⟩,⟨Z1731,Z5456,Z1731,Z1731⟩,⟨(R u49 Z2688 49),(R (R Z6839 u28 28) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4140 u78 78),(R Z7771 u94 94),(R Z378 u16 16)⟩,⟨(R u23 Z1209 23),Z4992,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1991,Z5727,Z1991,Z1991⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z7006 u55 55) u94 94),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4425,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1360,(R Z5130 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2237 107),Z6174,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3352,(R (R Z7300 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,Z7418,(R u65 Z70 65)⟩,⟨Z972,(R Z4766 u78 78),Z972,Z972⟩,⟨Z1541,Z5317,Z1541,Z1541⟩,⟨(R u113 Z2516 113),(R Z6574 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z273,Z3883,(R Z7601 u94 94),Z273⟩,⟨Z1105,(R Z4904 u78 78),Z1105,Z1105⟩,⟨(R u100 Z1876 100),Z5588,(R u100 Z1876 100),(R u100 Z1876 100)⟩,⟨Z2754,(R (R Z6917 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R Z404 u80 80),Z4192,(R Z7834 u55 55),(R Z404 u80 80)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5019,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2048,(R Z5826 u106 106),Z2048,Z2048⟩,⟨(R u45 Z3115 45),(R Z7098 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z617 u80 80),Z4470,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1399,(R Z5165 u78 78),Z1399,Z1399⟩,⟨(R u45 Z2300 45),(R (R Z6246 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3418,(R (R (R Z7322 u16 16) u28 28) u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,Z3719,(R Z7449 u28 28),Z141⟩,⟨Z1005,Z4791,Z1005,Z1005⟩,⟨(R u63 Z1585 63),Z5363,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2549 113),Z6674,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z304,Z4010,(R Z7654 u94 94),Z304⟩,⟨Z1128,Z4926,Z1128,Z1128⟩,⟨(R u45 Z1904 45),(R Z5626 u106 106),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z6938,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z475,Z4228,Z475,Z475⟩,⟨Z1302,(R (R Z5067 u78 78) u106 106),Z1302,Z1302⟩,⟨(R u100 Z2082 100),(R (R Z6037 u16 16) u80 80),(R u100 Z2082 100),(R u100 Z2082 100)⟩,⟨(R Z3182 u64 64),(R (R Z7186 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4532 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1456,(R Z5202 u106 106),Z1456,Z1456⟩,⟨(R u109 Z2322 109),(R (R Z6286 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3465,(R (R (R Z7340 u16 16) u55 55) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R (R (R Z7365 u16 16) u80 80) u94 94),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4676 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1510,Z5248,Z1510,Z1510⟩,⟨(R u109 Z2363 109),Z6386,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u100 Z186 100),Z3816,Z7506,(R u100 Z186 100)⟩,⟨Z1034,Z4833,Z1034,Z1034⟩,⟨(R (R Z1649 u16 16) u64 64),Z5433,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2616 113),(R (R Z6775 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z354,Z4092,(R (R Z7733 u28 28) u94 94),Z354⟩,⟨(R u23 Z1165 23),(R Z4960 u106 106),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1967,Z5685,Z1967,Z1967⟩,⟨(R u60 Z2949 60),Z6978,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u107 Z545 107),Z4317,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1342,(R Z5097 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2223 43),Z6110,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3318,(R Z7261 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R (R (R Z7392 u16 16) u55 55) u80 80),(R u1 Z42 1)⟩,⟨Z926,Z4749,Z926,Z926⟩,⟨Z1529,Z5285,Z1529,Z1529⟩,⟨(R u49 Z2502 49),(R Z6498 u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3863,Z7571,(R u65 Z239 65)⟩,⟨Z1093,(R Z4862 u106 106),Z1093,Z1093⟩,⟨(R u100 Z1770 100),Z5466,(R u100 Z1770 100),(R u100 Z1770 100)⟩,⟨(R u113 Z2713 113),(R Z6854 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z383,(R Z4148 u78 78),(R Z7778 u94 94),Z383⟩,⟨(R u56 Z1214 56),Z4997,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1995,(R Z5741 u106 106),Z1995,Z1995⟩,⟨(R u107 Z3041 107),Z7023,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4430,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R Z1384 u28 28) u59 59),(R Z5136 u78 78),(R (R Z1384 u28 28) u59 59),(R (R Z1384 u28 28) u59 59)⟩,⟨(R u107 Z2241 107),(R Z6198 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3372,(R (R (R Z7304 u16 16) u55 55) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,(R Z7425 u94 94),(R u1 Z89 1)⟩,⟨(R Z985 u87 87),Z4772,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1573,Z5325,Z1573,Z1573⟩,⟨(R u113 Z2521 113),(R (R Z6590 u55 55) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z285,Z3976,Z7608,Z285⟩,⟨Z1109,(R Z4909 u78 78),Z1109,Z1109⟩,⟨(R u100 Z1881 100),Z5596,(R u100 Z1881 100),(R u100 Z1881 100)⟩,⟨Z2770,(R (R (R Z6922 u16 16) u28 28) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),Z4202,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1255,Z5034,Z1255,Z1255⟩,⟨Z2053,Z5954,Z2053,Z2053⟩,⟨(R u109 Z3137 109),(R Z7149 u55 55),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 Z628 45),Z4488,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1410,(R (R Z5172 u78 78) u106 106),Z1410,Z1410⟩,⟨(R u45 Z2308 45),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3437,(R (R Z7326 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3756,(R Z7454 u94 94),(R Z164 u36 36)⟩,⟨Z1017,Z4797,Z1017,Z1017⟩,⟨(R u23 Z1589 23),Z5368,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2553 113),(R Z6692 u55 55),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u23 Z310 23),Z4024,Z7662,(R u23 Z310 23)⟩,⟨Z1137,Z4935,Z1137,Z1137⟩,⟨(R u109 Z1925 109),Z5633,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2852 56),Z6942,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z485,Z4234,Z485,Z485⟩,⟨Z1307,(R Z5075 u78 78),Z1307,Z1307⟩,⟨Z2090,Z6044,Z2090,Z2090⟩,⟨(R u128 Z3195 128),(R Z7192 u28 28),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R Z697 u16 16),Z4560,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1465 u124 124),Z5210,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2326 109),Z6304,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3493,(R (R Z7345 u16 16) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3578,(R (R Z7371 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4733 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1516 u94 94),Z5253,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2435,Z6450,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3829,(R (R Z7522 u28 28) u94 94),(R u1 Z195 1)⟩,⟨Z1038,Z4841,Z1038,Z1038⟩,⟨(R u128 Z1658 128),Z5441,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z6784 u94 94),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z360,Z4102,(R (R Z7739 u28 28) u94 94),Z360⟩,⟨(R (R u23 Z1174 23) u55 55),Z4980,(R (R u23 Z1174 23) u55 55),(R (R u23 Z1174 23) u55 55)⟩,⟨Z1981,(R Z5693 u106 106),Z1981,Z1981⟩,⟨(R u60 Z2960 60),(R (R Z6992 u28 28) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u107 Z554 107),Z4338,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1349,(R Z5117 u78 78),Z1349,Z1349⟩,⟨(R u107 Z2228 107),(R Z6132 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3324,Z7288,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R Z7401 u28 28),(R u65 Z62 65)⟩,⟨Z932,(R Z4755 u78 78),Z932,Z932⟩,⟨Z1533,(R Z5292 u106 106),Z1533,Z1533⟩,⟨(R u113 Z2508 113),(R Z6538 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z255,Z3874,Z7584,Z255⟩,⟨Z1097,(R Z4877 u106 106),Z1097,Z1097⟩,⟨(R u107 (R u100 Z1815 100) 107),Z5481,(R u107 (R u100 Z1815 100) 107),(R u107 (R u100 Z1815 100) 107)⟩,⟨(R u113 Z2720 113),(R Z6892 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z391,(R Z4164 u78 78),(R Z7787 u94 94),Z391⟩,⟨(R u56 Z1220 56),Z5005,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R (R Z2021 u47 47) u55 55),Z5763,(R (R Z2021 u47 47) u55 55),(R (R Z2021 u47 47) u55 55)⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R Z7056 u16 16) u80 80),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z606,(R Z4445 u106 106),Z606,Z606⟩,⟨Z1389,(R (R Z5142 u78 78) u106 106),Z1389,Z1389⟩,⟨(R u43 Z2246 43),(R Z6222 u55 55),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3380,(R (R (R Z7310 u16 16) u28 28) u80 80),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,Z7430,(R u65 Z115 65)⟩,⟨Z990,(R Z4778 u106 106),Z990,Z990⟩,⟨(R u23 Z1577 23),Z5347,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u49 Z2525 49),(R Z6618 u55 55),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3990,(R Z7627 u55 55),(R Z294 u78 78)⟩,⟨Z1113,(R Z4914 u78 78),Z1113,Z1113⟩,⟨(R u100 Z1885 100),(R Z5602 u106 106),(R u100 Z1885 100),(R u100 Z1885 100)⟩,⟨Z2780,(R (R Z6926 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z449 65),Z4206,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1281,Z5049,Z1281,Z1281⟩,⟨(R u56 Z2063 56),Z5974,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u109 Z3151 109),(R (R Z7176 u16 16) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 Z660 109),Z4508,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1441,(R Z5185 u78 78),Z1441,Z1441⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z6266 u16 16) u80 80),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3454,(R (R Z7332 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3761,(R (R Z7458 u55 55) u94 94),(R u100 Z174 100)⟩,⟨Z1021,Z4803,Z1021,Z1021⟩,⟨Z1599,Z5377,Z1599,Z1599⟩,⟨(R u113 Z2557 113),(R Z6722 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z331,(R Z4028 u106 106),Z7673,Z331⟩,⟨Z1144,Z4941,Z1144,Z1144⟩,⟨Z1939,Z5645,Z1939,Z1939⟩,⟨(R (R u56 (R Z2861 u55 55) 56) u64 64),(R Z6961 u28 28),(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4265,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1315,(R Z5080 u78 78),Z1315,Z1315⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6062 u28 28),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z3209 u94 94),Z7215,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4572,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1471,(R Z5216 u106 106),Z1471,Z1471⟩,⟨(R u45 Z2330 45),Z6318,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3512,(R (R Z7351 u16 16) u80 80),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3596,(R (R Z7379 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z906,Z4738,Z906,Z906⟩,⟨Z1521,Z5261,Z1521,Z1521⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6462,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3847,(R (R Z7536 u55 55) u94 94),(R u65 Z221 65)⟩,⟨Z1042,Z4849,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5448 u106 106),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u100 Z2670 100),Z6801,(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨Z369,(R Z4126 u78 78),(R (R Z7756 u28 28) u55 55),Z369⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z4985 u106 106),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1987,Z5710,Z1987,Z1987⟩,⟨Z2979,(R Z7002 u94 94),Z2979,Z2979⟩⟩,⟨⟨Z559,Z4352,Z559,Z559⟩,⟨(R Z1356 u94 94),(R Z5122 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2233 107),Z6150,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3328,(R (R Z7296 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R Z7413 u28 28),(R u65 Z66 65)⟩,⟨(R u23 Z941 23),(R Z4760 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1537,Z5305,Z1537,Z1537⟩,⟨(R u113 Z2512 113),(R Z6554 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z267,Z3879,(R Z7597 u94 94),Z267⟩,⟨Z1101,Z4887,Z1101,Z1101⟩,⟨(R u107 Z1828 107),Z5489,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2736 56),Z6905,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4184 u78 78),(R Z7792 u94 94),(R Z400 u80 80)⟩,⟨Z1241,Z5013,Z1241,Z1241⟩,⟨Z2038,(R Z5774 u106 106),Z2038,Z2038⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R Z7062 u16 16) u80 80),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4450,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1394,(R Z5150 u78 78),Z1394,Z1394⟩,⟨(R u107 (R u100 Z2273 100) 107),(R (R Z6238 u16 16) u80 80),(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨Z3397,(R (R Z7316 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,Z7442,(R u65 Z127 65)⟩,⟨Z996,Z4786,Z996,Z996⟩,⟨(R u63 (R u23 Z1581 23) 63),Z5356,(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨(R u49 Z2529 49),Z6646,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z298 u78 78),Z4002,(R (R Z7649 u28 28) u55 55),(R Z298 u78 78)⟩,⟨Z1122,Z4921,Z1122,Z1122⟩,⟨(R u100 Z1889 100),Z5610,(R u100 Z1889 100),(R u100 Z1889 100)⟩,⟨(R Z2784 u120 120),Z6933,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z466,Z4211,Z466,Z466⟩,⟨Z1287,(R Z5061 u78 78),Z1287,Z1287⟩,⟨(R u100 Z2076 100),(R Z5990 u28 28),(R u100 Z2076 100),(R u100 Z2076 100)⟩,⟨Z3176,(R (R Z7180 u16 16) u80 80),Z3176,Z3176⟩⟩,⟨⟨Z676,Z4528,Z676,Z676⟩,⟨Z1447,Z5197,Z1447,Z1447⟩,⟨(R u109 Z2316 109),(R (R Z6277 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3460,(R (R Z7336 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z178,Z3765,Z7474,Z178⟩,⟨Z1026,Z4808,Z1026,Z1026⟩,⟨(R (R Z1620 u87 87) u127 127),Z5395,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2579 49),(R (R Z6765 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z344,Z4032,(R (R Z7688 u28 28) u94 94),Z344⟩,⟨(R u23 Z1149 23),Z4947,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1949,Z5658,Z1949,Z1949⟩,⟨(R (R u56 Z2866 56) u64 64),Z6966,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4272,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1325,(R Z5086 u78 78),Z1325,Z1325⟩,⟨Z2175,Z6078,Z2175,Z2175⟩,⟨(R (R u63 (R (R (R Z3236 u47 47) u55 55) u59 59) 63) u64 64),Z7234,(R (R u63 (R (R (R Z3236 u47 47) u55 55) u59 59) 63) u64 64),(R (R u63 (R (R (R Z3236 u47 47) u55 55) u59 59) 63) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4626 u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1489,Z5236,Z1489,Z1489⟩,⟨(R u45 Z2334 45),(R Z6338 u55 55),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3528,(R (R (R Z7356 u16 16) u28 28) u80 80),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35994 ok35994)
