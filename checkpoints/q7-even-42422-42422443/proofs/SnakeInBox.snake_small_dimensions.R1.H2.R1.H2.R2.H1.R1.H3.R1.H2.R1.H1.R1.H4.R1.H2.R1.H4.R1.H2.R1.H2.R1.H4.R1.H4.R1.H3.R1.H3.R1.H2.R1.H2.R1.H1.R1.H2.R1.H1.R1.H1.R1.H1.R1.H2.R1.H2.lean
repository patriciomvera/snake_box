import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s28330 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3408225) (lf 90119) (lf 90119)) (node (lf 12013838499) (lf 139648580960302) (lf 12013838499) (lf 12013838499)) (node (lf 598085) (lf 112157702864972) (lf 598085) (lf 598085)) (node (lf 16980484301) (lf 990900779202691086) (lf 16980484301) (lf 16980484301))) (node (node (lf 1138699) (lf 125354929856612) (lf 1138699) (lf 1138699)) (node (lf 1351104630041640972) (lf 918833285130780716) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698602707) (lf 1144040757645934694) (lf 14698602707) (lf 14698602707)) (node (lf 17114783975) (lf 990899680227917846) (lf 17114783975) (lf 17114783975))) (node (node (lf 12147925139) (lf 918834388467810358) (lf 12147925139) (lf 12147925139)) (node (lf 31339772796951) (lf 102259816349742) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610379350219) (lf 124806382272550) (lf 122610379350219) (lf 122610379350219)) (node (lf 9445881521099734106302) (lf 140749300875302) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10805797013) (lf 119855827861588) (lf 10805797013) (lf 10805797013)) (node (lf 1564735) (lf 9371981916323250487348) (lf 1564735) (lf 1564735)) (node (lf 9003074083391570215076) (lf 7969633027961332547596) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408175) (lf 990899682912272446) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1204363) (lf 3457387) (lf 1204363) (lf 1204363)) (node (lf 1026913085091496068) (lf 102265185222714) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6107553867) (lf 119852807913550) (lf 6107553867) (lf 6107553867)) (node (lf 974965) (lf 6789122476433113088020) (lf 974965) (lf 974965))) (node (node (lf 1155085) (lf 125351036813317) (lf 1155085) (lf 1155085)) (node (lf 11879645328) (lf 981886979388424236) (lf 11879645328) (lf 11879645328)) (node (lf 52232775721031) (lf 140752723230734) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248887001) (lf 792723705108398112) (lf 17248887001) (lf 17248887001))) (node (node (lf 7895918115861830975622) (lf 102263641718842) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 100617327796375) (lf 7516880942) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353229) (lf 15235514544) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 14765490352) (lf 3211529) (lf 3211529))) (node (node (lf 12684796045) (lf 1144031962157006934) (lf 12684796045) (lf 12684796045)) (node (lf 105015844192414) (lf 981884780365332534) (lf 105015844192414) (lf 105015844192414)) (node (lf 62129454227529) (lf 855780695619387404) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391803) (lf 140752388325470) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 8486322021408760414342) (lf 119857371365454) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112713566560397) (lf 1144040757645852750) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 1044931880506163220) (lf 2023651) (lf 2023651))) (node (node (lf 2214731791) (lf 117656670355502) (lf 2214731791) (lf 2214731791)) (node (lf 12550824099) (lf 7516880940) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 124809334931478) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056411) (lf 7969822190140798730272) (lf 2056411) (lf 2056411))) (node (node (lf 10805780631) (lf 112159112200268) (lf 10805780631) (lf 10805780631)) (node (lf 11511025036863824265240) (lf 8486322028001467220020) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 140202699579551) (lf 124807858847814) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178773) (lf 120959568052294) (lf 3178773) (lf 3178773))) (node (node (lf 122606352326807) (lf 126451354222599) (lf 122606352326807) (lf 122606352326807)) (node (lf 14161633475) (lf 1144014369366868022) (lf 14161633475) (lf 14161633475)) (node (lf 909387) (lf 792714907807285262) (lf 909387) (lf 909387)) (lf 3293509))) (node (node (node (lf 79791760605869320014184452) (lf 119855827861509) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637749925) (lf 1135032461027147876) (lf 15637749925) (lf 15637749925)) (node (lf 6375989263) (lf 1026938370301657174) (lf 6375989263) (lf 6375989263)) (node (lf 2007269) (lf 7969714098252183502870) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 98964972666932) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 819754091852234798) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401685) (lf 1022424878290599968) (lf 5973401685) (lf 5973401685)) (node (lf 9445872513900345000124) (lf 120958091558948) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10671579275) (lf 9060384846) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559979) (lf 98961684283444) (lf 105016045559979) (lf 105016045559979)) (node (lf 1892579) (lf 124809335324742) (lf 1892579) (lf 1892579)) (node (lf 3178789) (lf 8191246182614638837816) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627843104918) (lf 112160789856300) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 47834058006599) (lf 8043744288718243676218) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056395) (lf 103365905334286) (lf 2056395) (lf 2056395)) (lf 3473749)))) (node (node (node (node (lf 548875) (lf 3391845) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 1035926880945750068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 860233) (lf 112157702914124) (lf 860233) (lf 860233)) (node (lf 8523751535) (lf 999920073085534222) (lf 8523751535) (lf 8523751535))) (node (node (lf 5033271307) (lf 10604306544) (lf 5033271307) (lf 5033271307)) (node (lf 11068532857727317475340) (lf 981883680853491756) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569875) (lf 1022398488668962828) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 792721505682456602) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832447000599) (lf 1026920779524898870) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 112155823800366) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 1022421580158320678) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249059068) (lf 855785096081817656) (lf 17249059068) (lf 17249059068))) (node (node (lf 10403094669) (lf 8926396500) (lf 10403094669) (lf 10403094669)) (node (lf 4228309039) (lf 7527109351664846848054) (lf 4228309039) (lf 4228309039)) (node (lf 108203214782563847118798918) (lf 7231790286609372577804) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391797) (lf 1153040264614051902) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 1026922980225876026) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 981902372551442510) (lf 13758980291) (lf 13758980291)) (node (lf 974947) (lf 1153009475469443092) (lf 974947) (lf 974947))) (node (node (lf 13758472331) (lf 9060614188) (lf 13758472331) (lf 13758472331)) (node (lf 3557187619) (lf 112155823800364) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 103364025933844) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153056760913527000) (lf 7305658338692754096160) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1253401) (lf 1026922978548154426) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 119854284357678) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376087631) (lf 17181925552) (lf 6376087631) (lf 6376087631)) (node (lf 3326217) (lf 882809992380973118) (lf 3326217) (lf 3326217))) (node (node (lf 846764701211852940) (lf 119855693824090) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4228325409) (lf 1144014369366589494) (lf 4228325409) (lf 4228325409)) (node (lf 13282160193960214593576) (lf 120958091362316) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3522875))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 138549069316174) (lf 2751782949) (lf 2751782949)) (node (lf 130305886822541) (lf 119854284357716) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859795) (lf 972880883537870868) (lf 1859795) (lf 1859795))) (node (node (lf 270353) (lf 126450682675205) (lf 270353) (lf 270353)) (node (lf 31339638579221) (lf 117655261069356) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 103364428587034) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436586065756268) (lf 999902482107449376) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563877013) (lf 963882479503720524) (lf 14563877013) (lf 14563877013)) (node (lf 12416639129) (lf 7527109350565335220276) (lf 12416639129) (lf 12416639129)) (node (lf 139652943790238) (lf 15235514556) (lf 139652943790238) (lf 139652943790238)) (node (lf 3293461) (lf 120960776011864) (lf 3293461) (lf 3293461))) (node (node (lf 87421577519247) (lf 1144040757645852677) (lf 87421577519247) (lf 87421577519247)) (node (lf 55531042086981) (lf 918836586081779770) (lf 55531042086981) (lf 55531042086981)) (node (lf 614443) (lf 6124994650483552600078) (lf 614443) (lf 614443)) (lf 3227975))) (node (node (node (lf 1646727) (lf 10604290092) (lf 1646727) (lf 1646727)) (node (lf 8560118009301034123428) (lf 138549069316208) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 647245) (lf 1135024762163953750) (lf 647245) (lf 647245)) (node (lf 16443547829) (lf 828759098526203926) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403111059) (lf 981883683739484212) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025317) (lf 981883680853491758) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691760790363645214744) (lf 1022439171941974048) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14093884496544902529086) (lf 972880884611612708) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14698111123) (lf 119855827861582) (lf 14698111123) (lf 14698111123)) (node (lf 103916399583387) (lf 1144013269854961716) (lf 103916399583387) (lf 103916399583387)) (node (lf 57731139018789) (lf 124809335472216) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162407) (lf 882809993186279486) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 126454441230380) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 981886980865081402) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194661) (lf 120958091378702) (lf 7584194661) (lf 7584194661)) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 1138821) (lf 1138821)) (node (lf 29140078370853) (lf 918834390145531958) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012103) (lf 9371927886321861476428) (lf 15638012103) (lf 15638012103)) (node (lf 7449927759) (lf 5903633724897170210836) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403029131) (lf 98964972404780) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567594852390) (lf 918834384642424876) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327135043605) (lf 1022435872064864268) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001657) (lf 828759098794639386) (lf 17249001657) (lf 17249001657))) (node (node (lf 10256777044238889312262) (lf 100064484524086) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101717107957911) (lf 5637783598) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675210) (lf 140752723427366) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 120958628528184) (lf 3260675) (lf 3260675))) (node (node (lf 14832328845) (lf 981902375571374166) (lf 14832328845) (lf 14832328845)) (node (lf 69823216705591) (lf 9371783759039157452854) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407143297191) (lf 6125039685380314759180) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522869) (lf 999920076709412932) (lf 3522869) (lf 3522869)))) (node (node (node (lf 106501) (lf 3391859) (lf 106501) (lf 106501)) (node (lf 88858040197222780681601030) (lf 112160789872716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698504331) (lf 1035947767908483150) (lf 14698504331) (lf 14698504331)) (node (lf 811059) (lf 1153012774004375572) (lf 811059) (lf 811059))) (node (node (lf 9961448974183116652550) (lf 139646432804871) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959840787) (lf 1144026463994478636) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215052822) (lf 1022439171136667668) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153056760108089528) (lf 882802294725836832) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 5972893719) (lf 102263641997370) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651826838) (lf 126451354222638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523604047) (lf 1022435875017654328) (lf 8523604047) (lf 8523604047)) (node (lf 3260685) (lf 999903582692819006) (lf 3260685) (lf 3260685))) (node (node (lf 990895282450497676) (lf 1035953265466703877) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 21475295264) (lf 981884781841825846) (lf 21475295264) (lf 21475295264)) (node (lf 15638241481) (lf 846777894411108364) (lf 15638241481) (lf 15638241481)) (lf 3408193))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 7046766629) (lf 10604118100) (lf 7046766629) (lf 7046766629)) (node (lf 1062962225558880396) (lf 126451354222676) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007157) (lf 8191246162823429537812) (lf 2007157) (lf 2007157))) (node (node (lf 10805715085) (lf 139646903238702) (lf 10805715085) (lf 10805715085)) (node (lf 11363716797751741530148) (lf 1135026961187029036) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 135804116066455) (lf 140752723329050) (lf 135804116066455) (lf 135804116066455)) (node (lf 208915598835820) (lf 8560181050895361425440) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1269787) (lf 1035940071326973957) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 8412553066105004310580) (lf 1531963) (lf 1531963)) (node (lf 778273) (lf 17181409379) (lf 778273) (lf 778273)) (node (lf 3227927) (lf 127558114213992) (lf 3227927) (lf 3227927))) (node (node (lf 122606218076303) (lf 138547525812336) (lf 122606218076303) (lf 122606218076303)) (node (lf 125907840311491) (lf 981886979388588090) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056429) (lf 792721504877150222) (lf 2056429) (lf 2056429)) (lf 3195211))) (node (node (node (lf 1646725) (lf 102265185673274) (lf 1646725) (lf 1646725)) (node (lf 3959791659) (lf 112155286683692) (lf 3959791659) (lf 3959791659)) (node (lf 925773) (lf 9371972930014716657754) (lf 925773) (lf 925773)) (node (lf 8523800631) (lf 120958091444246) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 1035926879402246196) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 1144013269854748718) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1794139) (lf 1022408385884373028) (lf 1794139) (lf 1794139)) (node (lf 141304358953183) (lf 990910676283883556) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 102815008776339) (lf 8926396494) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227824150619963546) (lf 8486466143189543338036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 130307766132901) (lf 124809469722718) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326247) (lf 1044939579771912254) (lf 3326247) (lf 3326247))) (node (node (lf 10805829777) (lf 112160789856302) (lf 10805829777) (lf 10805829777)) (node (lf 8486466154191170060422) (lf 9298185936127558189114) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501029) (lf 1153022669206519822) (lf 8389501029) (lf 8389501029)) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 100066162245686) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1044953874296258756) (lf 9371981929517390020684) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449731119) (lf 5903651739295679725588) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 8926117932) (lf 11476787339) (lf 11476787339)) (node (lf 1450152) (lf 918836583665713196) (lf 1450152) (lf 1450152)) (node (lf 12544308434414017740820) (lf 1022405085873045518) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17248985305) (lf 972874286870757402) (lf 17248985305) (lf 17248985305))) (node (node (lf 118208171532435) (lf 1144014369836744758) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107859607) (lf 126450682937390) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 104465416609854) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3514795) (lf 104466222547006) (lf 3514795) (lf 3514795))) (node (node (lf 14832378005) (lf 1035945571099918422) (lf 14832378005) (lf 14832378005)) (node (lf 105015911309471) (lf 918834387058524214) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076843046387410583718) (lf 792723703766220812) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277113) (lf 8560289158177139441734) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1155205) (lf 3252619) (lf 1155205) (lf 1155205)) (node (lf 88859811120685952352403462) (lf 112160790151244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7315497029) (lf 1135032458745249870) (lf 7315497029) (lf 7315497029)) (node (lf 2056437) (lf 882802293920530452) (lf 2056437) (lf 2056437))) (node (node (lf 86871083442310) (lf 112159112134702) (lf 86871083442310) (lf 86871083442310)) (node (lf 12148170899) (lf 125351037091884) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 103364160151574) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007707) (lf 999895885037682720) (lf 1007707) (lf 1007707))) (node (node (lf 3825475609) (lf 112159112151116) (lf 3825475609) (lf 3825475609)) (node (lf 31339772813353) (lf 6863008549512073887796) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825364418639) (lf 124807321976894) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244303) (lf 120959433834564) (lf 3244303) (lf 3244303))) (node (node (lf 105014166282395) (lf 1135032458745249799) (lf 105014166282395) (lf 105014166282395)) (node (lf 13624713411) (lf 9371972910223507357750) (lf 13624713411) (lf 13624713411)) (node (lf 893027) (lf 140750105968652) (lf 893027) (lf 893027)) (lf 3178821))) (node (node (node (lf 335889) (lf 3506559) (lf 335889) (lf 335889)) (node (lf 12416524455) (lf 1035947771666677850) (lf 12416524455) (lf 12416524455)) (node (lf 6375989323) (lf 1144052852273938516) (lf 6375989323) (lf 6375989323)) (node (lf 7852564565) (lf 792718206879088662) (lf 7852564565) (lf 7852564565))) (node (node (lf 1204243) (lf 918833288956182580) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 126451354222636) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 1022418281220735008) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664395965) (lf 828759099465728036) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1270064574753816586) (lf 1135019265209892940) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 11585104751532957909018) (lf 8412634130898297126964) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 843875) (lf 1044959920871243838) (lf 843875) (lf 843875)) (node (lf 3195163) (lf 140753059053672) (lf 3195163) (lf 3195163))) (node (node (lf 122608365592727) (lf 1144052852877934716) (lf 122608365592727) (lf 122608365592727)) (node (lf 1026930679425286276) (lf 1144016568389845050) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958091) (lf 1153011674090078222) (lf 1958091) (lf 1958091)) (lf 3490125))) (node (node (node (lf 1384601) (lf 10604306510) (lf 1384601) (lf 1384601)) (node (lf 12550758563) (lf 7516569644) (lf 12550758563) (lf 12550758563)) (node (lf 1728595) (lf 9371981942711529554020) (lf 1728595) (lf 1728595)) (node (lf 2089207) (lf 972880883672088598) (lf 2089207) (lf 2089207))) (node (node (lf 46732801155093) (lf 98965107114036) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 1026920777309929518) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765696389844702937114) (lf 124807187562532) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304358756543) (lf 855780697364217894) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 120409073901723) (lf 139646433083397) (lf 120409073901723) (lf 120409073901723)) (node (lf 139100906021045) (lf 1026919678603984948) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074085041039229124) (lf 140754334498910) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457325) (lf 120960776110168) (lf 3457325) (lf 3457325))) (node (node (lf 3422871587) (lf 119857371365422) (lf 3422871587) (lf 3422871587)) (node (lf 4899528773) (lf 112155823816780) (lf 4899528773) (lf 4899528773)) (node (lf 8389500973) (lf 140750105985038) (lf 8389500973) (lf 8389500973)) (lf 3490139))))) (node (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 11476983971) (lf 98966650339380) (lf 11476983971) (lf 11476983971)) (node (lf 5973286981) (lf 1135019264605536332) (lf 5973286981) (lf 5973286981)) (node (lf 138554371768524) (lf 1153030365788028942) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 1006739467) (lf 126454441230341) (lf 1006739467) (lf 1006739467)) (node (lf 1351139264859291684) (lf 98961281417260) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 14430134467) (lf 9372081023002843512934) (lf 14430134467) (lf 14430134467)) (node (lf 17114783959) (lf 1153029266813255702) (lf 17114783959) (lf 17114783959))) (node (node (lf 12147957909) (lf 100064618463286) (lf 12147957909) (lf 12147957909)) (node (lf 34638441930775) (lf 102262098051118) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610379350171) (lf 1022418281623388198) (lf 122610379350171) (lf 122610379350171)) (node (lf 9445881521099733975230) (lf 1044938478783889446) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10805797005) (lf 125353251864660) (lf 10805797005) (lf 10805797005)) (node (lf 4228341815) (lf 1135006070466281524) (lf 4228341815) (lf 4228341815)) (node (lf 1892455) (lf 5903624713299868942348) (lf 1892455) (lf 1892455)) (node (lf 3440943) (lf 990900782423916606) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 8412526037914533249156) (lf 102265185271866) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107521091) (lf 7516880974) (lf 6107521091) (lf 6107521091)) (node (lf 958563) (lf 846764700808249364) (lf 958563) (lf 958563))) (node (node (lf 9887652990688889487364) (lf 125353251864620) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 102262098051116) (lf 1466419) (lf 1466419)) (node (lf 65427317923927) (lf 140754333843470) (lf 65427317923927) (lf 65427317923927)) (node (lf 17248886969) (lf 846766900636844064) (lf 17248886969) (lf 17248886969))) (node (node (lf 7896026202252887867526) (lf 963872583899070522) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 139646433132590) (lf 105015642742935) (lf 105015642742935)) (node (lf 138553297944780) (lf 17181311075) (lf 138553297944780) (lf 138553297944780)) (node (lf 3227913) (lf 122058408591454) (lf 3227913) (lf 3227913))) (node (node (lf 14832279693) (lf 1026940570734198874) (lf 14832279693) (lf 14832279693)) (node (lf 139650796044470) (lf 1026920777310126134) (lf 139650796044470) (lf 139650796044470)) (node (lf 62129454227497) (lf 882802293383659532) (lf 62129454227497) (lf 62129454227497)) (lf 3440955))) (node (node (node (lf 122887) (lf 3391869) (lf 122887) (lf 122887)) (node (lf 1035927981128999046) (lf 125354929586254) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 121509793849485) (lf 138546787516494) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023635) (lf 140749300727828) (lf 2023635) (lf 2023635))) (node (node (lf 139279) (lf 117656804573230) (lf 139279) (lf 139279)) (node (lf 12550824083) (lf 139646433132588) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 1022439171270885398) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056379) (lf 882808891795603488) (lf 2056379) (lf 2056379))) (node (node (lf 12416393367) (lf 112155823800327) (lf 12416393367) (lf 12416393367)) (node (lf 101717107974297) (lf 819754095744565300) (lf 101717107974297) (lf 101717107974297)) (node (lf 139652943790294) (lf 118759873077336) (lf 139652943790294) (lf 139652943790294)) (node (lf 3195157) (lf 999907980739330118) (lf 3195157) (lf 3195157))) (node (node (lf 105014166282383) (lf 126452897808486) (lf 105014166282383) (lf 105014166282383)) (node (lf 8338874188302428700867) (lf 9372080996614564446262) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909355) (lf 8191020979543525720078) (lf 909355) (lf 909355)) (lf 3342661))) (node (node (node (lf 1187975) (lf 126452897726469) (lf 1187975) (lf 1187975)) (node (lf 12416589993) (lf 1144039660281905252) (lf 12416589993) (lf 12416589993)) (node (lf 43435743043599) (lf 9298185951520720978006) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007221) (lf 1153009475603660822) (lf 2007221) (lf 2007221))) (node (node (lf 10403094675) (lf 98961684070407) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 918833285130780718) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401673) (lf 1022425977802244128) (lf 5973401673) (lf 5973401673)) (node (lf 9335178535360133824700) (lf 1044931881579905060) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12550660251) (lf 117656804573262) (lf 12550660251) (lf 12550660251)) (node (lf 105016045559963) (lf 981883680853704756) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859779) (lf 1022439174492110918) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 990910677626060856) (lf 3195173) (lf 3195173))) (node (node (lf 8191210140627843104910) (lf 10603839532) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 56630687948871) (lf 8412679170193105797178) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 855780695753605134) (lf 1663147) (lf 1663147)) (lf 3490133)))) (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 98966650617908) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 963882477960216652) (lf 7047159881) (lf 7047159881)) (node (lf 7584211023) (lf 8560289127390813863950) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812062219) (lf 138549069389948) (lf 1812062219) (lf 1812062219)) (node (lf 1351139264859242508) (lf 98963563118636) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 981902380672499858) (lf 1022405085738827788) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 846764701210902554) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256632912558071889926) (lf 1035927976698888197) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730989123407855654) (lf 981896874993221678) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610245066907) (lf 1022425978204897318) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162371) (lf 882806693846089784) (lf 3162371) (lf 3162371))) (node (node (lf 12684845205) (lf 9060614228) (lf 12684845205) (lf 12684845205)) (node (lf 8523341879) (lf 837769591484006454) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563847118798886) (lf 5903633720499123699724) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424565) (lf 999920076306759742) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 102265185501242) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698520779) (lf 1035945568885194830) (lf 14698520779) (lf 14698520779)) (node (lf 974931) (lf 792723704303091732) (lf 974931) (lf 974931))) (node (node (lf 13758505101) (lf 138547391594540) (lf 13758505101) (lf 13758505101)) (node (lf 3557187603) (lf 981896874993221676) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215151174) (lf 124807187431444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153056760913526968) (lf 828759099197292576) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1677910037) (lf 1026922976333217799) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925158) (lf 1144034160575987758) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523604059) (lf 103366441852984) (lf 8523604059) (lf 8523604059)) (node (lf 3178765) (lf 891817191635730494) (lf 3178765) (lf 3178765))) (node (node (lf 990879889287708812) (lf 119855828041818) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 21475344440) (lf 1026920777310175286) (lf 21475344440) (lf 21475344440)) (node (lf 15638257893) (lf 999895883695505420) (lf 15638257893) (lf 15638257893)) (lf 3277119))) (node (node (node (lf 1171591) (lf 3506557) (lf 1171591) (lf 1171591)) (node (lf 3825541159) (lf 139648580960334) (lf 3825541159) (lf 3825541159)) (node (lf 130306960629901) (lf 1135026961187029076) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859763) (lf 120958896734228) (lf 1859763) (lf 1859763))) (node (node (lf 9731956877) (lf 126452763508782) (lf 9731956877) (lf 9731956877)) (node (lf 29140480991253) (lf 1135024762163740716) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068487) (lf 124807187480602) (lf 135804653068487) (lf 135804653068487)) (node (lf 208915598884980) (lf 7969849211738563002400) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 12416458905) (lf 981896874993221637) (lf 12416458905) (lf 12416458905)) (node (lf 12416622761) (lf 837768491972378676) (lf 12416622761) (lf 12416622761)) (node (lf 139652943757470) (lf 122058407960670) (lf 139652943757470) (lf 139652943757470)) (node (lf 3326229) (lf 999917876343980120) (lf 3326229) (lf 3326229))) (node (node (lf 105014032031895) (lf 1144040758115811430) (lf 105014032031895) (lf 105014032031895)) (node (lf 97926090784102505085681668) (lf 9371864826031473524794) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288176133264657432618) (lf 846759202847375374) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3260743))) (node (node (node (lf 1187973) (lf 10603560967) (lf 1187973) (lf 1187973)) (node (lf 1400875) (lf 139648580960368) (lf 1400875) (lf 1400875)) (node (lf 7583948877) (lf 1144031961552912470) (lf 7583948877) (lf 7583948877)) (node (lf 2023543) (lf 103365905399830) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1026919680013271092) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 1026919677798285358) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384969) (lf 1044959918857977888) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902398014) (lf 999902482375884836) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12550627467) (lf 125353251864654) (lf 12550627467) (lf 12550627467)) (node (lf 105015911211163) (lf 1026919677798547508) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076773038304280644) (lf 1022439175700070488) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211559) (lf 972881985733853246) (lf 3211559) (lf 3211559))) (node (node (lf 270361) (lf 10604118060) (lf 270361) (lf 270361)) (node (lf 127008023044291) (lf 9298140900131284402234) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389533805) (lf 999895883829723150) (lf 8389533805) (lf 8389533805)) (lf 3473751)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 100066161967158) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564270277) (lf 1026932872743518284) (lf 14564270277) (lf 14564270277)) (node (lf 7449927727) (lf 6789077440436839301140) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 100064484048940) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 100060793061420) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12544308436063486623812) (lf 124809334849548) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577798361) (lf 103365905432602) (lf 16577798361) (lf 16577798361))) (node (node (lf 100615985504407) (lf 100064618741814) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091751) (lf 117653516173358) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956933029675162) (lf 124806919225400) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326211) (lf 999900284157935672) (lf 3326211) (lf 3326211))) (node (node (lf 14832607387) (lf 1026938371710943318) (lf 14832607387) (lf 14832607387)) (node (lf 69823216705583) (lf 918834384776822838) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805189808295) (lf 792721504742932492) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408183) (lf 140752253911108) (lf 3408183) (lf 3408183)))) (node (node (node (lf 172037) (lf 3424627) (lf 172037) (lf 172037)) (node (lf 88859811084653856798556166) (lf 981896879556739148) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 119854284357710) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 828759098391986196) (lf 679987) (lf 679987))) (node (node (lf 9961593089371192508422) (lf 98964972404782) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12282405043) (lf 5637783596) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038389123694614) (lf 1044959918052671508) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153055660596461752) (lf 891809493980594208) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 2214797333) (lf 1135009369605242938) (lf 2214797333) (lf 2214797333)) (node (lf 9076653868811560468630) (lf 138546787516462) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909938767) (lf 1044959920468590648) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293453) (lf 1044939578966605886) (lf 3293453) (lf 3293453))) (node (node (lf 990895282853150860) (lf 125353251962980) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1597507) (lf 9298140897932261146678) (lf 1597507) (lf 1597507)) (node (lf 15638241449) (lf 855787292689154060) (lf 15638241449) (lf 15638241449)) (lf 3473729))) (node (node (node (lf 204807) (lf 3408255) (lf 204807) (lf 204807)) (node (lf 7046897705) (lf 138549069316180) (lf 7046897705) (lf 7046897705)) (node (lf 1062970472097464460) (lf 1144040757645852756) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8389566565) (lf 1153030366190682132) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879456909) (lf 139647037456430) (lf 11879456909) (lf 11879456909)) (node (lf 11363716797751741530132) (lf 1144034160575987756) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9076798002144061571270) (lf 1022407286104293408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224719037) (lf 990910676015448096) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 50031738707987) (lf 112159112429644) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576115739) (lf 837768494254080052) (lf 34638576115739) (lf 34638576115739)) (node (lf 729121) (lf 17181925564) (lf 729121) (lf 729121)) (node (lf 3277079) (lf 17181671600) (lf 3277079) (lf 3277079))) (node (node (lf 122608365592731) (lf 139646903238768) (lf 122608365592731) (lf 122608365592731)) (node (lf 125907840344261) (lf 1035930175722340410) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941707) (lf 6789122473134578204686) (lf 1941707) (lf 1941707)) (lf 3375437))) (node (node (node (lf 1253521) (lf 112160790323276) (lf 1253521) (lf 1253521)) (node (lf 3020251147) (lf 5234868268) (lf 3020251147) (lf 3020251147)) (node (lf 925769) (lf 1035947768579670106) (lf 925769) (lf 925769)) (node (lf 7986798679) (lf 999895884366594070) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 98963563118597) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 837769590141796398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232909840411) (lf 124806382256164) (lf 52232909840411) (lf 52232909840411)) (node (lf 141304358953151) (lf 999920074561929252) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 120407194820755) (lf 9060614222) (lf 120407194820755) (lf 120407194820755)) (node (lf 9224218816401005428890) (lf 963869283820683316) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 134705812644005) (lf 127558584336488) (lf 134705812644005) (lf 134705812644005)) (node (lf 3375405) (lf 120959433932868) (lf 3375405) (lf 3375405))) (node (node (lf 88521290481808) (lf 10603839534) (lf 88521290481808) (lf 88521290481808)) (node (lf 1035945575462789254) (lf 1035930176393625658) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315693645) (lf 855787292823371790) (lf 7315693645) (lf 7315693645)) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 1135007172259708982) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 1135019264605814860) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 792718206744870932) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476885643) (lf 9060335660) (lf 11476885643) (lf 11476885643)) (node (lf 11879645328) (lf 102259816349740) (lf 11879645328) (lf 11879645328)) (node (lf 12544308436063486509076) (lf 103363623280654) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17248985273) (lf 120958091477018) (lf 17248985273) (lf 17248985273))) (node (node (lf 118209782145171) (lf 1144014369366392839) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 7516831790) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103053766861) (lf 124807321878590) (lf 139103053766861) (lf 139103053766861)) (node (lf 3547567) (lf 107764757430340) (lf 3547567) (lf 3547567))) (node (node (lf 12684894349) (lf 117656670568534) (lf 12684894349) (lf 12684894349)) (node (lf 140200551866551) (lf 9298077847537477845046) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076870067985174806694) (lf 792724803277864972) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309881) (lf 999920078051590232) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (node (lf 127005875298467) (lf 1144026466142371916) (lf 127005875298467) (lf 127005875298467)) (node (lf 5167947789) (lf 1144039658134208590) (lf 5167947789) (lf 5167947789)) (node (lf 2007267) (lf 972874286468104212) (lf 2007267) (lf 2007267))) (node (node (lf 86871016292486) (lf 8926117934) (lf 86871016292486) (lf 86871016292486)) (node (lf 12550856883) (lf 7516831788) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881991) (lf 124807187447830) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007675) (lf 1044931881311469600) (lf 1007675) (lf 1007675))) (node (node (lf 5972959257) (lf 112155421147143) (lf 5972959257) (lf 5972959257)) (node (lf 3825655849) (lf 7527091336166825705524) (lf 3825655849) (lf 3825655849)) (node (lf 140202699612375) (lf 107764756799556) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260687) (lf 999906881227702340) (lf 3260687) (lf 3260687))) (node (node (lf 122606352326811) (lf 1144039658604183652) (lf 122606352326811) (lf 122606352326811)) (node (lf 14161584323) (lf 1035927977370370102) (lf 14161584323) (lf 14161584323)) (node (lf 893003) (lf 990896381021896716) (lf 893003) (lf 893003)) (lf 3195205))) (node (node (node (lf 598033) (lf 3539327) (lf 598033) (lf 598033)) (node (lf 15637749927) (lf 119857371545690) (lf 15637749927) (lf 15637749927)) (node (lf 5302214671) (lf 981902374027870294) (lf 5302214671) (lf 5302214671)) (node (lf 7852564533) (lf 792721505414021142) (lf 7852564533) (lf 7852564533))) (node (node (lf 1543675923) (lf 918833285130780679) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 1144040757645852716) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061472918) (lf 103364831240224) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104127525053) (lf 103365905514532) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1270064576834265106) (lf 1144026464464650316) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 11585104751532957843482) (lf 8486421107193269551156) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 811075) (lf 124809335308356) (lf 811075) (lf 811075)) (node (lf 3244315) (lf 972880885953790008) (lf 3244315) (lf 3244315))) (node (node (lf 122608365592719) (lf 10603577388) (lf 122608365592719) (lf 122608365592719)) (node (lf 1026932878448541828) (lf 963872580610719802) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958059) (lf 7305658328797149446158) (lf 1958059) (lf 1958059)) (lf 3260753))) (node (node (node (lf 1646745) (lf 10604306516) (lf 1646745) (lf 1646745)) (node (lf 12550758539) (lf 139646432821292) (lf 12550758539) (lf 12550758539)) (node (lf 5839167571) (lf 1135032458745348196) (lf 5839167571) (lf 5839167571)) (node (lf 2023655) (lf 120958896750614) (lf 2023655) (lf 2023655))) (node (node (lf 10182836929063844724740) (lf 1135006071070359604) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1499191) (lf 100063074762798) (lf 1499191) (lf 1499191)) (node (lf 12765696388194831515674) (lf 124809335046180) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 140204310257855) (lf 882802295128490022) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 120409073868947) (lf 139646433083399) (lf 120409073868947) (lf 120409073868947)) (node (lf 16980091067) (lf 9298185932829023305780) (lf 16980091067) (lf 16980091067)) (node (lf 9003074085041039229092) (lf 140753059471464) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506477) (lf 999917877149286488) (lf 3506477) (lf 3506477))) (node (node (lf 87650737709102135901454371) (lf 125354929586222) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 598087) (lf 963882476215320652) (lf 598087) (lf 598087)) (node (lf 7315497005) (lf 7305793436785970806798) (lf 7315497005) (lf 7315497005)) (lf 3539291))))) (node (node (node (node (node (lf 548871) (lf 3514795) (lf 548871) (lf 548871)) (node (lf 12013854883) (lf 98966650388532) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 1144026463994495052) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 8191327224318187470862) (lf 1957999) (lf 1957999))) (node (node (lf 1812045835) (lf 126454441500774) (lf 1812045835) (lf 1812045835)) (node (lf 11068532857727317475340) (lf 98961684070444) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14430134419) (lf 1144052852273938544) (lf 14430134419) (lf 14430134419)) (node (lf 17114783927) (lf 1153040261929697302) (lf 17114783927) (lf 17114783927))) (node (node (lf 810731505810817156) (lf 963870384875814966) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65425170178103) (lf 1144016568389681198) (lf 65425170178103) (lf 65425170178103)) (node (lf 121510733439179) (lf 103365233893414) (lf 121510733439179) (lf 121510733439179)) (node (lf 9408965512754617893054) (lf 8191246172719034187814) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12684894363) (lf 125351037140999) (lf 12684894363) (lf 12684894363)) (node (lf 4228341807) (lf 1144013269855240244) (lf 4228341807) (lf 4228341807)) (node (lf 65427989127207) (lf 6051198665889813790732) (lf 65427989127207) (lf 65427989127207)) (node (lf 3457327) (lf 990910678028714046) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597579) (lf 3375473) (lf 1597579) (lf 1597579)) (node (lf 1026919682161262724) (lf 963872585442574394) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6107521035) (lf 138546787287118) (lf 6107521035) (lf 6107521035)) (node (lf 958547) (lf 7969714097152671875092) (lf 958547) (lf 958547))) (node (node (lf 9887797105876965343236) (lf 126450682658821) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3691421747) (lf 1144016568389681196) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 1022405086275698708) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248755897) (lf 7231862355198526914592) (lf 17248755897) (lf 17248755897))) (node (node (lf 7896026205551489900678) (lf 981886982408585274) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802505322647) (lf 981902372551442478) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826911) (lf 17181728944) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 127555966730344) (lf 3260681) (lf 3260681))) (node (node (lf 14832607381) (lf 1035947767908483077) (lf 14832607381) (lf 14832607381)) (node (lf 139650796044446) (lf 100063074959414) (lf 139650796044446) (lf 139650796044446)) (node (lf 13282128667113555558440) (lf 891809492638416908) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473723))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 1035927981061849222) (lf 126454441230414) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306960629957) (lf 139646433361998) (lf 130306960629957) (lf 130306960629957)) (node (lf 2023603) (lf 7969822183543728963604) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 119855827861550) (lf 2214731789) (lf 2214731789)) (node (lf 6863008549520194945170) (lf 981902372551442476) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609976631495) (lf 1022405086678351898) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072701) (lf 972880884343177248) (lf 2072701) (lf 2072701))) (node (node (lf 14563877015) (lf 112159246417996) (lf 14563877015) (lf 14563877015)) (node (lf 12416639157) (lf 9297978767246163886132) (lf 12416639157) (lf 12416639157)) (node (lf 122610177982622) (lf 124809066807384) (lf 122610177982622) (lf 122610177982622)) (node (lf 3227925) (lf 1044943977013116998) (lf 3227925) (lf 3227925))) (node (node (lf 122606352326799) (lf 1135033558256893957) (lf 122606352326799) (lf 122606352326799)) (node (lf 1613893) (lf 918836583800078394) (lf 1613893) (lf 1613893)) (node (lf 811083) (lf 1153002877996924942) (lf 811083) (lf 811083)) (lf 3162439))) (node (node (node (lf 1253511) (lf 9060614149) (lf 1253511) (lf 1253511)) (node (lf 15637815465) (lf 126454441312358) (lf 15637815465) (lf 15637815465)) (node (lf 52232104534031) (lf 1035945569556414550) (lf 52232104534031) (lf 52232104534031)) (node (lf 16980549861) (lf 990882088041611286) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 963869285229969460) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 98961281417262) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973401625) (lf 1022435873407041568) (lf 5973401625) (lf 5973401625)) (node (lf 2089087) (lf 140749300858916) (lf 2089087) (lf 2089087))) (node (node (lf 14698143899) (lf 119852807864325) (lf 14698143899) (lf 14698143899)) (node (lf 103916399648939) (lf 98963563331636) (lf 103916399648939) (lf 103916399648939)) (node (lf 1859747) (lf 1044959921408114758) (lf 1859747) (lf 1859747)) (node (lf 3227941) (lf 999920075904106552) (lf 3227941) (lf 3227941))) (node (node (lf 8191210140627843072142) (lf 10603888684) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 98530627489893313900199942) (lf 963872582355566650) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023323630321834) (lf 882802293517877262) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539285)))) (node (node (node (node (lf 548899) (lf 3457381) (lf 548899) (lf 548899)) (node (lf 29140078338083) (lf 1144013272002838580) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490512069) (lf 8412697194487219961932) (lf 13490512069) (lf 13490512069)) (node (lf 7584210991) (lf 1153043559927758862) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033287691) (lf 8925855788) (lf 5033287691) (lf 5033287691)) (node (lf 34637770711055) (lf 1144013269854748716) (lf 34637770711055) (lf 34637770711055)) (node (lf 46734814781461) (lf 103363489062924) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249001705) (lf 7231844337501482516506) (lf 17249001705) (lf 17249001705))) (node (node (lf 10256777027746147745798) (lf 1035927978779656246) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015777091763) (lf 112157702848558) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245001371) (lf 1022439172344627238) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 891813893100847160) (lf 3195139) (lf 3195139))) (node (node (lf 14832328853) (lf 138547525812308) (lf 14832328853) (lf 14832328853)) (node (lf 8523341871) (lf 8043618185729653817398) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563297027211302) (lf 792716007184711692) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473717) (lf 8191246189211708604484) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724199971) (lf 1135009371282964538) (lf 30239724199971) (lf 30239724199971)) (node (lf 13758980235) (lf 117655261069390) (lf 13758980235) (lf 13758980235)) (node (lf 974899) (lf 846766899831537684) (lf 974899) (lf 974899))) (node (node (lf 918813498284261508) (lf 139646432804869) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959873587) (lf 1035940071326973996) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 1022435872601735188) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153056760913395896) (lf 103365905481760) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 2214797335) (lf 1035930177802911802) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651925142) (lf 1135032458745249838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054863) (lf 124807187726392) (lf 6376054863) (lf 6376054863)) (node (lf 3195149) (lf 972881984928546878) (lf 3195149) (lf 3195149))) (node (node (lf 990895282853200020) (lf 1135026961925505114) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 175926021652512) (lf 100063075008566) (lf 175926021652512) (lf 175926021652512)) (node (lf 128108608659625) (lf 1044931879969292300) (lf 128108608659625) (lf 128108608659625)) (lf 3350935))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 7046766631) (lf 125354929586260) (lf 7046766631) (lf 7046766631)) (node (lf 1062970472097464516) (lf 125351842578516) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1728691) (lf 999902481302142996) (lf 1728691) (lf 1728691))) (node (node (lf 10805715087) (lf 8926396462) (lf 10805715087) (lf 10805715087)) (node (lf 31339638464533) (lf 1144031961552699436) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976533143) (lf 1022435873004388378) (lf 122609976533143) (lf 122609976533143)) (node (lf 208915598884972) (lf 8191210140623480274976) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 14563942553) (lf 1026932874152804428) (lf 14563942553) (lf 14563942553)) (node (lf 12416622745) (lf 837768492375031860) (lf 12416622745) (lf 12416622745)) (node (lf 778329) (lf 127555966140515) (lf 778329) (lf 778329)) (node (lf 3162391) (lf 140751985311832) (lf 3162391) (lf 3162391))) (node (node (lf 122606218076311) (lf 1144040758250029158) (lf 122606218076311) (lf 122606218076311)) (node (lf 97926681079912863791333380) (lf 102260219166778) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958125) (lf 7305586271203111387150) (lf 1958125) (lf 1958125)) (lf 3293511))) (node (node (node (lf 1253509) (lf 10604290094) (lf 1253509) (lf 1253509)) (node (lf 3154485291) (lf 98959536537644) (lf 3154485291) (lf 3154485291)) (node (lf 925775) (lf 1026940569324912730) (lf 925775) (lf 925775)) (node (lf 8523800679) (lf 855780696290476054) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 1026919677798285319) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 98963563118638) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384921) (lf 140752723378208) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544365527102) (lf 140750106165284) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14698111115) (lf 126450682937351) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 98963563380788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280612) (lf 1044959922616074328) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227943) (lf 120959031279678) (lf 3227943) (lf 3227943))) (node (node (lf 270353) (lf 100066161770542) (lf 270353) (lf 270353)) (node (lf 963880284776317062) (lf 9371927876426256826426) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584194637) (lf 1044931880103510030) (lf 7584194637) (lf 7584194637)) (lf 3211609)))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 100066162016310) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638012101) (lf 9371972922318135263308) (lf 15638012101) (lf 15638012101)) (node (lf 8523735119) (lf 7969669061156398088212) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624254603) (lf 102258474057733) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 100063074762796) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12544182333624451366932) (lf 1022439170599796748) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577667257) (lf 855780696558911514) (lf 16577667257) (lf 16577667257))) (node (node (lf 118209782161559) (lf 1135007170581987382) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091735) (lf 119852807864366) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956933029609626) (lf 12617908323) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3416479) (lf 1044936280431722552) (lf 3416479) (lf 3416479))) (node (node (lf 10805747853) (lf 1026938371845161046) (lf 10805747853) (lf 10805747853)) (node (lf 69823216672815) (lf 918834385179476022) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870068535266394310) (lf 6789122472035066576908) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473719) (lf 8191327255104513048646) (lf 3473719) (lf 3473719)))) (node (node (node (lf 303109) (lf 3506547) (lf 303109) (lf 303109)) (node (lf 88859811120682653817520134) (lf 1026932875830526028) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5167996941) (lf 1144034160575987790) (lf 5167996941) (lf 5167996941)) (node (lf 111830139851395718072385586) (lf 103365905383444) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 711647915559436422) (lf 100064484048942) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12550840499) (lf 117653516173356) (lf 12550840499) (lf 12550840499)) (node (lf 122610110882003) (lf 140752723279892) (lf 122610110882003) (lf 122610110882003)) (node (lf 1024123) (lf 972874287273410592) (lf 1024123) (lf 1024123))) (node (node (lf 3825410069) (lf 1144016568860000314) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 139646433361966) (lf 1515577) (lf 1515577)) (node (lf 69825364451415) (lf 140752723574840) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 140750240481342) (lf 3162383) (lf 3162383))) (node (node (lf 88521357615255) (lf 125353386180708) (lf 88521357615255) (lf 88521357615255)) (node (lf 4765294659) (lf 1026920778115612726) (lf 4765294659) (lf 4765294659)) (node (lf 1049465172316979368) (lf 882808890453426188) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3522881))) (node (node (node (lf 204805) (lf 3441023) (lf 204805) (lf 204805)) (node (lf 11342766245) (lf 1035945572643422294) (lf 11342766245) (lf 11342766245)) (node (lf 8707854107422429315212) (lf 138546787516500) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566549) (lf 1153040261795479572) (lf 8389566549) (lf 8389566549))) (node (node (lf 11879587985) (lf 819754091852234757) (lf 11879587985) (lf 11879587985)) (node (lf 11363716796102272647188) (lf 125351842578476) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8191327264458147414166) (lf 1022408385615937568) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224653501) (lf 999920074293493792) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 50031738707979) (lf 112159246647372) (lf 50031738707979) (lf 50031738707979)) (node (lf 32439015923739) (lf 9371783757939645825076) (lf 32439015923739) (lf 32439015923739)) (node (lf 193520355442720) (lf 1022435875420307518) (lf 193520355442720) (lf 193520355442720)) (node (lf 3326231) (lf 1044957171152650334) (lf 3326231) (lf 3326231))) (node (node (lf 105014031999119) (lf 139647037456496) (lf 105014031999119) (lf 105014031999119)) (node (lf 918844288368394372) (lf 102262098214970) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941675) (lf 846764700405596174) (lf 1941675) (lf 1941675)) (lf 3440973))) (node (node (node (lf 1384593) (lf 10603839493) (lf 1384593) (lf 1384593)) (node (lf 3959808043) (lf 5637521452) (lf 3959808043) (lf 3959808043)) (node (lf 925713) (lf 1135026961187209306) (lf 925713) (lf 925713)) (node (lf 7986798647) (lf 140749300744214) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 98964972896308) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 918834384642424878) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696389844703002698) (lf 1022418281489170468) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141304358887647) (lf 828759099599945766) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 102815008776331) (lf 138547391594574) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227823600260169882) (lf 981883682330198068) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108474179749) (lf 17181925596) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391789) (lf 972886383780364358) (lf 3391789) (lf 3391789))) (node (node (lf 2617548835) (lf 10603888686) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575395639430) (lf 1135009369001164858) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693613) (lf 972880883135217678) (lf 7315693613) (lf 7315693613)) (lf 3440987)))) (node (node (node (node (lf 1335431) (lf 3359083) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 1144014371514466358) (lf 125906229436579) (lf 125906229436579)) (node (lf 5302231115) (lf 1144026463994773580) (lf 5302231115) (lf 5302231115)) (node (lf 7584211049) (lf 1153006176934510612) (lf 7584211049) (lf 7584211049))) (node (node (lf 13624369291) (lf 5637505029) (lf 13624369291) (lf 13624369291)) (node (lf 1450128) (lf 102260219002924) (lf 1450128) (lf 1450128)) (node (lf 1761367) (lf 124807187382286) (lf 1761367) (lf 1761367)) (node (lf 16443580633) (lf 140749300776986) (lf 16443580633) (lf 16443580633))) (node (node (lf 118209782210711) (lf 1144014369970962486) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841255) (lf 138546787237934) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853197) (lf 124807724531780) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 108864269058118) (lf 3383707) (lf 3383707))) (node (node (lf 14832377997) (lf 117656804786262) (lf 14832377997) (lf 14832377997)) (node (lf 140200551866527) (lf 9371864823832450269238) (lf 140200551866527) (lf 140200551866527)) (node (lf 1908841) (lf 828759097855115276) (lf 1908841) (lf 1908841)) (node (lf 3326265) (lf 140752254074968) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 819747502366670982) (lf 10603888718) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12249124496039062568972) (lf 126451354222670) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007251) (lf 120958091427860) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 9060335662) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 138546787237932) (lf 12282388643) (lf 12282388643)) (node (lf 135804653084887) (lf 1022425977131155478) (lf 135804653084887) (lf 135804653084887)) (node (lf 2072827) (lf 140749300826144) (lf 2072827) (lf 2072827))) (node (node (lf 5973155865) (lf 112159246368844) (lf 5973155865) (lf 5973155865)) (node (lf 3825639465) (lf 819754093462863924) (lf 3825639465) (lf 3825639465)) (node (lf 122610245099679) (lf 124807724630084) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293455) (lf 1044942877501489220) (lf 3293455) (lf 3293455))) (node (node (lf 88521357582479) (lf 126451354222597) (lf 88521357582479) (lf 88521357582479)) (node (lf 13624729795) (lf 9371981917422762115126) (lf 13624729795) (lf 13624729795)) (node (lf 892971) (lf 140752253452300) (lf 892971) (lf 892971)) (lf 3227973))) (node (node (node (lf 335897) (lf 8925855751) (lf 335897) (lf 335897)) (node (lf 11879653541) (lf 1144034162723766362) (lf 11879653541) (lf 11879653541)) (node (lf 6375989319) (lf 9298140915524447191126) (lf 6375989319) (lf 6375989319)) (node (lf 7852433461) (lf 6789122477532624715798) (lf 7852433461) (lf 7852433461))) (node (node (lf 1812111379) (lf 98964972617780) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995749) (lf 139646433361964) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798001593970114710) (lf 124807187529760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345131228) (lf 855780697230000164) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1270064576834265098) (lf 5637783557) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 11585104749883086422042) (lf 918833287546896436) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 811043) (lf 140752723673156) (lf 811043) (lf 811043)) (node (lf 3277083) (lf 999902483718062136) (lf 3277083) (lf 3277083))) (node (node (lf 7010483411371519295630) (lf 98966650126380) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1026932878649892996) (lf 102262098264122) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859787) (lf 8191102044336818536462) (lf 1859787) (lf 1859787)) (lf 3375445))) (node (node (node (lf 1646761) (lf 117658348478550) (lf 1646761) (lf 1646761)) (node (lf 102266058326154) (lf 819754091852234796) (lf 102266058326154) (lf 102266058326154)) (node (lf 6107603027) (lf 1144039658134306916) (lf 6107603027) (lf 6107603027)) (node (lf 2023639) (lf 999902481436360726) (lf 2023639) (lf 2023639))) (node (node (lf 10182981044251920580612) (lf 1144013270325116980) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638441930803) (lf 1144014369366392878) (lf 34638441930803) (lf 34638441930803)) (node (lf 104576584825607806998102042) (lf 1044959919126413348) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140203773386943) (lf 120958091575334) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120409073868939) (lf 139647037456462) (lf 120409073868939) (lf 120409073868939)) (node (lf 16980091061) (lf 9371972909123995729972) (lf 16980091061) (lf 16980091061)) (node (lf 8707908163813707907236) (lf 5903597691702104670220) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522861) (lf 122060556173406) (lf 3522861) (lf 3522861))) (node (node (lf 11208532131) (lf 126454441230382) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 981896874993238092) (lf 5973286983) (lf 5973286983)) (node (lf 16980484325) (lf 8191237152325639897102) (lf 16980484325) (lf 16980484325)) (lf 3318163))))) (node (node (node (node (node (lf 155659) (lf 3375461) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 963869286907691060) (lf 12013887651) (lf 12013887651)) (node (lf 729161) (lf 1026932871938080844) (lf 729161) (lf 729161)) (node (lf 7584211047) (lf 1153040261392826382) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885787659) (lf 10604290160) (lf 2885787659) (lf 2885787659)) (node (lf 1351139264859291660) (lf 963869282075574316) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 14698569923) (lf 16845865059) (lf 14698569923) (lf 14698569923)) (node (lf 16577781975) (lf 1044956069896192022) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 981884783385329718) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 112155421147182) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733439131) (lf 124807187578918) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249067261) (lf 103366442483768) (lf 17249067261) (lf 17249067261))) (node (node (lf 14832378011) (lf 126450682986501) (lf 14832378011) (lf 14832378011)) (node (lf 8523341883) (lf 9372080995515052818484) (lf 8523341883) (lf 8523341883)) (node (lf 57731273252903) (lf 792714907673067532) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375413) (lf 8191327250706466537534) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (node (lf 1026919682362613892) (lf 981886983952089146) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 99739700883462732043010058) (lf 139646433132622) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958515) (lf 8191075026037589147668) (lf 958515) (lf 958515))) (node (node (lf 9887797121270329483268) (lf 8926396460) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3959857203) (lf 112155421147180) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 124806382125076) (lf 48934106488855) (lf 48934106488855)) (node (lf 15638143161) (lf 8560027928508030550048) (lf 15638143161) (lf 15638143161))) (node (node (lf 7896026205551422750854) (lf 1026922976333217797) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968320663) (lf 1035945568885194798) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376087639) (lf 17181311099) (lf 6376087639) (lf 6376087639)) (node (lf 3293449) (lf 17181409456) (lf 3293449) (lf 3293449))) (node (node (lf 14832607373) (lf 1035947770123173978) (lf 14832607373) (lf 14832607373)) (node (lf 139650796011678) (lf 1135007169977630774) (lf 139650796011678) (lf 139650796011678)) (node (lf 13282160193960348811304) (lf 972874285931233292) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3506491))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 10604118094) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 1144052852273938510) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056419) (lf 1153022669609173012) (lf 2056419) (lf 2056419))) (node (node (lf 139277) (lf 125353251864622) (lf 139277) (lf 139277)) (node (lf 1482805) (lf 1035945568885194796) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 828747000475746330) (lf 122609976631447) (lf 122609976631447)) (node (lf 1711436586065756268) (lf 120958896832544) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12416393365) (lf 963882479369502796) (lf 12416393365) (lf 12416393365)) (node (lf 12416639145) (lf 9371765743541136310324) (lf 12416639145) (lf 12416639145)) (node (lf 1144036915530088606) (lf 14765490275) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3277077) (lf 140750777352262) (lf 3277077) (lf 3277077))) (node (node (lf 122608365609119) (lf 1135033558861054054) (lf 122608365609119) (lf 122608365609119)) (node (lf 55531042021443) (lf 8412634134196832010298) (lf 55531042021443) (lf 55531042021443)) (node (lf 811051) (lf 5903633721598635327502) (lf 811051) (lf 811051)) (lf 3211591))) (node (node (node (lf 1384583) (lf 10603560965) (lf 1384583) (lf 1384583)) (node (lf 15637881001) (lf 1135033560538775654) (lf 15637881001) (lf 15637881001)) (node (lf 52232104501263) (lf 9298194958719975735382) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980549813) (lf 7305658333195195957270) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161191059) (lf 963869285364187188) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 963869282075574318) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385289) (lf 124809335013408) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544902529118) (lf 855787294299766820) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12550627475) (lf 119852807864327) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648923) (lf 1135006070466002996) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876069) (lf 120960775381080) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 140752253812792) (lf 3309861) (lf 3309861))) (node (node (lf 8191210140077751713934) (lf 119857371365420) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217785703672605851654) (lf 8412697184591615311930) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 891809492772634638) (lf 1941613) (lf 1941613)) (lf 3408215)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357404707) (lf 837769596852715574) (lf 55528357404707) (lf 55528357404707)) (node (lf 14564270279) (lf 981896876469731404) (lf 14564270279) (lf 14564270279)) (node (lf 8523735143) (lf 1153049057485979662) (lf 8523735143) (lf 8523735143))) (node (node (lf 9597722763) (lf 98959536521221) (lf 9597722763) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 837769590141796396) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933972254741) (lf 124807187365900) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249001689) (lf 7969714100451206758426) (lf 17249001689) (lf 17249001689))) (node (node (lf 84023517546404981246148614) (lf 1035927978913873974) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 1144026463994478638) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 1044959919260631078) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 972878686393663544) (lf 3227907) (lf 3227907))) (node (node (lf 12684845197) (lf 139647037456468) (lf 12684845197) (lf 12684845197)) (node (lf 34638576148527) (lf 837769593765707830) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108608413863) (lf 792718206208000012) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506485) (lf 8560181070686570725444) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3359091) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 1144016570537721914) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504387) (lf 1144031961552699470) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 792724803814735892) (lf 811091) (lf 811091))) (node (node (lf 1171471) (lf 139646903238700) (lf 1171471) (lf 1171471)) (node (lf 3959840803) (lf 112157702848556) (lf 3959840803) (lf 3959840803)) (node (lf 103367511405016791359471638) (lf 124809334915092) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1108019664322756792) (lf 855780696961564704) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 3825410071) (lf 102263507779642) (lf 3825410071) (lf 3825410071)) (node (lf 9076626847213796245654) (lf 1144039658134208558) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523604055) (lf 1022421581366280248) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 120959031181374) (lf 3244301) (lf 3244301))) (node (node (lf 990895282853200012) (lf 1144034161180262490) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 21475344416) (lf 963870383332311094) (lf 21475344416) (lf 21475344416)) (node (lf 15638257833) (lf 140749300662284) (lf 15638257833) (lf 15638257833)) (lf 3375425))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 3825541157) (lf 126454441230420) (lf 3825541157) (lf 3825541157)) (node (lf 990904631520952460) (lf 1144039658134208596) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9224480056518695862450) (lf 990896381558767636) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456911) (lf 138547391594542) (lf 11879456911) (lf 11879456911)) (node (lf 11363446580124630417428) (lf 119854284357676) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 135804653068439) (lf 140747823931418) (lf 135804653068439) (lf 135804653068439)) (node (lf 1711436586065756268) (lf 8560172043696106668064) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14564139161) (lf 1026932871938015239) (lf 14564139161) (lf 14564139161)) (node (lf 833265998702641304) (lf 8043618184630142189620) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6376071201) (lf 127558584074344) (lf 6376071201) (lf 6376071201)) (node (lf 3211543) (lf 122060556075102) (lf 3211543) (lf 3211543))) (node (node (lf 105014032031887) (lf 138547391594608) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681115941660810297348) (lf 963872580610670650) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941731) (lf 1153003977508569102) (lf 1941731) (lf 1941731)) (lf 3342663))) (node (node (node (lf 1384581) (lf 98966650789940) (lf 1384581) (lf 1384581)) (node (lf 3020251171) (lf 100059182383148) (lf 3020251171) (lf 3020251171)) (node (lf 647185) (lf 9298185953719744233562) (lf 647185) (lf 647185)) (node (lf 8523800663) (lf 882802294054748182) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 1035926877187244037) (lf 12013756563) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 1135006070465789998) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311374549144) (lf 140754333990944) (lf 119311374549144) (lf 119311374549144)) (node (lf 115457101795695841518534718) (lf 990896382632509476) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14698373275) (lf 126452897726542) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 1144013269855010868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076771388835266596) (lf 140752723837016) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309863) (lf 999903583498125374) (lf 3309863) (lf 3309863))) (node (node (lf 10805829785) (lf 102265185058862) (lf 10805829785) (lf 10805829785)) (node (lf 1035937878814244998) (lf 1026922977138868282) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584194605) (lf 140749300678670) (lf 7584194605) (lf 7584194605)) (lf 3277145)))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 981884784928833590) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638143177) (lf 1035940071998275660) (lf 15638143177) (lf 15638143177)) (node (lf 8523735087) (lf 1153003977911222292) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403045515) (lf 102263507337260) (lf 10403045515) (lf 10403045515)) (node (lf 11879645328) (lf 1144014369366392876) (lf 11879645328) (lf 11879645328)) (node (lf 12544308436063486623764) (lf 140752723214348) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17248985321) (lf 882802294323183642) (lf 17248985321) (lf 17248985321))) (node (node (lf 100615985488019) (lf 1135007170716205110) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505339063) (lf 125351037091886) (lf 135802505339063) (lf 135802505339063)) (node (lf 9224362949183415074970) (lf 15235252400) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3482023) (lf 140749837828152) (lf 3482023) (lf 3482023))) (node (node (lf 12684894357) (lf 1035945568885194757) (lf 12684894357) (lf 12684894357)) (node (lf 11732696719070832541742) (lf 8412634131997808754742) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 9076870068535266394278) (lf 846764700271378444) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211577) (lf 999920076843630662) (lf 3211577) (lf 3211577)))) (node (node (node (lf 565253) (lf 3539315) (lf 565253) (lf 565253)) (node (lf 88859811120685952419553286) (lf 1035940075085283404) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 125351842578510) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 855780696156258324) (lf 2023669) (lf 2023669))) (node (node (lf 79174434898054) (lf 102263507337262) (lf 79174434898054) (lf 79174434898054)) (node (lf 12148170915) (lf 119852807864364) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 1022405086409916438) (lf 119311441748167) (lf 119311441748167)) (node (lf 1040507) (lf 120958091526176) (lf 1040507) (lf 1040507))) (node (node (lf 5972893717) (lf 112155421147141) (lf 5972893717) (lf 5972893717)) (node (lf 3825655861) (lf 1144052852273938478) (lf 3825655861) (lf 3825655861)) (node (lf 69825364451407) (lf 104466221916222) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 891820490170613828) (lf 3211535) (lf 3211535))) (node (node (lf 88521357615247) (lf 1135032459349426276) (lf 88521357615247) (lf 88521357615247)) (node (lf 13356277955) (lf 9298185933928534933558) (lf 13356277955) (lf 13356277955)) (node (lf 909421) (lf 972880883000999948) (lf 909421) (lf 909421)) (lf 3547567))) (node (node (node (lf 204817) (lf 3473791) (lf 204817) (lf 204817)) (node (lf 11879653543) (lf 117658348290134) (lf 11879653543) (lf 11879653543)) (node (lf 1062970472097415308) (lf 139646433362004) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8389566517) (lf 140752253517844) (lf 8389566517) (lf 8389566517))) (node (node (lf 792721505079378060) (lf 837768495663366196) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 103916265447603) (lf 1144039658134208556) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798002144061571222) (lf 124806382223392) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224522429) (lf 140752253616160) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1270046982567772170) (lf 1135019264605519877) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 11585104751532957909034) (lf 918833285265195060) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 827491) (lf 1022439173955239998) (lf 827491) (lf 827491)) (node (lf 3162395) (lf 140752387965022) (lf 3162395) (lf 3162395))) (node (node (lf 122606218043535) (lf 1144052852743716988) (lf 122606218043535) (lf 122606218043535)) (node (lf 8412634141899923931268) (lf 1135009369000886330) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958115) (lf 7010483402019495477262) (lf 1958115) (lf 1958115)) (lf 3457357))) (node (node (node (lf 1646737) (lf 10603839495) (lf 1646737) (lf 1646737)) (node (lf 3959775267) (lf 117653515911212) (lf 3959775267) (lf 3959775267)) (node (lf 12396716463577138528272) (lf 1144034160576168026) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 7986667575) (lf 891816090379272214) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801122323) (lf 98963563118599) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857884217955877012) (lf 100060793061422) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765696389844703002650) (lf 103365099675684) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304358887615) (lf 103365905530918) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 120407194820747) (lf 138547525812302) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685107381) (lf 9371927873127721943092) (lf 12685107381) (lf 12685107381)) (node (lf 130307497435301) (lf 1044959923018727518) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440941) (lf 999907981544636486) (lf 3440941) (lf 3440941))) (node (node (lf 2886000675) (lf 117658348077102) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 1144016568390123578) (lf 1646665) (lf 1646665)) (node (lf 8389501005) (lf 120958896685070) (lf 8389501005) (lf 8389501005)) (lf 3473755)))) (node (node (node (node (lf 1597575) (lf 3391851) (lf 1597575) (lf 1597575)) (node (lf 810740302977712260) (lf 918836589168787514) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6107537483) (lf 117653516222542) (lf 6107537483) (lf 6107537483)) (node (lf 1657386792662171752) (lf 792721505279803412) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7453250302387237781643) (lf 117656670355500) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879645328) (lf 963872580610506796) (lf 11879645328) (lf 11879645328)) (node (lf 52232775721043) (lf 124809334865934) (lf 52232775721043) (lf 52232775721043)) (node (lf 16443449529) (lf 972880883940524058) (lf 16443449529) (lf 16443449529))) (node (node (lf 6715326495144419672198) (lf 918836587491065914) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841239) (lf 139646433083438) (lf 105015642841239) (lf 105015642841239)) (node (lf 16980353243) (lf 124809066709080) (lf 16980353243) (lf 16980353243)) (node (lf 3178761) (lf 118759873708120) (lf 3178761) (lf 3178761))) (node (node (lf 14832607393) (lf 1135024762902249558) (lf 14832607393) (lf 14832607393)) (node (lf 140200551833759) (lf 963870381587415094) (lf 140200551833759) (lf 140200551833759)) (node (lf 62129454243941) (lf 103365905317900) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359035) (lf 1044957174105440350) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 1035920284480454790) (lf 117658348077134) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793849541) (lf 1135033558256894030) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007219) (lf 999895884232376340) (lf 2007219) (lf 2007219))) (node (node (lf 1140973581) (lf 8926167086) (lf 1140973581) (lf 1140973581)) (node (lf 12282388627) (lf 139646433083436) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 1022435872735952918) (lf 122610110881943) (lf 122610110881943)) (node (lf 2089211) (lf 846777895753285664) (lf 2089211) (lf 2089211))) (node (node (lf 10268893333) (lf 112155823800325) (lf 10268893333) (lf 10268893333)) (node (lf 3825639449) (lf 8412535051706494795828) (lf 3825639449) (lf 3825639449)) (node (lf 140202699612319) (lf 108864268427334) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326223) (lf 140750643134532) (lf 3326223) (lf 3326223))) (node (node (lf 105014166282391) (lf 126452763590758) (lf 105014166282391) (lf 105014166282391)) (node (lf 14161600707) (lf 1135007169977909302) (lf 14161600707) (lf 14161600707)) (node (lf 909411) (lf 5903624714399380570126) (lf 909411) (lf 909411)) (lf 3260741))) (node (node (node (lf 598041) (lf 9060335621) (lf 598041) (lf 598041)) (node (lf 12416524453) (lf 125354929684580) (lf 12416524453) (lf 12416524453)) (node (lf 5302181903) (lf 9371927891819419615318) (lf 5302181903) (lf 5302181903)) (node (lf 2072821) (lf 846764700942467094) (lf 2072821) (lf 2072821))) (node (node (lf 1812127763) (lf 98965106835508) (lf 1812127763) (lf 1812127763)) (node (lf 103915996995733) (lf 1144052852273938476) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777753) (lf 1022421579755667488) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131196) (lf 882802294994272292) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10671579283) (lf 5637783559) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559987) (lf 9371864822732938641460) (lf 105016045559987) (lf 105016045559987)) (node (lf 1876195) (lf 1022435875957178438) (lf 1876195) (lf 1876195)) (node (lf 3424547) (lf 990896383974686776) (lf 3424547) (lf 3424547))) (node (node (lf 8191075032088930599054) (lf 102265185058860) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630279) (lf 1144016568389894202) (lf 1630279) (lf 1630279)) (node (lf 1859755) (lf 1153012773601722382) (lf 1859755) (lf 1859755)) (lf 3424597))) (node (node (node (lf 7379454317793767374980) (lf 119857371734106) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 24741897609229) (lf 837768490630152236) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 1135033558256975974) (lf 6107619411) (lf 6107619411)) (node (lf 2023607) (lf 990896381692985366) (lf 2023607) (lf 2023607))) (node (node (lf 10182981059645284720644) (lf 837769595174993974) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339772796967) (lf 918836583665713198) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610379350227) (lf 140752723410980) (lf 122610379350227) (lf 122610379350227)) (node (lf 9445881521099734106334) (lf 1044931881714122790) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8043618172539877081226) (lf 117656804573268) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 138551150198964) (lf 1035926877858742324) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003056068993060733092) (lf 792711609138135052) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359023) (lf 140753059151976) (lf 3359023) (lf 3359023))) (node (node (lf 11476967587) (lf 10604118062) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 1026932871938031692) (lf 7047028807) (lf 7047028807)) (node (lf 15906676941) (lf 1153029266276384782) (lf 15906676941) (lf 15906676941)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p28330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11fc29384f4a11b2114400458d8ab21632845c66d0c1e1b9a844c5dd0c92145a2c4c3e30b11421e2cf861ea10b105403f50838d863ea41b98fab05820b0c8254757907a1d5a807d00f00c13ea636185e304f209ec7d4479b8ffa1e6a840c47f09591c7638e87729043182437345cb9042172a83fc6830dfd4126361864d05820b0c8248518a0fb1b0c289864d06e91c5638a8842a0f70aec814507982c6418a83bc8510fe13196361817d0862319483950758d6e1bb2839c6c304f605f41b950718c2a1bb26fbc6c31bed41be35a85f90d9a41b61d7906b908621143d848038ce21baa38cc719100541a60748126a0cf182433886e6a0431b0c15d9020a0cb138425650638d860aec1cc836e853b1b0c1ce870485330a7403a8298a0c31b0c0bc903ea0bf1a2c08e833289b71dcc14344d589b6190c26a505d8c2e1adc33883950dd1416e35b86c7204e416635b866d0c1e1ba282bc5f70da31954368505584b609542bd4fbf9f7e1b9a40ec71d103a172a40fc5cb0522207c4228780a0a7172c4208851103941462b08565047d1fe638c87f8a0631b0c818504f8a6e1adc82686c710821c743f8884f1fc5413629b84210c2a1adc31086250dce39ec27a47f3908a1fca825c431209310bc0165047885a10a401650458dce39ee73d87f2878302741e080f10059410e2f7884f0e3a209430f50418ac61594016503f890214f428c503d8cde14e437347d7905a1f5a81dc17102ea00b281cc61f206f210c4228826a06b3ec441250338bde409430f877f10a22092818c37b0dc540be304902d8d6e1ba2815c55f0cca17f42bd50298d1604741965027a02e213a3c1c783102320ec408502584da0a427decfbd0b9516361f1858ca047034c14f47858b961fdc41688208e2f1bbc42b87170f0a0a42810c39906d9407e1568356a03b11ec25546e78d6e1b9a80dc275052140663f8901790a2210280ac82d0f09404e3c2882d10ad40460708104847b013c11e500f90461c92806c3b707dd402e01e825503fa088a17cc315069d0bbe177863f05f14026027825704790576240851282b70574003815a81cf039c072864ea00f0ad41b65005823e1a2c090500385660cb2800c6450c9a134a25ec4b5097a193a7ffceab04a63aea7fec0f10a16122a265c58f0822132a7fdc1fd0442087c33482f29ff307f41104ff78cc60bca767c40908023b3a7fac5ff0b693fce0a784171fe1132e02784ca9fe3013c12c807e8997090401583f0898b132c262864e9c530144208807e9c4f38a437c8e269fdf158435f86810c9d3fb61a78fe98cc60bda7f2c2e3069d1d8e41f87629fbf09547ef4fe1829607ca7efc04f03fa09023e2c83d0f893f5e38e86cf90821b3a7e4c6bd0bfa199436f45b98b721b3c420871d0f3e20bc1ab85c70c6916e62dc85bd0c6a0d5c7e1c83310761e8a7d6c07309dd05de23d84e1095505ce0b9817700593e9e428879e9edb21443ff4e7b8e2a214a632c64d0a312eee7d3851896ff1adc1c9861704ea1bb47e8835a95b3155c32d85f51f91299615a82f68f6b1fc423e83c90e3a1f7424947a195b23f5c63f8fdf0e3a1f7453287a118e6147c0b286bd0f6a14f46328c3d16fe145c2158469182d2dfe35e851f0f6a11e42848c5109c211a460b86011fb211341be83c516fe197424947b58a2a10ac60b846918791e8656c8fd718fe299464086b70a563eb43d087b50fe61c544298bbb07023f0c3764bbb8f6a1fcc38a88530d7a2eec5f982710ff21c643d387f30e2a214c7f049c18abe15e23d0cc8115b23f5c63f852b1f5a1af453287a117e6058c4e083811bef0dbc1b8863f0baa1b8a4e0ca6502c632047eb8c7f0a563eb435e8fdf0e3a1dcc7be8f6d038e06bc59880a10cbe09b437185e7050d1e866408a6515b23f5c63f8fe510a61c543f987a10a563eb435b89c104e23fa41c08f7d06ae0d6c0e381db03b218cc15682b102aa3b1c6fb8e7b09ea0304096810b084202cc7f5c75110721ce27f4cc8115b20e1c6408fd718fe14ac7d68f6c9fcf1a2c3274bbb8d6e2eec7f44fe58a563f927f0c3871fc13eb635b837b06fa2fcc5bf8271070e0a9c1ab87a10f4e1c5438c88530ff21bac376862b1f593f5e2fc8c811fbe1c7442086b71fae1b227efcc81109e3f7c7f34fe982c60dba7f3cc811fcb1adc7e186ed071a2cc27f1c6b70c2a1084373862b09e93f8635b83570c5a1bac7efc53118793f6635e860108561b8c31e85169f5b170427a47b58d6e147c639852b1f5a3f6238dc71b0f693f7620986a89fb73ec43ff4fd98a3e14846398c17083e13d27ebc65518a13f5636685bd06ad3f4e1e8802c9f9b195c2fc86c89f8f1adc7e6871d10823f1c3d0871510a61bac37686210b6e1b227e3c3590c4e3f1a7e8c8531f9f21143d04fcd8d6e1e7c42783590c5a1baa7e5c2a706ad3f2610b856e9f8f0d6c2de86c89f8b1adc3f887f30e3a1c5442088530d8e16dc3734fc38c2e2cc27e0c6b70dd6214c38a87f3083e17ec7e0862f09e93f0635b861704da1ba47dfc5cb10a63ef6422881e9f770aec16082409f731ae423e84f49f6f0edc206866107b13ed630b838d07561ba47d9c7af1f6321444274faf8bf21b327d6c47d18a12eee15d8bbb0ce21bac1ca8b309f57145c32683729f53145c7d3c487091200b27d2c6850e093e8e03980790541) (ReplayFast.packedGroup 6 0x3f921adc6bb06b515ae2ab856a81f700cc07d421b806a086a10cc03504310f3601b83cc879700dc1e543cf806e0f3a051c0310145029601880a4821f0114087410d808a0432088c0450221042e022810a8163010c05840b3808602ca119c047046508d602382348463011c1184239808e08e207fc03301fd08de023823681fb00cc07e43e780920f9a1f4c04907d10f9602483e48dd71adc375458b8ab2162a3bac8450ee91f6e42288088e4f2144393471190461c423dfc8230f7d1cc641187308e77208c39d47cb90461f6a3e4c8230f951c3e41c870e8f7b20e43de476d90721db23a8c8390ea11d1641c87448f6f20e43e447918f6e1e423bec7b70ef91f8e40287e28fb320143ec45cb905a172a3fec82d105507ee41d81fa8f1720ec3c547df90761f7a3e1c83b10151eb63d687c28fa31eb440d47cf8f5a1f3a3ddc7fd10311dbe3fe876e8ecf1ff43b34427907e109a386c83f0e191da641f87ba8eb320fc3ac470b907a1c2a3afc83d0ed118d641b86348e5320d431a4727905e18d2213c7d1084d07ee3af81fa80c31ca403047218e4e018238fc72100c11c4e38f8060801f1c4c00747118e22003a387c70f001d1c36386800ea237216c37750718d6e41c21abc6bb06ad0d6635d835886bb1aec1ae46cd8d6a1b32377c6b70ddd13e635c84f889fb1ae427e44f58d7213d227bc6b909ed13ee35c84fa8adb155c2b6456f8aae15ba1dec051077942f602690bca14f0144853507f8d7e41fa802c04d2009446612a823ca0ab157c82a501180764042806c051201941a60269068a07b185481e503f8d8240fa0aec6c102b9401e36190069ff309547fc44cb84b6132a11fc04f047d09060278240848b013c12243f180a20fc21fac05107e90fbe02883ee87db01441f643f380a20fca381c6bf0e051c0635f87008dff1afc37f47058d7e1c127d2c6bf1f49090e0278242844300f41104fbb809e3eea28ac6c10a29144e360851286eb1b0c1ba45198d821462288c6c10a21145e36085169fb3146c7ec46e18d7a1b82104c56504110f0e2b183c2816f012c05b40bb809602ea2cdc5610b3504860268120824701340914127809a049a092c04d024902e602580b8816b012c05a40ad807202b2082c03b0209047e026811e8af7157c2bd457f8abe15fa2ccc5610b31165e2b085968b2b15842ca421f807a087a113c03d044d088e01e8222844b00f411243d7807e0f5a1eac03f07a90f6e01f83da87b300fc1ec43dd807e0f721b6c6c306d90dbe361836e86e31b0c1b843738d860dca7e6c6b51f9915f62af857c8b03157c2c046e38d7a1b8a36fc6bd0dbd1b7635e86dca20b1ad488250898d824222828c04f20a13ede01f8fb68e171c2c007511780c203ec3a18720a22b0fc42b183bf0c9d444e32780f3221944462ef827b04f2193c887c483090a00b2886c5df0bba027c820510b8656076419751099dee3c1c1838e6a877b0ef41f751078c76190435451058d721aec5f5505f8cc2157c2bd86ab04be43fa7cfc5f5042e0a0a7c8c2bb0732417a779c05109a939461a48e508d673e7c77985691f2115e63308fdd0af11ac635886370d65440e0a281430d594406322863f21ff1aa4355814f069d39461a3807e9b87370c22f8e50a1bf01340278332822719fc1a4811306591ea63d487b721bd3f5e35a8fd6a1fb1564309867521f9423613a90178726405a421d08d108543f6117858aa02f185c3cfc6b5202d1c7638e879ea1f7155c40387870ada0b442ce83350d551b3e35a86cea1f3194c2f886c98d6a1b2287bc78d0ef320b43bc50f588423ee2879ccab19f20b3469650f186ee43be01d803d0cc62992876c6770b7143ae13a90908d971ad43654fcb84ea3f2a874c47f0a6a13da80bc6c9109f405c42750e7871a0e1c45b50e58a6a1b9a7ebcfd70f3d438e426871b0755436e10b90daa1c30b1432750d38cc6434a86fc85b20b1435e84c90d6901b2034416878ca1bb09c484850db8cb6155c2fa826d0ada0a0c86cc80b10761dda86bc2a5066e0c2a86ad0150f493f0e7e18634a1a700ec01e82b321a51dfe428877ea1a70d1417a4d0f8492343a860d0c100c1029e03090c1014d43467d387aea19f0aec19550cd80d601bc14b50cb905a2032391c8390e460182864c6530be2155c17a820b0ada1b24405883b108d431e0a1807e8e9b20f43a650c590261fda418c845106218d2392c72500c11d0e41f8742a187018405190c18e5a1c8285fc0db0219317e29385290a5630ba61acc5f0a5a30d2614c52f0a6230a285ec145023d42ee32d8833907620cc31a4789908a1e2239ac83d0e6942e6138901e8e5b20fc39650b7829a035403f50b58e5a20fc3a747258e4a03f44118746a167098c14b50b18e721d9641c8764a15f3ecc1d550ad829e01fa855c27106b542a6097813d09591b1e7dc86550b761b1a853c481077e0fb284ac6c10a2a144c2ec9094a14b0b0c1609046a1471ea43db87faa1431afc340861b0e013db635d839110051fc67b687f084ef09c413b82188ddb1ae429586eca13f03540f947e990761fa284ec6090a6a19bc7df509b8f6e1ea284cc795102720b4409501f8d760e4480f46ed870e1bb2427c84f0f3e1ba635b86e90c5a0d5a400c8010aa9425e7d38840a12b190c38250938ba217341cf8fa4a1231aec1c1901ea11f)) (q (ReplayFast.packedGroup 6 0x4ab61c38271244d4aae2d586aea5533f8c3fc884b0d994a9e86883aaa54b1afc34292a38566193a950c27106ad1f6e3ed882682030ae408082f2a53f17fc226456b8b3e15aa801c67f068a400a94ec16f236f12048bc51518d8646da2d7c5af22a2166a94dd297028a048485e84b9063e1a4a94cc121073e048a94bc0eb01da1a4e34e86930c9d4a56146823084330b3410c529382464a4607680eb0c9d4a3e1f2873f8f9e1cfa946c02325170334944c1bd01694a069408712a50f05142608120a34f17342ec845088af469c2da444b88ae174c22744438896110c2f25285856e0af41a75283858209e41b952818e9a042a93fc031018e1c4a93ec2e702091d563e78754a4f7186c3824b91871a0e141c48b90a4f301f49015253a4a61d8293bcfa309dd49d614f927380fa01e427752718aa23af2937d26901f949b614c8f52a4d717342ec8452a4d31eb43a54b25964a149c2968b14964b2c942948b12a4c30a6493092679d7a49967a99263833e3c9a911c5eb2445498614c925f8aa23d5a92ec3ff0e45496e2f592598cae1b2290ec2b32439495e33386e28663093c01a8045025e403a194c3310c8a0ca292ac2650535494e3af8232a437032c90d40ef81de193a928c0db01f9493e1008222a49b03ec00380a2a49717fc924c6610af5491e18d83110c9d4916190864ea48715d41ec524181ba03f291fc74f247b1d0c07e523b81b603f43a0874d105948e610d8767846a1d7c3b047498ece1d22919c083246548de3968736a3ef03ec8fb810ca46702cc9198736a46b037c0ac810d0ea21d6a919c72d014948c604280a302b248be3ab872aa45b023c06580b48dd33ec47d386e88f5f1ec43d78fcf1f621ba2915c6bb2452172c3d288570dd148a63148631244f40b4912cfd106ad488e81c86c8a443097c110521f854a0cdc168521d8cfe0caa842c03f2109486e04780ac89af120426b52198916193a625c47f08f6312a90bcf7b0aa23b1290ac62d06ad484e06f810aa423022c059520f8192030c6e8520d81a642ca2d4c7210f7616a2905ceb70aa63d22904c64d09ad481e13a8292a40b033c14b520380ee0a5a900c6c305763f9a8ffc47b092d47f60a08124a3f7033405c51f981f647de3a1874ea3eb1e2c16951f38cce0de415a86df0baa0dca8cec2a5233947c62348c0aa3df0aec19651ed84a2403a8f5c6552259475e15d839b23aa475a8f4c2bb07360dba8dec5f32379479e3988746a3cb0efc24551e3883e10f28f0d11106d9477e0748120a3bb18ac2e084f4a3b70d148e551d997aa11a45e451d78d0a0e6c38051d58bb60dd28e9c2bb0c9d459626f9164a39f19748e747178c2e1c5a8e7d1cf16d9474610b865b0ad9473e32c8b78a39b18b437751cb85663fda34bc6970b2947263fc884b238f195436551c5857a08fa8e1c2b3068a0bc28e0c5f10bf22b528dfc47d09ed46f61e4856ea3772d742348b64a3730ddc8cd51b7856a444480351b586ce193a8d9c6c9204e1baa8d8d11106e546be2ff91ad8cd227028b1c66122c546ae2e284f4a3530dd40c9836ca34f19ec2cd51a5854a195c8ce51a3827e047a8d0c22f0521467e2fc8ac0a1334264185519d8ab219d4419519b856a0dba7d7c6191f5d466613d8370a32f16742cb5195888a17928c9c727108146463918738a0cb11ec832518f855a0d628c6c1450249462e12c8242a31316742bd518785323d3a8c2c2b505e5460e0a0811ea30317fc1ec517f8b761b228bec16f210545ee0b791789fb719bc27086eb1fb615528bcc42b0a3a145a8bbc2b50c9d45d632a84e10d96210e4218554a2e7148437140bb813202ea8b3c47d22cd458e33d9162a2e30eec1ea516f8d02186c37f4fc59f8a13d42dd85c122db1b2481386e6a2d7197441951678caa1b1c7e284f510a6459a8b4cfb109ea459e2e086e6a2cb167435451638b5645628b0c7f909ed45662ca85990b9a41548ac823ca2bf409c364515d8402087a8adc7e3109545660fe857aa2af0edc1f651558c361a0420784170b29454e12d823ca2a3081411e514f8fe613d28a6c663069d452e1e587ad00c145262fe86650db915e62d8857887a717fc1e989c0a28f20c442951458ff21ca2892c5fd2249450e1e4912ea283197c7fd84170d5944fe32f909ca27b099c2da48018d8e200289dc37706e544e62ed8370a26f098c1a7513589561fa43fa51338b6a1aa2898c09701753ed62f98fb4a25f3f547d5512d8bf21b22363c7f30e2a1b1a895c3c909c211ec32c8492a2531c3439b512781b6043e087874d0e25449633289c0a247180436e5121812e02d288fc5d30db9447633c86fea1f7137c35850e9883e206a3f8c7f10aa943262b590bf89261f8c40750aba0321b2a84ec6010a421b72847c41f09e93ff612e82269ff7197c3554fe584ca16d27f1c42109e93f5624987df0fe93f2e24085109f6b0f242b54faf84da172a7d5c41f1f712eee32d90fa814f00c405348518d6a4322422c6b721391c5e35b87168b731ad42dc483f8d6a3f52363c6b50d8d20f63608bba907700f47fd48398d6e3ed22bcc55f0af116263398588906f1b0c7d548358a6e3f8a417c6bb1f9520b602290be90571adc8744277806a09da411c6bb2155206e35c908e90331ad47d742f982860be2405c60d2049200e35b8802901312d47fe480584be) (ReplayFast.packedGroup 6 0x9c09151ad843e46b4110539d8cf616529cdc1d122414e667fc932d0cd20f4a9cbc0370f7a1c8c00283caa72b19f426e5393813a026c2f2539188664d6a82ad055047d4e3e15b802ca71b00ac11051778d8645da9c5c52124ad4e260b5816720811fb690880df0fd9001e39a874d0166001c08553878c1a0a4a4c2c5fd13094e16803866727071754371538190b641d22a5c5150a2e12042a55181a302114a227c44f08a617fc476456b8bd215aa9bfc4810a7614429bec64306594b9631f832c9f2b193496892e49c0b381422f8f949f9714f47e5537b8a7e1c0a687c0db1a1d4cfe20083b508ba4cfa928c12b24a14de63969354a6ef383c2d240ef81e203ba9bac083017e02929b9c5ff0af54d4e22e9352a6e3102488b536f83ea08c29b6c0370802403a9b5c40f00fd4cae045932aa6d3021401880c9025a0114389871f0aa21d343ab872d021604340ac8157261a029423f90dd2146423a9b3c6950d3e039a9b2c7cf00c14d8e78c83031e0d4d8621980a4a6bf1a643479290a47b021406390c126ad1d563aa83e88fdb3fac08544e989d248f43f6535d882a0f629adc3b7081a0f529acc41309dd4d5e063843b01494d5604280a4a6a70fec1f25351829a03340f9523f89e21512687c12b247e343a9a7c319269b09641a7534b817e10ec2309232a3bf06d48ef5349837607ca9a3c083017e02ca9a2d29102414d0e20783eca6830724992533f89520f9218bc317061a193a99ec6850e054976024925ca677198c15a84bc85d3080416242d985d20b643275333839a4cca99cc07300ea0c3416b834ea66f111c1ea42eb820a0b6c175864ea66b04cc9204095812602542f25333897e4c92998c4610165490e20a9242a65f0a34058532d84aa4bd2995c45f01651c960198724a6530ed42c383e6a64f073c8905325828a477a991c385105d4c861c382710dd14c7e338838b066e42bc816531d87760f6a145c0dd059a03ea140c2810b7a0a2a2b9c57320154c6e01a8131008a102c8f640ed898e03b40904fad80ee3eb298cc24903ea086a91dc12b2475455e2069156a62f00dc201900ea62b022c0584db19b620ea46d953138aa632426aac5531aa94c4604b9040999b154c666530f8256343e06d810a99e333c46878cfca61b031404280a2a617154c6a25309879234f2678c251049a33c207fc0ff0e3d4936391871f0e5e1d0c92640ff8e8603fa983c44707b54c1639c80b2a607023c05b4ce9a60633942a68ce8a607154c2a88d6a995b154c65653018ea60432111c55f0aca088a97fcfa70f0d4bf6096810ca5f701240228cbca5ef339c2a98d68a19317cc1e490c899c333842478ce4a5e7149c23f84f6a1af157c2b183d89f6f157c2b08fe51a49383e3dd87209c1b3f3c1ab4e07866a0eaa701c675071243f411790d69adf35bc2a98cec996733f465982cd1a6537fe2af8561189e315c2cf8c529be308fc197422384be088a6efcd631ad6129c6614dd984ae08fa6e7c267069d328e2af856100f601e42da49858cca1b8a471c16d02d200b23f7c38321ba1a7686883ae89a301142688dce8b270ff41da848f07d213a43e487ee8b230514260812289a3134433180471bbe164418c8df109a2012470190111b8a238c7038fb70cc21a746ff900b0b26383a471d0111b8a011c6ef8591063237c426888e3091e26146ff48e3808e377c47182cd1bb21984805498589a201247db8e0291db0edc1ec45918092380c2c884c11c0e13342a68e0c8b2313440238ddf0092380c2658e0f11da381c4c2807b00fa048c01380e10b2209024c2c8ed1c0e012470180471bbe132c707898525fe048a4c2c4d10092380c014802701c20fc42c8cdc50092380c0238ddf0b2218dc3318fb70cc24bcc6ff8dd9091e15a44c248ed8092380c0238ddf0996383c2688145024603843318fb70d3e19846e28dff1be2402c2c9cdd9059a15a447644d1808e377c0248e031946328426881450982103c97b812300524a442c983f0a5ef0134193832106321aac2c7911489a301247018ca319424bf426892fb0092380c02392f71bbd134626484d10c9d4bf60238ddf25fa01247018321040a4bdc12052fd84ae37ba97dc0471bbe012470192fd09964bec97fc1430d614bf619383190d594bee09184cb004e1ac497cc25904814bde2c785930d5149168029245023d404609f9010a5eb07f410f4ef7851a3bda979c223201609842cb436d858209e41b651538b36454c2ca52f18b0209844e0519988e211b4583417d82fa466234bc67b0d2e193a977c6910d36193a841c16f0a3a420a976c0cd22414bae29889f2a5d3013402581e6a5cf05e482492e582f24b8c1ba50498c9a4122971c5e304f209ec41e52e187363e9296fc67120594b762158510a5b7097c11352d98cfe0cb296bc66f08fe3f1296ac47f259d16262ac8588a5a7050409052d18c9a13fc2858fa906e94b3e36492cda0323f8a81bd12d206e4aca965c2a50cee1c9a964c53b0e09412628c843120914b1e24084d2a1cb19bc87252c58a16420a961c67f23a54b0683081790bc60dd28e9c6c323a54afe84d885b20594af6215903ea5770e2c81652b98b3e181c959429784ba0a5a95bd02d0b860d5a95ac2bb06d94ace2f7861e901f432c3fb47d98fb2203a7eec3dd082a3f72958c261044d4abe30483872455))) (q (q (ReplayFast.packedGroup 6 0x1adc31a54c386f641e28b3c53522cd530630b902ca97f05bc9d654bd9cf63f8a95bc7a3256d18d691486351066426c95bc855256d48a62e3922883cb07940f08097016d4ece9d9882ea97717e48af54b9882a435aa5bc44d03221142a5ad30303bd354e0cf8d52a96714fc7d254b18d0614ec381537b8d0a0e7c9bd54af8a821c0aa56c1630a8952ae0b78fa8a95314ec83f44498a7e0e740bc8448a94f1a0c2a0829ca94b14fca51c16527593e961cf8fa4a943077437c81de8fe314a43f89490a3f3036c09591f8a93f05340f9434388da48ca081c2b302060d0c179549d8c361652a4dc41307b950ee23c943aa93319942fe8580a92f15043825495807e00f42c05493873a51f2a48c52921e9450e23e9142a91f0e7c08e854103c952362158452a917051c08254318bf244b41369431109152260b78377035d046e08d848501e5521e9918b0ea90b0e241d553e38c820aec1cc93e302ea437c0b89040a9071a2c888548182c60e9aa3fc163147551f60b191b8a1db1ad41c182ad21d951ee82594798bba193aa2ac2ad0caa5152a3bd323166951d633e8663056a444489d504b856e412aa39c299287151c69c7864ea8df171c31883568e670d0439980a4a8ab11eca2a546d870a2802a35c70b0e5551a62ce94688947128c4195469866a1abaa1cd4391e21519e2b483cca8cb1984978513b856a44eaa31c4090e4551860bd850b2082474aa2fc26d05051e6e0bc93e28e671e6c3994ad795ae167c56d545d808e010c14a545b8c7e19143575459a12e44b2a2bc1652129464690881392321515633b85b8a8a7013c028859aa8a3054427b5439a8723cbaa27c22f101551360fe823ea58f1a0c963544ba1c644b2a24c5ff138147e68fc810aa88f037407d5445806600dc24c54438bfe15f28eac2bb07364754970544187364ad2a1fc59d0d5d46462049190a1c3156433987268f0715643c147e3805200ac870478f8fc61e3a7e1c6bb055a437433b8fc28c3b19642ab841f0bda432c2e5861d1f69470e33191c2a87b1a44175543b81ea125aa1cc3a91d6d50de1c2827506b5478e1e280a108951f663ec91e28e531f8c39454358902193aa19c02b07a24bc215fc2bf00591a263448598a71718049c554318ef20a1a953d2a72541465e30690150ffa202c8cb92b28f0719cc419458b85221e0c2c5542f8f4a50b680a87fd0522187c8cbc229232d50ae13a92a706ad50a630d86810b2d509e20983d4a7db4fb40bf54258f620eaaa11c3bb082a0f52a10c02902fd507e077817ea83b123c758541ba5c641241b94fd38a26145432685e306e519a63348fd288930dd42ed85e30e0a190c28c4441888211242f254198ab219d41178792a82b19641e49415282f11f420f84faa82b203c2b743bf877e0fb2a09c5cd0bb21132a08c3b907b5503e20983d8a7074e0c1b9540d8c1a187aa05c5ab281319ec2cb4fd38bfe27047e9857aa80f082c14153f1a5e24fc41ea5405874e0dbaa01c6610b56458ca00c57b0afe10341db85ff07a91e263c487b0a6ef10249bb53ff829204129fec05107d600b29fdc259047d4fe62ec8518a7ef097490247db8bd2167c95c87db23a14fd60a281209e1f3c3c1d48eb4a7e711f427d507da0fa178c28a53f1a5e201f420a821f0af54ad695a85db1f494fbe2f78286a7db009424553eba5c2176c9f4c16327c54f9e971904906e93f4e10e8fd2a5e31604978821ea7cb3d2471e848f1e714f8e15d839906e94b7e1c592dea29f439423f8535229e214a9f0d2b3103a20923cac275055a08bc185c30b052240543ca53df8b3a187a9eec0e102414f6e3388fb11f4e40b42e190908adb17c4329856ca7b310ac28a504b8c9a0ae48258518a78718349e153d7a7a6238c9eac5130a2a1224218802ca7a7121c2178510a77b00ac1df93bca7a317a49e3871d25414f3e304931ea79b09b47cf53cb84ea43e484b9090a79319e438053c7842e09c414153af9082170c9d753c584da3f347cf877d8efa21328afd15f20594a8615392a0a3631b0c8d851e18d8647829ddc5e127754ede2f593b689d304dc27442eb828e0baa34bc5610d2d4aa629492a88b5f19142d74fdb8a5e3f6a888c6c3222144560289114a03f19c480f53c38bd6187a99dc6c326754da606f93688b2704dc2c952c589fe4b12914c5bf245144be23e912ea28719648a150338c1a40ca41dc25510754ef630d93bca5bf182496f53a387fa4e8a9ccc03d27310a2e09a828aa657030c995533181864cc2994c40526514f0609980fca46702fc9194219849e08620fdc55d03f54ea634093a8852f034c14b53a5828a4e929c5c37d27154e161bc9384a66f104c99b527d828e49f290ec345243916263088588a77f097411051c18bd64702416c12b105920261dd880889a3010c26848ed881a23b2981c0cb26054afe20990d6a4f71a0493d511983fa4462806c40d20193fe601e8ff8a03f0e4495f901ea77b1a048a953bb81de02740bf53b9a1c6496a9c7c2b9271d4ede8af92dea76b0e149539322a767426c42686caa76307c40f7807ea75f3e9c1ab53ad8856147428a45b78b6e16f491353ab8d12166a9d4c54124f542b613190aca74f0f5c01280aca74b130c091479390621e4c185537387aa4dcc1ec41c9839244829d1c4a108ba0f929d0c6870b314e7e03e807b047a) (ReplayFast.packedGroup 6 0x3848d1536b80a24daaa30d4610bb24b22862c421103643142c64e4b9ee6392c2478f78ab47214c7e795a1870e4a82a8dd3230e3a4f3214ad51b00c10a3e14a85c3051d1e4e152865d066e1e4aacac6132b29567e30b879e8b1b19cc2c654718cc61b042ee843128e151e636094790a3151ee33186c1090214ec341947b28c1567623d866f0c69566e33686eeab33147cacbc37d0ccd447e28f911ea2d711f48b544198aae1062829c3851e6918c62ab85f120a643e22dcc62f0c4618a431885b8aa7b4c8ca9e940ca44b212486591d08f3f1e7cacb86272449565e81686210f3d55de3fc88590ff6426cabb5595871e43ac11790d50521564e130822085830b0413c8374a86b0cdc835481f84da207a2c6c6110b19462636a91890c3d4ee61c493b8a75f185c1c686eea2bf1b04a1a462b8c6618ac31283870b6e457c9d786c8ab23198c01e803b05e9563e0b1913a986b317c61a52e3a5c644ea2cbc6810c36165ca4e55338bf60a0a2cbd5330b2d1c3e3a2870f00a603ea5edcbcd2a822f6aac6d3f90e090dae1b592e2a0db41b48964faf8aae3ebaa76c6bb29d95626ac4844cab1717c4a715589834e1142ac3c5e30899561679f85691dc94bb60db92ecab0714c45e853b7872a4edaac0c0c7050d45a683b9168aac7524473d9562aafb0e4cabe4faf8bea3ebaabfc6150c2e2c02abec2750e2d55ee3048617164155e61c58802aaef0e1c90a55758c2e0e3483a5573a04e41d28ffc4e123fd09fe2e4827ea42b41d437585c32429473623d91cca2f305948bc4733818a07ac399557188fa0f2424c556fa136216c83851cd89c2124a20ec6b70c2a10742e587a510ae47341ab45a7883e11f42f983c90d6e155caae8fab22861fdc3fa90cb0fae172c3ef8fb5087a183c24c82510812031c09b85a68fb30f243ec91bca2cf19bc8b3556d8c1241d2ab5c26d270d538e23e92ce8da3538c368556985323c9aab3c47d0a524b3aab2d5650e0941ae835912caacb05949fc50578bd61b4280cd4172032415aab1c6150a6e1b9aaaac4212aa955861568830aabf182c3068b1e9c1f21243fe93c284ff09fc21e45a79c1e169aaaecfab101e46f2aadc40f07e1507e33e86aea7274e4ca0f555981aa0a82aabc09702fd555630a914eaaa714bc3378820aaa30e7c99e54eb890214f4a75554f854a1974418554d8a56411295dc67125752fce38a86cc97a72fcc2368bd28407080c11e554b8cf21c12058c08301615526092811f0cfa4a42aa3c413007e012c06790aca95720dc28f94aaaa8b1c443ae8156aa133f3410b9509108d550e1058280aa8311fc2998fe2aa7f1674815553d8ffa1e92a9dc0db0e495166a2c90dcaa73107c2e550ed88fe43b2a94d02b265a165a929c24924a5519e2029466a86717fca1952d78a564b5a8dec659237952be34194aea7c7177c9f14fb58cb23ed28e8c5f523a120de28f837b02de0dcc31f9529106d4a060239280aa6f02dc0f155358b9a1b7aa4ec681293954ce88c9400895f012402284aea6ff0ef49bf5531871e27faa97c5fd292954b6a5485d90a3e4dfaa95c71d06ad54a62e986e2a12f425c87555278d7e1a0c32784dd20020514948811eaa4b41dca4851f78256036c8fb55239f9e302e13a835696e7302c9c58b72aa4314ac62454e18a3e5382a8fc52b18e90f5e1db83d6aa3b11b460d51b38a5646caa8dc7cf07cd199e33386e0aa3317d45bc4bff88da11c45ff551788e22d5aa88c53120e152f6a888537297954562058722aa2714ac847525383ea494c10d55118c2a14dc377511f8a26145431e911eaa1f02a42168452aa1b04fc091515f8b6e457aa85c2751fad456634391589faf3f5c1ab55098f160b42960c2ad2581541e1b885db294d54162f586c8a2e718048b942858bda10d4142417b858605ec1b751f5a3ea211a8acc9c126b64562a81c271203d46ae4238841106641dc8d553b78c124edaa76c27529d94b1e29d92c6a58309c48f5909706ad37de1bd8df69f9710ac28d8fcaa1cb05e429e9049258120ae4158e7b21c95406333837922a153fe30490e4a98b1ae43738855298a214aa7ecff9065d53ee2f491d121b343647cf54f9842e4744406c80d05a9531e30094c6a5ff0a9c138821706ba4bfc16a54f78052009c9f854f58a4a078a913c3930c2e09d491354f38902480292bc37d24ad53c641987f509e9515e29f9456a9df199c1be86dea9db186420e881c8e07151438154eb8a3a4b72a74c64d057a10bc28c53f382da10c428c501784e217e480b517f8fe61c548bf93f2a9cf0db411f54e588564dfa8c9c2a723264962a71d019237d10662f485ca857f0f6c20c42bd857a0afaa70c16502b95046a08931d0a313f1e1c38fc6a96352c4a5483630bb25182a6fc17902b95376341864ea9b74c843b9415d8a7a0572a6cc2dd0c9d535e1cf9456a9a73f3ca378fbca34314440c985189fa709b48d04df782de147c6fb8fd30df21b8431e863f29a55186240853b0a3150160b782b5227650142f19060a56b0aec83991e907361a14a3092b4a9ab3ec43b954d382de147c1b985e30a2d5346397935685ef00f401d82f6a0d741aca4254cf9f4e4a82964c68325914f7609f93dca99b0e34a6054cb8d0e46c240fc5590c2608bc40f5045a08a3eaaa64c7f91f55531e28d86e2a98b20cc3f991aa8c6b)) (q (ReplayFast.packedGroup 6 0x157c681833706f60ddc5468b8116fa2e1c136861305221b643c047db8ac2159465082450fb634241b18d068fb732842b087db045e272c9c44d019942158468087db045e272c6ff8171074e346a6ffc561045e32840ba85df0c960dd41d38d13066e563c5c04d018ac2159465082451a0135ee65d83071a0d35b65e9822f16091e5633a8613071e1e526aec07b00fa0d3a0bacd5d02ea32846b6807b00fa0d3c2af856327160f6a6b6d0d702e935760ba92bf2a561c248834d5b8812101c6b64d3d8abe158c28e83da9a2310cc1ed422385c6088a629c5610aca4be24e6c55f0aca4882469c1a51ae51f6e48e89cd045e234a0bac5650abe48842e7863b02ea1f6c6298dff0d4a1c243718d3d03323eda629c7db2a56353a3edc1750fb62b5e36b87088fb705d4384952b1ae605d41be86a50abe15846298d110bba173c56b8d5d08aa356c3ed4d5da41a06846534ce199c23292688c1752a56157c3848d1119fa537ca734d118abe31f497181750e1237fc2af8c7d0c761b5c8b9930882eb34942b08ca10aca098c120952b0abe35ec6ae8cff1a2215a463c8bb9045e2cba0b8c17102ea4102a95c2670d464ff41508d249a7b351469e848f1955329e6538d1ea9cf31f4a738b84a617177c325930aa9f7070c7f0503b9942177c32585650ac6234457e88d307062c1481d8374a9bf0df46a74d5b992610ec6ad53bf8a4211529cac24f19e537662b085651bb1438e87190f8a6174e241b95203834a34827dbd30b19b933ee20b845691c715942b188e2994332849df87088fb7157c2b08c19182a1f6c5af4ca7994e123c68e4ca19f6e33ec1a38d25241a0a840678c97194211c41a14fb78c8218ec9ca8fb70e12537c36b9202a9f31904324864b0c8e18ec0df81b92225480e9018d16a9bf480c69053fd8abe158403b80750b69480e2b0855f272a09949018fe4a72b190431d86ab272a4efe14c8d170dae3482471c8e321112b5e2af856115ad4e56320863b257b1c2435550df8abe15949df4cfb99f62fdc86f8b85257a4e549fe85df0c96173c31d870906f20dcc8c2818d0dc54ff6320855f0ac218ec9fe826122a14e5695e90df170a33ec5fb864b0c760ddc17852bda72a437e16390df04464af4a6f54e7842e2b72a6fc55f18fa2b7410b8cfea57b0b1c86f82230abe31f467d8bf715ba085c67c837b0e11437e67d8bf721be1c24163855f18fa159456e8225042e0dec67c50df8abe31f49fe859d166a436c56e4cfb8c8218ec95e8cfb27fa3ede35684171f6d33ee86f8709058e157c63e856515ba089410b8cf90dae33ea9f5c271054e0ea4a958f9ea1bf4af45c290df27d64ff4a29c37d0e114ff6320863b0d554fae9f584170d423eda9f5cb8521be0df432092bd0c761c2435653d58abe1594ac950dfa57a437c2af8c7d0c764af432086ab0d5e315c3849173257e4c269848c1ca72b0d145c25311854e196c13882171f3e43dc16852e399f615a46ad52dd8bba157c2e7856308a60f6a95ec55f18fa0d145c28add23eb546c59a519f81d24c428a8c6ad21e7105c2da50df8b3a157c63e856515ba564c2fa91c3170a196c87982a701ea53e283dc26d29f5413e33182f722a13e8606a90b29f2317ac8274ed7871a3cd21b4ced70aa23e8208dc3690b260e6483d811d05763e4412c868b21be058c1608375233e520c13d863d0d361a7c26c93fd0532046c810c1a51ea53e7676b85531f390da62c9868b05760e6486f907b023a418c81091e106d218f434f84d898a72dbc6298ac318ae1f6c627519f858208fa1b4c17102ea164c7c8839920f609641b4827927fa539a891c69f097916562a093ea8b27058c0358011002a3e441cc907b04b20aec08e868b093a1b0c1b7837520a208fc89185db2166067c05b81e70b26131434d8f528b2701ac85985830b2a1a9c01d803f1e923d0471e85931e71448e0358011016e07727f3d1f50d913e5e15e8fe69c13382422f8f96a1cb120496e506180a2013424093949bef1a0c24092e8980301a403284ee8db31c5487c46818c361a04a2946878cbe448a0b9d3d302e64f52322c259047914e6297852b18b50dae136829282f30dac3228df702f21a1c36c8c690a72310a36cc37b02de1494297899b133a506a0bcc1790d0f32144ea89d3295505e635b8525233e14c483085e30f36106c0bc92bd29be12044b88c4312e630045d286d921ca1a1c1c08b1b15761e842fd881e9bef0dac6fb92e2a5d3013402884dca5cf25cc4b8802ca5c729ac8cfc531148d37de322836b0a4a37dcad283991782149459a919f170a195c19b906b15b9467e4ea817913a64b8a6fbc64502f214946fb92e925ce14c44b84df78c8a0e648cf88530e2a37da8cfc531174a417458d5129a25202ca6fbc6cb0d9a19548cf464586d62fdc2988bd486d719141b5839d17aa14b45f28df729c22fd26fbc64506d60e745ea852d17ca1a0c581839f171e12046fb8931125e10bca388b53066e195c8358aa28b2f19842d585969bef059481f436b9456191429289ff073637dc5288889110e0dac50c8a690caa05bc89d9049941650d44f546d9a836412436c94788c8b1914ab2958d02de5182ac6ca470a5a295aab2ca2b0c8b149432286792ac91916292844909022f942968bd4889305e422486450c9a5632ad2cbf714d627544e992e6a347) (ReplayFast.packedGroup 6 0x14bc373499b9a7223344888d3d10823ec47d394cd0cde266c86988f51a8224bc2c988869a830e4c4174d3d9a72244486988f51f9a229a69cc8cd0c2e0e5433886552976229a699d0272a0934c62ea84509a5f119c919490188e22402696c6610afd347e4d98ca512a5347608e83289a370cd48714d11807a00fc2ff85809a1b42bc83a4d0b8c12187a684c59d1a0f182495945a78cb2169a67cc04519f1340e30485eb22d934061bd88d69327164c4c94ceb883e453a087c045021d339e2ab90ba99c7179c2f885eb292a26ca66fc5eb0d99337621d937499ab0de48774cd3827239124e5c8fd0566272a665d1f90959135e34184d6998b19548764cc39d1e123c70c4cbf87c6407248ac929193e24ca484c909193e245265ec5f10bf2228a65bc557103a1dcc7cf4cb38cb24322652c5ff194932c686c91d0994b1984a4a4ca18d16198c159915e993f1994a9747a98f524a8217bc66305660bda64ec04f009a1934321833287af10341eb421984321d263a4828a9933118422f8f8c9923123c68747558eaa20b202dc4a50219016602d80590f761692428d1e726a9023e42892bf011d323e0679326811f214404790d700ee01f41508d1e811f154c0474c89a6f21c7a629c9cd18a64bea392c0dd0e49320e1339084939b01240238d0a8db3008408b80b487b7332c6b040f3827234c2047c851011e1b641ed80f3032a4b72079c03f25ba03cc91643db811e214495f86d907b6061c0ce8199191e435c03d807d081a356c06686410bae07cc0e181bd038a4bec3828c8320a232cc6868c911ad6330c6bb8d57196209341848031018e04dc89346d9811e322464f819f19390f6ea5c8850811f3224428855f0ac632649ae808f19ad025e1639010811f158c04780c71916157c9838ce6811f27346698dd919aa033c04b92bf19ca1b64675840904a200d4025803f0aca158c1ed8c8b011e00b406c80e1196e04c49408307216633621edccd5008e3314675840919a6094401a855f0ac60214650871f0e5a4d841ed4ca1a57e339409e813119b232dc80882e519b9025e6758409194a4c0c64580c719ae025c09a813719b2551c6724097939a334c6ec8cd5008e33ac1288035007e157c2b1871f0e5a025c6628d1126a9025e6ec8cd5019e012c2b28563012e467c0168cb701b24a04184932719bd27364e68d0081e715942b1804b011e00b4324864b037a06dc0794c8f9a7a4222644c8511912323c42890d70ac240342308ca10ac6157c9ae807b00ee01a495f83db015e2144681803f0c8218ec35786410c92192c323863b1fc232f40e0911301e602a48204cbd85e607ca647c561201a117c6714c8990a2157c6478c8911da338a179c15f05e53226428855f0ac64d7465e8c8903363502644ccbd1aca32fc20480c31911340e0ca819925b9340695f8cfd8c8218ec3574cf9825654ea39ec76f0e7933d6254923499e7157c2b08fe498a70c646294c8f90a2323c86b927919ad323e6478850999735a42538cc0991f0fec061855f0ac633cc1ed8c89a5ba061c0cf8199257e157c2b1843321ae4d7403e8c8f24663222647c0330086157c2b282211996323c6a28d4f19f2022c052813704a24302679c19d0336352265fc55f0ac60f6a64ac6f90a913246648854d192932f62af88ec996705c432086490ac2403426e8c5f1851328622f8d629907377c64184a1094a32f2641cd5f095232fa63cc14123bd2f0e3208649009a014426c46d980961b625dec08f25112ee60d38d168adb03742b64b87893a20b2058c0bf01612d1e0de81f2966f011c126871e965f07040924af38dba28760cf86de923b023c05e80b491a7036c88b4851853234722b6c13301f50bce0b0904082eb0e2c579417182e205d41c48175070240ec500417199422bf46508919123a05d41c085df0c962e441ba8171143905d6650855f05e62ee45978bc310a2167446990f91092432c2b6820b02ea192c31d8a9715b647445a3920305e92cbe4698ca110a20bcc2af8bb90aca2a5cac98adb165e33ca469cca105e6246448e930b19420e8c69c485199420bcc2b08bbd0abe2ee4428859f1781214665082f30abe2ee46ac885117862a5c6a788d319fa2cbe10b837d168d234e2af8565044a0de41d1485199420bcc2af8bb91a9e43e442490cb0ada082c4698ca10abe2ee40ba864b0c7632cc4288b4695e3355466f49cbab2223f23edd22521f11b6601d85650ac6025c071802c85e71b6417987db06ee29ec2af8b2f02ea159411289cb15e11f6e36c87db166e157c5978653160a516453d47db85e60df436c81750abe159411287db19ea2e1c597821714f52e1e3ed855f02ea2df42b08b81170a167c6998d1315b74ff492a47db85e615843ed833717011f6e2af833706f61f6a179cd3905e632841d147db96aa2a345be90dd0f4a2e143fe92b885e705d46968adb19420bcc19b88fd26150bce32585df06e634b456d85610c76564417882f302e23f7c3ed4adb809a013c6bd47dba34635ea36ccca10db20e8c69c85610aca328412286d90746342411781751a5e0cdc5c087db06fa320a3edc5611942159412286d9074634242af822f18f24f2c6b646d99a021f6c86f86d9045e15842af8c790c96177c1b9817506ee2e0456d89cb866e085c67a46d98c96177c3ed83730ac21594650824502ea)))) (q (q (q (ReplayFast.packedGroup 6 0xf401f80110cc615fc2ce862718161e9486985ab1026244487e89be886f00f401f80110cc615fc2ce8595002500be03880130022198c017803d007e234449a8385115e10dc4dd857f13a616742cac60d0f3640dc41386272a4510de01788d100e224d41c2801300220b1c21b8d1b139510de0098071005e24d446893cb123101c6878801080d73704717828d1c6d004e0358013139d005e8698010802701ac2368974802301ac00a801700de01c421b886910e2224c2ce8011119e273c4ac889f136e22ac2cf951b138e24cca4e942907da08f42ca888a802321c4008893908da254a008c011114e11b444c40118022233423688ba80231ad4449859d113e32f421b8011278a11b44b5401184da224c2ce889f10d2004421b8013002a005c97389b30c3232dc21089a9294a221a449c871086e224c45988a721b6347a459c89310e210dc03588a312b222ac86d8ca5136d228e707925a912710dc03588cf119a22ec32b860b206e2232448cded1e660a3477f48818b9a1c02439c92d0b3e24a2438c46908e225c2437c5e308a121a601789d300d6275c468843724b621243fe93c30b3a00f401f88691a5a26ea436c1931ea521a601788d100d6275c92d88490ef24f34457479f859a3a8221bc8f508da237217bc6850736433a036d2a1042e3e9c5dd406b80d601bc14f806d1e4e1c1c17b406d86fa01b218bc2752b2901b61bd82f70cf21c1c32f8c9f00da01bc03883170f3e0e7c85094af086d2176306942e8f3f21bc64f887110da21a4a8d8880886f13bc899431785ee1c1c33c865f00de01b41a786ad21fe005400982c5193e01c42da82f70cf21c1c32f86bd002a005c03885610c3645bc8a984bd07d90bde0178c9f137622bc18b82f7042e23f49c5895b08e2274a18bc02f115e327c4dd88d106fa0dec47e951b12690bde866803d1db509be64c8dfd08ba37ea01dc3170c9e0b5c880403988421e14a48402f807609bc13a879f071a185c01790d300722244991909b0f5e0ebc42d829b8aa255b201cc03b04de09d41a8879f0536327c30b85ef26424abc3b9841b27de10d401c82f7129900e601c803f10e500be137835100761e7c1c6806b00de0a7c14d8c9f0c2e00bc372803d007e0e8c76e8f29086e209442e88a32a06242242ec5e90ad2503221bc26f0076185c7d89321118109be01d879f071a01ac037829f0536185c01786e5007a00fc1378cd521a6245444b83a311fe3b74794905d0ad2410a137c26f00760e34035806f053e0a6c30b8891112e4c7c449837b1e320e64434426f8f3e17bc01d826d00d601bc14f829b0c2e1adc01c803d007e09bc76d8d9f1e36345442e82170ad24f8420d843711b221ce30093be90bb0a6c035806f053e00ec3cf826f071a3c6464f802f122a23ac9e7890907322202137c29b005e2174137837b12292176680829a84df00ec035806f053e0a6c01e803f21b6085c13795848f3f01ac037829f0536327c01d86170d6e00e401e803f13661e7c4978cd511ea229c13685f521b6085cac28d991dbe3b6c65b86d70daa10dc20d845512a51e7e14d8c9f136600ec3cf88f52a36229a3cfc03b0c2e434c45395031221164e2f4838d0c2e421c81a905885370a6c035803d00de0a7c2c98ee48537164c017879f11f60a6c455479f80d601bc14f803b1dae1b9486990f107450a6e2c9802f139e00ec30b86b700d600e401f806f04da17bc10b829b136e3cfc6d78d230cc21e6c688882712b210dc7de479b807a00fca4a857f0bce4f7a2c9c6e50e1115f6153922685ef00ec136861711b2247c7cf83930dd21dca139c2cd1c8500ee139802f119e2334304888d00760de445b9503128100ee139888d119a1824331803b007a0bdc53288b52a0622da139c8b3005e233c64f88c700d600f4037829f111a085c7728edb04df1b5c770402f933618244398d41121a15f445f90d3116622347e688490ffa1de4865885d00d601bc14d85eb007600e4017803d206e235c2ce827304de227c463821715b2366471583c726ae03dca35457d921a15f42c9837705ed164e2be890d10e635044cd86090f3e488c2ce8593278a1e6c44f8901134622048b38992913f00f401f94428f371e7c2c993c510e624342be8039007e10ac22885d50bfe1e6c440459390e624342be8039007e164c474842b08a217543cd886e8b2723842be890d22ce23942c9886e8f3f266c448879f1172214a3cfc79f113e40f444c479f8afa24342c988688afb21cc6a0899b0bd615f43cf908d112d1e7e446857d933617ac304857d116e09c4873879e91af00f401f861f1f3e1674a2188c68afb24344398d41133617ac304803d007e405c86988d70d924f1442489290ffa17fc9ef857c921b21cc6a08947121a34e44494d418ca219543298d11130524364cd894704da21cc2f58609007200fc69c838d225a52ec82d88490cd624348d3942c9a734edc4cd49479336182445f88b5111a1954338838b2975240647093c513052306446905d112522e638a925a90e7266c2f588c110e6251c45c8901123d251e238899a9283434c45a4901872634e2460c8530e2a415c238894090e7266caa98873118221b42c988b520ce14c445d48739336554c4398471128d21ce4cd905d1202046c23888728dcf19bc3734d3da1a623fa69cc2752b3d266e4cd89888dcf) (ReplayFast.packedGroup 6 0x242e7f59346812b025405648ef875e434441748c98a5214ac58f48a5a7d64c42450c8f50e7a08c22dcc5b904ea1ad42f5860d0d9a2124420884d202a1ff42e58fa70e364e1c148940d286e0ebc1d580c308b609348c8428f815e0eac147833504520cbc0ea832a913b1ae4a9c48958d1e1e32447c5ff0d86179413d94330059220e01880350501218e44e88458caa353c8ad9504907f097c1a7480d870e40b44298fcf0e2a1b2c313883e8fb30e14a15478f871652f23c6c0e727fd199e01a8033111e228444a865b054e20344a842cf90c61e3c4d28883138a32dc5e98035059e272445289bd04e2233430494da859f1e3c4d28883138a147c33388ef059e21144524667910627143c789a50a3e1f643838666859f220c4e2878f134a147c3ec89851362218c65b8bd3006a00dc01982a7059e1e348658ad911491f66431878f134a220c4e28cb717a6147c01a803306fa23bc45282a704e21f644e48845059e1e343bc88cd1379211644189c5066a0cdc485867f0cbe1c1c35589bd229216744d8907b11911f6613882a7006200d401995a1070e1e943d187790f160a2416a86210b6d1e3e3ec8bd3108a23bc15380350066261c23e865d288a1e3c16a4951806a00dc32d856e908b220c4e2938b12a211c44de47d9910627141bd8031006e22943ec88ef130e11f432e94450fc2432c3eb8ad9136219948b98951083e17ec21e47d9914a220c4e2938b12a217ec4c38883138a0dec3ec8031006e4e2c4a8841f087a1f4c83b87d50fbe218c6a794170c46054489d870717e609ac4de89c9108a265a3ecc883138a4e2c4a88031006a3f244d887d9130d353e23e94449a930b5487b82889107261c6a488ef114a17e4018803523d621243bc828904d609c45e9958f1105352645285f9006200d47e688490ef20a2413688c89a83037c0ab4d3d860e47e2179c243048a01f401583ee802300441794d39802253e2696c0112615238e00888e29a3f0044a3d4d1b802251c2688c01127613406008936a99c700447cb4cd580224f9a0b9c01102e532f6008917c996f0044a554cb18022506a15ec0110579329600894ca993f0044a744c9980225402644c0112905313e00892b497e70044a3a4bbb80224f8a334c0110cd1299600893d694bb004482549d780224e3a4e9c0112159273e0088f949397004484149c780224b424dfc011258926ee00891b0936f00448f049b38022443a4d4c0112221268e00891129337004488643c180220f024c9c0111ca1262600890b693070044852497580223ea24b8c011208d20f6008883c92d700447f8495b80223fca4acc0111c5100b6008802c80ff004403f49539b5210ec79c494d9e3a117c6f049478d7e53724a0c163073a541a358c25b0d6124e62de85c32ae61b2249ac61b047d24ce097810a925f149c96a470f80661c3a496c6b922d524a615a904e8c631ad4318491f8cb2562a13fc5bd04fd246632b9508922b1954a7149118caa559a486c5f5278d222e95f888a92130334a7d49018cb255c23ecc5f30fb123fe32a917e91fb17cca0a400982560022038c66300e100be207802e91f709249b744d78a76135a47ac0c1262911261ce844891d71824aaf41038cc6040a474c6632309239633191768203198c08048e18cc64a92178c66305e1237629d8df68c7318e431d863d0c6e0baa142c5c90509236635c91aa91af0ddca0248d18cb64bfa467c657276523362f782828c3b1ae430e48cb87164f6a463c5dd277503ee2958fc48027004420b8265216d002606d80fa800310ec9cb872f014a0004004801291830eec9ae458f8b1e44522b9c6630ae522fe21d887087cb04ac06d84a907ca4c0245dc7151f9e0a9c92c85bd06ad22e632f90308dc7197c37148b786f6261245ac879116711b444448af8bfa495a455d1490d424492407cfab101e3ed218fc31f0c9d08660fa821885eb198c17a48a7811603043a087350eae48442948158913f03347f040ed828603b4923811f024a133c94848998a6214a452e47c9806232221f2c73b0f9202cc00483e4912f0ed41fc83ce912700c40638720911b100401b80c902721c7a445c149082613bc34f86950d4e4d9c175927d09064dca443c329238a0cb2439c3a91e5521c6062935490d310042048f8e8f3700cc0188d828b2b313ca8d8b228b2309c4658449b88060f2a24ac143229a552221bc03523d90fc6098810c80e30de4532406f8936189424a403f8b761b3201ec011009a431a017c4c10b2200a41f8401786064c3a00acdbb08763e02009c037087610048a5401180e20044331803d007e005445b8017116a004c463857f111a233486e85ab0f4a232c3fe86070f35004e0388015116e005c45a80130ca651644464015802a0e1400982750022198c671886921f21b24313865518161e943fe8989130618343cd4015802a01c444b401580e2004400a8385071234f200ac437002600bc0388011002a01bc2ca89290ca6438c19a9591056608f4497860d206e1674a14887290d30044420884d1f4e1c6c1ab83ab05460cd4ac8459584da004c2fc80110b2a512c3648335108256447d382a306ad165621b80130caa194c4c144378b2a0e1421b45958022198c00985f900e224bc306879b17e6209a21bc011002617e421b859528b21b24488884d05661c6c70395908b2b)) (q (ReplayFast.packedGroup 6 0x1af43848d531ae923264648b2a99df33bc2a88d789c8b100491e4dcf8b9e17742284dc5818e1c4c39187350e5e4d1c23480a49b7b4044331831e9acb198c170864e991301240238ea895e72bcc77a824d1e292bce12582531dfd28760fe9008912f49a444b49c5828a34024d9c25328c5242615d8c888d3b11f4147445780564bc218fc4b9063d0f9623383e4877f070c8fd430da846193a15ec7070cf2197c35e869d057a052c18686dd22921b842e685cf0ba617540cd87010dfe24240f9809f2b2e01dc03a80632672089c1a7864f062608244d98eef0d520efc22b430d8e0e19e432f830d143a1bfe37f81c70e010c364e282bd02961a7438386790cbe1af40f9819d0a3e067c03b80cd0dbe3f242e685cf0ba6175437f8701013e2bcc354913d1aca0c3418993ab098a15126b2cdcf23e60e82579c06300ea3eb425e84b509760c341e189d7069d2716383867913891ab66f7845f1e8d0af634e87070cf20af435689c58cbe14840cf8fc91fb91ab6383865f0cf21ab436e91490c02526a34ec7070cbe061c6b242bd8e0e197c33c82bd0e02173457945b59b8a117c72942bd8e0e0af48a4865f0dba19e4356814d0b9a1bfc0e381f300ea1b841be8227019a02f41bd81970d7a1aac2e7929b033627141c08dbd0b6a1c1c33c865f0dba173437f86010b9e450435681e90d7a3bbc25e8dff054609c434e83568b6b2ae472b8f670b6a38c61278ee48b6b134409a85b51f2610041e480a68b6b16d47418e1d880200022daccf908023e4a15ec7070cbe19e4356814d0d56450435e8e1d03e6067c0ce807500c6033436f8fc91dde17342e785d30baa16d483f809f097a12d425d83c308ae0af410291529c3b1c1c32f81c7223a28762e68a1c9c2f391c6e28e1d1c2e38c40978e448e3b3cd493b8f888c4b09c486e871d119916fe2df94c48b9717e413686b50842186480e85cb0fee21247f18625225940763178623259d405ea9a87009fe717ac9544ff188fe44d4aa046318842182c3184feb8cc653627f2c28724660a4a7dac1ff043d3ea61298033026a49727cbc137027604f47104f9588be4cac39f83e69f1f00cc9264f8d8aea3fe27afc0db25f93c7694892d289d3129c06d84e89ddf053427748ef8d6a464a256c38511dd0eb685483ad025a04ec25645818abe1604a32802704024862775ceef1ebe0b347274edf87c620c43f3901c9daf08141204e8f8b9e1b72728c46915752b16728852b0a5e2b12728cad30a4e2b32726c0cf00fd391618387ec9c5f15d49584e2b809a013c19447ff8ffe1552714c04f04b601fa6fbcddf27e20f546fb47b58cb21ed4a0b4e1984020892036c2a700d92c66306860b0c0e2c62707c6590cba2df2703cb5307222d0a6ffd1d91bfb11c46fdc46d178916565b78ac30b2a2f7a500c391140137de10085809bdb19ec2d5952898bf14c42978a3e9853317c6144ddf805200ac1624c358a6214ac520469389161a4a614cc29186937062b484050b5136ee33182b506f24e0a6c1c6010a4222e26bdd21d1aef3fe46ab4d6d8cbe45ca6b5c2b704411e4e23e87929acb06143704d6386f64a0a6adc2a706ad2b562178d1a95732b542368ab89ab300ac013848a80e701cc1a74d5785660d1417a4d33831a23a2633c20b066a0bc25a0ce4d059a3baa593cadd08e22ac2563c47d2aba1534465c3c9217e46f221ac60904e20e1c2798435245516de1c58671055a232c2db88410d99299e32e82a72b39296633c90a122a21aaa006c00d046907be0f181e703de048a52acd332aa5293e1538ce694130eec1ec49fd988e0bc415b823c93d303349cd48ff818e4d522dfc5c10b7e53c2442c0df02b120d60b78cd488cb013c0fe8a648423157c330864e841b19bc336820d02360844a618c66851f26942959160842319b4337820d02360e645a082bb0cd61884563912d1092210442690151f621c6c1088b270c2e41b483a81e9051e53d2108c163041b19b447f8a67106a27f430b866f14aa22145a086710c52188435b8bf313d228242fc912d04da41b4a1888491082207406280890ef240547d88283204a0dac83a8211041a08d42328a378eda4c1247fc66d106a19bc52a8885057619ac32f837b137520d63368b4102de2964527883514ce0dec51b48358cda293c0a8862111fe214c365884120ee20d45224a378cbe45cc51b8b71934a14aca644b418cde19b45a0811b071a2c9a5a0c66d071a27f2504cb4116e228226aac52b134a1bac83a87f923b92dc608d8b709a9f203c8b29142988f0acc1784c2b82924d624e4c4bf03824f724e2c1c7213d016e06f805a8ddf19c44d287f90a561adc23e84f50b821714377954f10a526962958859134a41d24dec67b0b5626c633086aa934b14ac42c956d0c2a185c58d499786f6148a4c3c60f2b3513ce138860929b64fba269c3d7263a526c26942cf8a4a14a427982cf0c3645bc7d292e113e6288443b88750e0e29244b6c97b148d0b3e29284f30a52149c1678c2b163229144b6811b2aa22f4c61e897b0e0e30fa4bdc3850b7125e6159834506fa0cbc17888eb84aa5132279c8c90a5614a462f8a4b188a25e408d8bd9070a13cc3d88551075d13ce7e788eb070a09d4294852b105e51bc5b494370a5214ac35c84f31f7a4e2c2f68c0492f3046c5ec838512f625e462385b91889) (ReplayFast.packedGroup 6 0x21ca6acd36d0f320d047834d2d828a1c1c35286bf0352373c1bf935f0582048c11f82f6886f2d144c1851d0a8a1be437886f50d421a9434c87070fde49cca508d2d086e1e7e22381a7235e0bba21bd003058e375c28e8fad24e60a8478681a91ab236143cf8e171e661024823804523f200243a3900f086e0cec76c4d598d7e376c8d78dcf044235647104ddb9e1a0b1c6eb86bf257e455c7f5949d077641ec2458af31cce03644698e171e6600cc9b848d39e1a1e6c4694d2d8fde3eb49398d2d1b0f4c0c0d44d2d8542069c1bf8fef0582087c6c28f0d1bae10cc35f80b7047a090c040842d013242b41ba864b0bca111443490bb0e5e02946c349838df21bc435086a50d321c1c5a287ef1dd51e7e70f8e5b1d561e7c8188eae8fdf3eb493982a1180207a46bc8eef293e07040e2840f22aa0f4c696819d033e260c1778227110e090c6ed8edb1e5623541c18f250fde3ca476e8569157134b62258f3d03360dc417788870486089c6ed8edb1e5623541c18f091cda0c1c77c4b45a1a23eb49398c01168a34b415087070d4a1be472c4d2d85421be435f8199032e3b4434c91b91a5a22525a2cb450e0e148c868c53f1461433e2368a12968b1be43528707168a3bae7d69273054250e25a2cfad24e60a84777949f038207148aa853f0a463b448dc8b450582087c12090cf1dd63d12864c1df2192078a122c2c1048941ee7ef8ed705e935ae2e785dd08990bbe1778ff69a6341ec7634aefa272552a4c1c98306dd18c65368ae515d22bac3188aee9307260c698837085df35ac17750cf853246646f48efd851a3bf2866c0e12a1943260a292989a7b39c471e8f111a7a3bf2844d2732a96374c98185d71f5a1afc0a6949f0306079c94881232112476c10f4ed1a33237fc1c28f2e91a73b444694ecf9d9e234e70f8e5b008a234a863c14d269143069a1949c9b9b01146e650bf8dee079285dcaf31cce1c8a6d1c0370062368a85bc41307764dca78ad3d31d0d22360a2888c847b4554a4e942907da00ac11e42199c7a3b8474d8f1104323bf272cc5232871374e0fe89349b33399c5798f0d0f36387c7558ed121521c8c38987390e9a374c2308d8e9b0f366c6c38d99059a3672001d067014e01140018d8d24623962053c4710aa2029c6d54e6f9cde3b641288f149c433fac7104121828a0482859d0b30c96175ca3c83632a9542ce35f864f06be0d9c9fc954aa15f099472641218d7e04848c686852521384e0908fa50245375e7098dd6a15b103c1f94ef5828a3bd2854cf3107523ae2318c2710c613cde79b949ca14b3fbc197817f004608fa846cf451db73b6c78382cd1c693fbe1cd91ee9d0352747408f37897649ea5a2c39b1e6d2b862368ba691ab23545708b4496734d8c7354ae1967225ec5704f2b88da2d2a6f1cde31e564cac74a4b9b9e8a46645cd833707123c225cdcfef04da23343bc884924b62e9c2358b9a895b3d146ff84ad233138ce09981391c654226013820102461a14195508786420814122505da0ba388a3cfce1f0f3e3aaa83dc5511ef9376e02480470086376a6c4c033006e00c46c44e21843e493c83d4dcd809237326ebcdd71c2204bc7104fef88e22a427a2c46d2a2d39a609681391cd13616019803500623612743c02528413a06a148fef040a0c74162486987f621a2732ce811d0e15a47324f3d8baa561a79bc685110d1f8e2b187e29d4b04bc9b683311d4937260228dc89ccf011473346f38d0649ec3794e138266384a379d00d09b90d7e35f86f306be193a771d22f02ad38e66d187c91d2d33e667c8f3d07f23d1267cc40507fe3cda000d0671c7233e40008d8c9cdf41b4771400199f2000473750839c32089483dc5650c9d41b612392f515e5419e20084091e793b8e12782531dc5410e1ff8b869ccf01240238e669b93011c0218dc89d4f1d8c10d4dc7849e094c7534d95808a371a6c8c04f04ae01fa6c5cd8b1b2a410c6c84ed19d9e10241fd91571da1417675f82cd1d452d1e0668141168d363e9a392111b1d416e238846d12793d2e2a885531e95371e0218dc681ff00cc07f4cd39f2e334a758cd931d6233746e850598b0e3e5272ec0832661375e09a8133025639726e9cdd71b8e005c6e94e4d80963932827ce9d1c8336bc45f8f3e9c7339046c38e331c7204e412984050001410e18383409b37361c6d78d8d1b361a9469e8d9ca0771d043a387350e624d1c23593749e1b03240638d92817f40ec6e880bf1b2535f60648d7c946311c42368a309afb031c0618d7c9c2f410c71945b58b6a385a439c8731e19412e4d987389e673c541d48f32a08f39a41d48e6ca0870ea471b4e13827204b470950418aa23d3a81dc0c5018235fa818c30323f1407678b85e19d7a0ea479a45d18ba21784229500988e211b45534e578266395a7c9c60301293e26028840d00fd3bfe76b8fdf1fd13bd635f92990de64a42754c1431d5139860278e609d530c640914dcd80863732741c405170d39864eb802d03fa3fa272bc1370256398270ac12d02763852729c5650b9e192c8d682f49c8f4d7c091488d81d2048a3dfd35f02411c963a1888c824f133409343cb8cc22702002c133266a1c943a380050f7e0f2a6a9c9b30e5d2e1e02280330e261d345c384ee99df354c6ba8cee9af305349ac4d758d7e1af43844d538d7e))) (q (q (ReplayFast.packedGroup 6 0x2bcc73381b91d5a08766eb8f251c6a10240198d9f0e461cbc2a893751bd506e67d692730542064c1bf82c7208206e204cc091002e1a3c7d692731802000438285cd0bb202640a2807f082652da04ccfad002e024434780010e0a02643529273054208740c89438843b3eb400b80010d1e1c14048809903ca1a9493d9273110e090c2ec85cd0542114c0c989828373375c57988d2813317642e681831af21142048c01701320244090c1cb264902460488a30815b0e843188d57056608746f840918d4a3eb400b8099014e49cc150870701221a6434786a100021afc1cf81cf073a059411e8523048602b40d9837f058e366c6f48f3926963d3a056d427077609143f140a78372527a04ccfad002e49cc15087070d321a9435080010d7e552c2e68099028a4c942778413138221cc113816306fe4232048c091015902667d680170002552c35086a50d32173404c90bf146102667d69273054235e40c289c1086d005e7d6927305421a6405380170882026477a92bf1772373a04cc44100021a84352868f0d321c1c05380170dee04847d69273054202649818447294251240d3879f044e11b476d8a0281331a9400086a10d1e1a6438380a7002e1bdc09084411f5a026405c80010d421a9434786990e0e029c00b86f70242110404c8fad24e60a841b09449087d16e62ea886e887f06a43188d891e1a375c23985b9087d18c61bb83a11aae0acca7e45b986fe475411e8243215a42ec39c846d0aa2363c6f5443f9b123c346eb8d951ffe1c8c3978eb086c306a493986bf087e455c318949d06c20dfc1d085b90566008c6f840999f5a49cc15084330d7e077c7d2829d091a08f4040842d013242b412181a906fe0b1c3188d891cce2bcc7868dd710d242ec71c94d11b3518c695f91948883005c053869908823bd4248d2bf1ad5110600086a10d4a1a3c34c8707014e005c37b812109224c0ca50844128923cf40d68fad24e60a8431882c7227634f46bb83a08c633eb493982a106fe4754867823d048634f419b8f1088831afc95f8441012606b41b0837f0b7309f41d081ff1aad124600086a10d4a1a3c34c8707014e005c37b81210355123605b81de8433112c012842d230104867d69273054235e4777949f038606fca2491551f4a0a741218dc90242067c17782271a5a442446a41218542112c0cd8f20802f029c7d6927305421a6434786a50002552c93d85d70432123400b930303c6048444390cf034e2ce200bcfad014e0004aa586a10d4a1a3c93982a10432123493d90ad234e3c3420984ef0252051444381e1048602e45798d991b9211cc70b80330e46403c82387390ea615446f180171e2512366bc819d234d0866aa585d90b9a11346bc9438814f3eb438386990d1e1a9435080010432123437b8491014e06a490d80ad0042432451840a78d4a0004350868f0d321c1c10c848d0dee12442918c010c620dfc52e94790c923bd42439343284e0bd41638fad034e0e049398dff146221a4a4e8d891bae082c1508f0d1f4a3f7c8cc8af31cce16e476780a70c4a2b82359d4a1146118c6246839d146112462918fad24e60a840f48d79293e067c14e84371382174c28c864d1fee12b2246c6990d420004aa585cd0e0e086429185d90a32121ca1389c1180220d47d6927305421a9435f8437033e0dfc43981e1146110de1778227211908667d6927305421c1c34c868f0d4a1a8460080010d7e086437b8437015a00940118021284e4d0c532949d091634847c98ef50afe087c7f582c711c23bfc69e44379f5a49cc15081ab03623bbca4f81bf22aa3e9414e824306fe09161638d3c84333eb493982a10e0e1a9400090951cb21a9438380012a961a84347869904320b1c93d90ad0b9a3eb493982a10d7e35e4a4f89c110e6079c05b802317fe46b43598e651c7a3d0425491f68433552c2e68fad24e60a8410c81ad036242248464219a4f60dfc8ea82450582087c7a28b9b0af62ffc10b8218800310dc5a28001185606340c4844a80032d1421b86a50d42300493980011c42064c28e82ef020215140b08668800310dc37c86f10dea1a8435286990e0e2d144e28fad218e49cc1508c010d7e38840c8851d0a8a00440af8f0d06fe4ccc6eb8d591b1251241138d2d1cde3cac76786311c6a411c83380011e3636c41c2804523f247dc24684911f1e34647e14d5986fe4ccc21f8809088a193c6ac85e49c4310dc3528fad218e49cc1508ddb8df250e26accfb5040e0b1417d8d2d1d5a38d48fc90469a5b0dfc76d4b459f5a10dc863927305421be435287071462059472c49c582de52b221bc6990d4a1a8437886f90d7e2d1421b8149185613bc8aa87ef112a039c4e28123243a4e648e181a1034a112a4e2d0031f5a30ac3f7814909de0f4c1fb92731a0210cc15089c5034606640d2851d1e1a0b841788ed715e6399c7568e691b621f2474942e181ce0b84110864f0056122a4e2d00318563eb493982a1089602a40ca81a1016e090c0ee8983a212433a3f7cd6b0346373a21bcb4524e61a6435086f90d7e10dc0a284ef08260f4c3f78873828a1a943508d7b1ca6391a3f7cfad24e60a8437c86f10d421a9434c8707168a1fbc4c1851d0a8a10dc0eb920f028a13bc1e98413138a527435f82271cde34b40d38d1726be048c7568f1b1db60bec7198d590092) (ReplayFast.packedGroup 6 0x3d0422f8de88dc33a841278eaa8dbf0e341c38afe8db742a47894693a05e40d46854631870e0e2c5c445b596b2167c5ad45af8bd217bc55c4577834e3c9a21fccc512c5000e7f583bb281e490c4d840018002000c930403ba1aa481a001c03b0006062c21f450d9f6a15dc2f24121829e13ba01dc0010242000c0c7803b082e13bc7d18f26889f142c9f641218076000c20b84ef0d4e4ccc7778dd71f5a49cc09080010b6a140c28691211afa16bc37e8631291a112c22785ff1fea503c67d8fa30b060ecc7fc8d851b9a3d9c7188f47052b11b423982948c63048451845af8cf216bc51845b582421512265d3bd0915048601d80030002074c0dd86a7082e137c9398fad053e1c7201dc00300760644939803b0002408c7a9403b8b6a132c33c800300021afc31881210b5e49cc01d81b30a06151201dc19306c6114c22584910c0220241bf866300761aaa318ca310b6b000400185b5032249b22dac5b5000600040e986790e02132c26f91a7082613bc0a78fa30e3916d633c80010006074c38085cd0a7e49cc7d6829f03ce197c36f81930db916be38187010a0649aa265c0031f5a431a186c3bb0915081e4388d7e824310ac2a240039f5a49cc14f8003024200042a2851d1ea502a619b87450ad9000e0008003260614fc7d6927302421afc14f8d25061a16bc353814f0d3e13bc68083f709961bf41cf839d0152068c7a941ff8c623d62054cf530152069c221827d040e07fc7f644cb8cf21afc0ee929325220c64923848b0766132c74e45af8002048489f800326060c3429f85af0dfa0e740548fad24e60a7c0008d250d7e16d434984431ea51a4e13e802b004e081c34945b59f5a49cc14f867900021aac331837f1e4d16be33c80011f5a49cc14f870103ba17342ec814509de104cac48f2689973d1c7ac8f0120b237ba186c6791af21bfc0ce94128007000409086db0cf23eb49398433053e1b843c6839f00061a9c34f90ff1d3a36bc75e82c710e21cbc3a2856d1c86090e0d28f26800704843c6839f03b607640008fad24e60a7c36d8f0d0866000c0a484ef1a020fdc8aa84171b9a090c74e8af31b5e3af473487c88007048437085210f1a0e741cf81db03b21bf433c80011f5a49cc14f86db18021afc0d4837f0cc61aac2da85af0006132c18640038006166a2d7c5ab22ae23042d789a28b6b00047d69273053e42b412182c71e1a3af42da8e9d1b5e37bc81d856c8f1b000493986791f5a0a7c36d84df0e02469c20984ef029e1c7638e8ebd07523c5a186cdd7061a3c02370c0010db6112c61581aa8db719e46bc91a70dfd1ace31d864b0c92268a318cf010b0e3d1a2bcc24b1e0111061258f028243048421fc001086f49cc7d6829f1e4d0f6619b93b486c3197c370424584be4572090c121034a0a6412242e18cbe08f61be878c843b56147ac4121946249cc7d6829f043a3eb493980010a7e19e4090930303b602dc3808025004617340d58523132e0df432f93f114b20cd46fe8f4517fe4c448044121843a49cc000853f0cf21afc11e81d9073e0e741228523034e0df432f86db21fe105c35384ef19460b846eb838102420c360238d891b5e3cfc78b8e9d04963912170cfdd1bee0c32122c0011ea508f693980010cf21c040ee85cd028a13bc20b84130af208f4291837d0cbe450411390ff063246645ff9585112108f60ee9199014e4e7c18c9438843b3bbc93c80010a7e0af40f3c5231ea507966d48de912a648ca090d1991bfa3d14306882f21aa406a053cde91dfa3cba001c5af00050266326832e80130114019871f0e261d0c3a68009261e0cdc6ce93691d21024675d8e891b2626cc3979354802f3ca41d48f0a8007446417a4001800249cc7d680170292000c80880e127ba54347099299243a374c49a91c30046065c0c59536800749cc7d68017054200040018181031a06e2001c0170002000c0ca81a1034634c2001c09124e630047d68017029201fc8aa8d0118561a6438386a50d1e1a840008099017202bc150838100fe0fdc35f839f073a070c05b8243004a008c010808115e60414163800308661fbca2493ad08960b840d28e6715e63c346d180a71cd238e485d94d11b3d029e7338af31d7e396c0978ea521761e6439780a51b15000e05381a50a4613c452e82f104163c3458c91991bfa09d414987810eea048473488cd0005048672d8eab1d123acc75c812f19e9029e0d78a6505be122c690864e813302449398fad002e052461586990d1e1a8415080010d7e02640f986b30fde51249d685b908961e34170913b034a470c1d040998132077a048d2731f5a005c0a48c2b0d1e0a8400087050b9a176404891a703461132048c0910172079404cc199032e3c82048c1e703e61aca00bc0171f5a02640908091032200040539273054206e68208eb681233eb400b8099014e024421986990e0e1a9434786a124e60a8460080010d7e06e4890824503661474756823d1d0e43049a183a11e1a087435f9051063a03bc852423d800249cc7d682a10d421a3c35287070d32005c0488099014e06e489086bf180209147568f0d08663fbc11e8243215a08765798e67043909160c9836306fe112c78a92bf08260f6407782190cd106e63528fad002e0264053927305423c3404884330e0e1a84000839f039e0e7411e8243215a)) (q (ReplayFast.packedGroup 6 0x497a06bc0030326002400180918122069c6d740919d7a127474e8e75025a037c086847103e10026001819f0d321a9400186d709da13ac0d281a703263c3421a80090a82057c08c84b9023a13044a3949d210e0244026839d03aa035c16e807e82bf000c0d38f0d034a1a9427684eb1bae057c7ff8e1f1cb611cc5c3415f893a000c0d28193001210d42a086d703c20e741bf82c702be47dc2a88e3e82bf154473940ad81be4bf2004c4350d7e000c0d38f0d0326069434c86a50dae13b433e8009097212fc260831f26be4914048d4610a4610cc36d85510f363aac70f8c89026a0242004c4350006069c78681a50d4a13b4275849d001212ec37c8473105e385c0569047058e47da056cdd71c2e411c0af8b86801310d400181a71e1a064c0d286990d4a1b5c276867d09d600240f2949d08e6079c123815f06ee02b20f3cdd703ce15447398b871c7d079621a80030dae1a9434c81a5034e064c0048dd70d7e3c34276867d09d612dc1af837f058e3fac6c2940103ca12b47ff8ece895b15443cf4491896e014422483a08013375c78684ed0cfa13aca308f370e0a148c8d386f3216e40344178473047a411c70b8af3001111269f98c9e886b2b5c00144298d061afc0a2831fa5220c7c08f43ef913230d452543eb818e38720e1c1c31a710f960998cd2874b0e3c500405b8276016a1b3c5ed08690d8e3428fee85e704cc70a42df91ba347a11ec2551ba506e629f844883431834a16418b8cca46220aec0c50f91026632b8fe680230e2440f400381323d4c00181971aea1a646908eb7112a0b7c25e904080070044001819b037100467a98003033600446ed87088023000c008870703360dec179409d890219f49e990610a22346c289809d0bba1b0427586a10d321c24077883519c63a049bf95268007000c0088a30800719f424e84910ba2112c0ae948d21ca539430084bf0e124a741bf8003031505fe961954882bb3d4c11e85d124d6124427680110d321c240d0815d097e4b84aa4415d802205fc0d0823d0e121a6427686a103e602f49a8926b092210cc33e815d0e0a0d7c25b870282bb08f438481a1002205fc1bb869909da1a840f980750ba2124425d84bd293a45747dd815c834308f4384869909da1a84008817f03e6018c22585d109d60864248867d06fe06841b181e50bfe19a492484851fd50d8e0088699047a1c24248837f034213b4350817f03e601d42e8867d096a12ec25e8feb11c2527476b815c84e70e241c28a0e847b13b4008817f03e602f49a8844b0ba213ac10c926b092210cc33e82bd0d0e197c300837d0a921a842298429281e08f4a94900d0e0505fe2e884eb043249ac248801104e606ac7a9867d0d321c24077817f06c60d9c25e954a84e719f4008865f0c02114c1bd88c70355062e772818b04e63c5a11ec4ed04790c762f5891085e70e94a1c423d809a552425c8ce283431afc276954909722382008c01101331a947a940119ea602640d08099260608f404c819b0022077c90784c10d423adc74d8e330dfd08f604c81a10132066c00886a1047a3a6c25f8dd70976483c37f423d83b650e20f3ce1f170e396a0aecf111c7a3b841668d3c81330bcc008815d047a079c04c8197047a3adc3848541208108f633e823d01320ee418e423d8da6026433e8d210d7a08f21dcc63b1d1d0c7635e82e085e7026422585d11ea6104c86b86a10d32225417682df28a642dc4a342e98a8241fa162c683292d026604c8f5283e342d4438409987ca05343508099009607140e181bd019a07c4341927b0e0a02dc9358025284e13ac68883ef048e21a471e8475058907c61f28099019a07a438494530daa22e427581f109590b16738826982562e1a0f8c219016d02661f28d750d421a64008809903e201340e0811d098612e408c899b0c9e09a493d8705210e49ac053919884d31c24a2986d5117213ac17482c51a22081413441f1893a202423582f281330f9424e81c7037e026438486830dee0a741bf82c71c7a47dc73841e5a81e23b424184dc81330f9415e86d500220f940a686a1038e06fc6ba869909d61a3c45c945303e202641dc88ab03ca014425b8d010d66193c8418269063a0e8a1dcd17126b6137204cc4eb089649ac22983b9281e4dcc6f6932d07de026426e43e5802206aa179cda91ce238f41798de8802300447a942f3921620b20dbc1cb2039062e73a91f71c85004600881b7039e50e2008c185031619f434c818f0d42035c3c684ed09d650e46ba81cb03a6483c00884b722e20f920afd06d1cdd00460e5836303a64ba426e8851002201fc327815f07d60bcc1cf831d05661c2413491251c310bce6ef8feb05e609a23c6c18f09da1a8427594391aea072c0e980d70896214425b843303a61e32428d2e909ba01fc1db815e906b1b0c8da415f80ce057c0b08011005a193c102820104d1026604c83a285bb09a416e82e8905f375c7ff8ebb1cb6387c8218eb2901336a47388de91c7a4dd485a882c8fdf2324298852b16291e7e7898e731eaa38fc79d82531d051e366d48f4f1bd234bc7a047038e063d3c6f484671e810f966f48e3d1ce23d3c7a08cf907c91bfe6f48f4108be1bfa38ec08b11091c0e6f48e3d246636ac6c68dad1b4a0ffc1f246ff9e2237a471e8f5100864844019904a8dfb031c42841e583ca) (ReplayFast.packedGroup 6 0x3de4763854f1ef917467bc85531d8d14f62e885510a791746769854d1da916fe1288dc08a7b154c7cd44eb9f4644da1dcd04d25ad0b762708e0483cb1fe44d241718a863df204ec52b08fa16fa004c67d001219240f2817125d2027429e851f0ba105c60f28009013a147c471409d801213ac86b82dd03ca0ee4383817100060df4350837b0d8e192433e855f0c8e18ec8418d7325c602745f742dd83ca1b5c00482991a49079600481e50006177416e853d0ba2147425a45d1916a238a0f2c2990012348400484eb21ae079225ed09b2701124606e8ee2853b2f745908c4d27962eb204ec387000617445ba8615159d002614c809d06f60274004800309220a7425e86a514a231242a0839d02362c846118bad0a520e2436d819f1f1512f61748a50892319f4240853b29621a64859429d813a002433e800309be12f435284910a820e7414e811b24f6181434186db03d21b5463a8843238d1b5640087f118851a0e3418c7516522ec463991c70712212480a8fd3159d1a0e2948c4316362e9461e91c70712212480a8fd3157512f604e800900060ba4248c42914d2296c52391c921e910a652d8529148d0ba61ce94ae813b0ba4004809d0e0e000ca968c230e0e31242948a510a823d5a174c009013a1c1ca968009013a1afc32f800305d210a425e82a31456296c248838513fd124652389ff2922428c60544298e0e296c36a8a4685d31c1c33e854105d25544a5780d70b9a18141c0842909222ca45d8831718e512461be868309220ab41538b428d07167434186d58a523d5a341cb1b174a2d947018c3c892311f47fd905f066a473c248949116362e943ca8c3c89231aec3fa87fb213651bc6058833166219d457d442997d22f545e98b03171e52443fb90150da902760018683013a1bfc528409d801219f4240853b05ba1764a5492c90d3202748af84290326124426e46ff8d061c0c8e3884100061bfc52d4703800629a237fd0772922291a341c00900061a0c62a8bdd16420e144678b6d0dde2b045d6909710311a0e004868306fe0b7e0b282de8d07002400186828dab3f4c55146838d061bbc36a46f397d22ca48758bb08dab1b546218bd515762e9432a94588ddf0e7c07d46d58a821b5432a91c710922104426901520ee1c6ca488be9159e2ca4a2c83850c32481c1d78bb1015e07a4a4746d597ea2ccc63a8385292214a43fd8f3121360e7c8758bbe8d071a0c8e3884120ee3e9c36a949117aa2c6c9918b648dab2fa45ba932316511a0e5fa8b3318ea310c5c1862ba646428ca4844ed870e0e344f744ad8cda55321d2c6710f1d0d6635b866d228e422a102c65d225d00fe31583870a563554abb885309ea1c5401f416d870a302a0b4c47d1faa524207dc11d20050026001800902d20d441bd83770e1203ec0bc816d0969079e2348c2282db14f47ab41698012000c0b4870928a61b5c27694e114d628ac1c38a39141627ac2568a4682d3002433e800306b21af432f83a50902538428f915f0dba45242e685d3293622d416e85170a4a12ec0a8816902da0f0c0168ce3040a28642cd87a114d6079c4c388531f9e463c6ff43a586fa000c25b83a50d05130e1c395a1083b3f446aa43a580060df425b800309862fa46078acf16ea30cc1d2841c8987000c2e8441d870e107225bcc1d08d231121acc4b5096e120433e81650a7a40fc8308ad506fd002633e800309861a6438494530dae0dec27694e1001246dc8af852502a20a8c5358a2b070e2dfc1ac909b10b641c458d44ed800613b4363cc570d0754845ee8ac116da0e1cad0909b10b641c461144ed800613b400185d117d22b3c5ba83870c2b568484d885b18660e9483845d18a561744abb83872922355455d95a316c917465ea94910ff217b44d244ed97ee31dc56e8b8508fa13b43d1947689db197426f87df09262cd41e2951b115631f2261c003227e130c1bb929d01f703ec5348a5114d6296c276838d13fd03ee08d85d101f6315c6248ac116da2eb42fc86570ce20e2c8d940fb8236185408d91c7108241dc7d880fb074a55e45d840fb8caa11f407d94910ce22e9230ac65515ba2e145e0833720d62cd22e8cc8518aa31d45c18bbf0a230e2c37744c3a27e000c26194eb001246dc292815114d229ac7e38a2a898744fc00184b7898612da276c52b0ba1130e2618c57184654845ee8c49084218acabb84f48987144430a84c3070e2fa2261c4c3070e11f42768bd48c2b144432a868317d230cc1d291c70c2a24e4427468389861742288c51118ed17b61c3838d1605174636388531aa91446261847d188a13b696691c6898714ac2948c44874b0e9463b44b7990a31545fa8c752a3e11f4abb8fe3188501b62fa806c896b28e42348a46895b14c420e44358416492220ec6150bf609c4950841d213618a488d442d8bf224521d2c531186502c69ba923701610e5621680b686bf11c418fc46d18090b7624091a083c317ac81c8cde8013120421591a080070a6400180090b9e19242ee92bf03c21b5c38481f10a7646820f8d5890a45079e1d2839513dd079629185dd0b9e56220f0cd250013000c0cf800882bf0fec3aa411987f63e5206bc54122dd02461da83f907d1002600486a11d7a002404884bf0d42497a048c0030326000c00486a101210026001819f00123af400480d7097e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1efe00287be932b001478e4095800a0252447c005111d1256002849481db00140764987800a491a4a3c005128d25fe0028ca092f300148914967800a457a4b2c0052a912526002939291cb0014a7948e3800a239246ac005267503be00280ee919700149af42d9800a0b62175c00505d51c9600291d28d67001496146ab800a4a5a221c0050885194e002920081cf001407344c5800a13122f2c0050bc9193e002864e8c97284c1528a028c93409cab64647876a0fa221ac59d086919061c58a6e804b0094015842f1079112622494788c77330c74645df97a2259c4b2897b1629177620890a68baf185c46a44bd8c2e12f22e7c617130d113e227907c8b7f193422441c38c1a070a25bc51b096d159631e90b68ac7010c6e2429588ea0a522b0c0331c89157e01a85be89d3196456343db8cfe25e2130c5331fe1088e1fe84e883870e1480d408f8cb2232a002c223011e00240e180691dde0012047c1c300a20134002808f16d609841ed81951ad235846608653195d0f6e130808f078a070c2ee85cf08aa0f6a130c005033e070c034826119fa33cc68b43db809a01445e183da84c300140cf81990c96070c03385650abe0884032804d011e3fb417d8d451956324465d41c38386088e14c8d168387088c0048005029a19042eb819b033e06140cb88e31f5a07cc0e182610e0a30a46b842618c82191c1304223800a065c1118561000a067c04783c51ad6437c2af819b1ad235cc6498caf25c610ec2478c068ac32b6c1114261838a07043594223800a067c69040058532001468b40f39f5a49d2002c2991a420694111808f078a19042ee86490b9e18ec07986ab0dae064c2b0808f078a17742e780f3000a190431d82230d56098400480012b12023c2af89950a7e294451c83c914bd158628c81f084c303cc320863b04462b5c35540f3800a09840c980f284c3157c2b0826081e7088c00286a10bbe15842b180092ab603cc0478ced19fe32d46688d35049e1c9414545df800a1a8469242238326088a1f5c0090241088e00286a704461a942b085630012556c62981a707d63764678808f006e33b465a8cd1192e04cc72243eb800a1a9469240059f6e00140c992f6800b001497b40f39bb22732002c0f31a2e06940028fb681e7177c56d8cfc800b177c67e81a727aa2b6c2ef80f3011e25245c3897f000a2e6c1f54005811e10ec5c38bb9011e0f146568ccd194e00122efd2f70bbe35bc67485031f6e265604783c50bba173c5c7497fa626322a2efcd6f1f6e33a404783c50bba177c32585cf0dae1c240f886f90a7e2bc41ba837f068a09ca4a4c0c919ad0f6e1ed808f0abe25244bf83c9132921f60ef887c96d72dac04740f3971203cc6724bb98802023a5cdc08f078a33825c7c6d703e1098613090f2971304f409d8cd8970f4e5468946df8dbe2c3c1c28bca899f133c26388e496ff133c8664895943254c451545798af23c5a196c89506590cc6198875296d70fe42018d5e96b7000c0004b438d160cba52cc1d9203926c6064936c8527185c149444184a61102179d2170a9a26c2098c2f30261210e6ff838706bd117622e84611c0111462a68eb48263395c42181311c21043e06d810e87cb0f947cb8b42872b40341ca845100ee0ef24f7c033006a38b2428c8510a9a29644f74af38d162bca1cac39508a12d0e5a18ec0968b118422e8de6968704d409c8e24968316ac1e54b31808a010c6e54af3823a48248144a799d16154c74f4175870e05d252cce49059a3ba2527cf7b094e39f2518cef71bc1283e7a291ba80e701d40394a01981e11a461949ef8a9a3d6a251c3891761127e24f84a2861719d4309830a93db422c3d049cf871a24d47d994c0938319cc65f47ffa2d21ffa4d9c9b317f611c461649b388da47c24d8c5531d9112f61c984bd1815268e234951c91b311fc29388d893371adc30b826d1f7d0f4e33085b107a5128625084a91cf1261e1c694c12026409244ec5590c262272185c22f07120a9419b830a93070e2479849398bf2517a22bc66108ad24d61c683ae921717bc136828691df09c413a8a7886b315641ac48e1870e299a229d2af0142106c22948d584ea0e4c91548d384ea0e149c348cf82864a4a0bac38d02e923267bb8f75094a39da463cfa7070a51bca76445b88b64e1a414c8292819163633b822f071242642c648ab866e4ee244cc3c5079522569fd833287330e645dd86ff193a273a448cf29091e38da443c6c90bf22ae2442c65711dd21ce33d8661255521be19b82a507125062434c677055a20ca428cb411eb9213e28d93d890870bcc72b8e24840b04ac9208205288d20d666f91c714a109ce13989ef070627b204fc27b013d113e4e3851681e303c4227421f84be087a400c55320b916064008ec4896b28c425a445788ae1602417cc9d13250ca6194867f25b238a431f86ae903f3c3c796481999de110a404c6910d36050c9a240e5a87a039497748019ed60ea47ad4303860624ca3f8c08b010a36023e4cdf3246636ca3cfcdb7246637d23cdcf4f1e92153c75b44b78c0252321afc35f096d1e3e33192a28ca7123c27442598caa194c32b8b6a84070964101478d868a470c7fc910a8e07155c32c8fc28dff197c96146dba0ca1b568fc91fe8d8f1aec52746998c1220aa341c2b3068a470c33f94fc8c2b) (ReplayFast.packedGroup 6 0x73c6d792651d7a091c0eb8e750c724da20dbd2651d7a073c6d7802f027206dc19a81d50396296473a41d589a23c9c0d28e43048e15842048f3f1eb20f5c2d6900c836f499c0db8e9d1e8e00bc19a824703d2073c6d782691bde0fec9b481d51ce909a609c83fb0ac5073e2bb8f52836f3d4c0db8f470322499c6d781cf1eae074c13441cf9cea12a413481cf1bde119c9a387390ea23d7c0c68e4284d307a42f0802e836f00bc19a9265036d099e52c8f5683ab075480e421da4e604460048f26805f01e403a807d1e2e25ac12f82671e023d649328ebd005e04441348f47063610cc7a984471e7e08741da83cd0f721f1499493030d590c6e133811104be3b9403a807d00f225ac7808f53048e064474e831b0266068c721431b819200d402387130e6a4cac38b42699e2e01f49328ebd0aa2154c7ab8f4d09760482088c4091eb100be78b92651d7a099c7ac8daf005e04447ab81d903a639d474e81cb081610141ff831a8397091c9b441119e2e499475e82671eb2153c7a68111080a0ffc79f8f47076e099c12f807d0d3e4dca088c2471e2e01d403e807912d63c04023825f1dca00d49328ebd1b5e03142a78f4d005e04441c0900f0e3e1d1c3ae872d1ea60fac74e81cb031a39d41348e4287d736bc042930d1e4e069472180dd0ada4a9c0ab41118f963af2017d2651d7a36bc12f8ee5006a01d403e807912d63c040fa8267048e3cd40178def022207fc73a4111848e01d403e807912d6099c12f8ee51e0207d401a92651d7a36bc79a802f1bde03147ac812d06120fac7a6931b0ea604442c584a51d3a07447ab43eb80fa0fac79347cb8266390c2c1d0211e4d07fe0eb925e805f031478080471eb2020c146932f0e721db494a823305f60c242c181ff1cea00bc7a6813b2a291e3625c82ea8efb498c75e4717a43637ba387c5771b5d1b7e24e9156862709441268ee51e020c4c88c4639880e0fec200831b9e9a3d1c79f84bb22ad0c46694813b027204b40998f4d1e2e39d472191a301c24f7418d83110c7212e432746d58aa639520d0c26d03411a663318c9913760e0440e443f92ee240c4b48921087e2582137c26f1b86123c70246358012507a309d0a70a25162e06f83090215158e04185358062158a28bc613045e162a27ec25713f911de8818a6e86ab17e4896877d050509160268ef284230844330857f28b60b64122403b870a00ec0b6434386ce2ff217ac67d12cd0a560d282f483870d5427e41098bde1de43fe8af081633c9c90290231bf202c46dc41038686040c15481c30dbe0dec25a86091366453c21184250b921a6423f852f0cde40bc42a87e906a241e40848177096624fc4a18b09172a037c38b822d2a89042683c86091366453c21185c92aaa14bc337902f10a61fcc42a87e910ae1ff480a8049126e2fe45838b93154e419441887170212513c12682948687040c50082a9906e147c2ea88b88387040c36f89b306a2255465b8c0f0cde14d437588530fe621543f4847f09ee555427a8c09084a3f6c832817703da037c1fd815708ee1f2c3ae415385560aa4aa241038686054c46d86df1366302408182c70cde303c557853504e21bac42a88530fbe1fa47e790dd17f5040e4d98c0908f6236c1be86df0d7a147c92b88af0ba6304c55785570cb23f0c5cc81030386149428a81651471070e55789b308f619bc60986590c6a0a8c2ab8fc317321bac4298fcf1046054428b85150c861e345c4415386861b7c4d9866f205e215c429885b0ef23f3c38d8aff02a6250c5fe8aa882a726cc23d859d0cde1b7c817885b0e36214c7e788550fd2215c3bc88db058e14bc2708177095e0f7c5fe8aad136619bc297902f10aa1fa483284e110a61fcc3ef8857202a2aacab1869d02aa054c40d84231fb61b5423a81eb1572449453883c511a6070c03780b30fda08b43878738955b167428f9257115e173455c939d0b3e2ab257fc9b30cde1b7c81788530fe621543f488570ffa0d0c46d837d0d6e341c554847b0a5e419408388310a3e22bc3418ab91522155c32c95609063341c4d98aab103616eca068a708dab21543f4852f0cde419423d87df10a61adc2ab865910620ab436a48db8dbe26cc3378aff16ba40bc42b87fd11b6341c54048db95fe26cc36f8b5d0cde40bc42d871b10a63f3c42b877911b62a045fec27109e6208c46683ab075e093c204813902b92fee24b862706ad2bfe36f89b314ce19bc2be8b0886871b7c4d98aff0c2e19bc29793af10ae1de480a8a9917920dac1a1890a903b054434e46df8dca0e2c1c686df06f627c483c8af48fff11f429587fe8c5318a440e4bc3909a1c6c42487790506319c1d54bbba15613d224bc52708fe419427091f9092d2e462f5892e94032804238846d17f905d65c8817493fb44644fe4bb996b20d9c5be4af1919a082c0c5417582ea2bc25cdc38d13b52e3e1c19454971319fc3318a6f0d052e1e31f832a96d745c41084afd87c60982578cafd07062c12120c02b04812b6e4bd804311a5293ea20819323a923262d59158811f085c04744cf8d7a17f422b44a1919212845274005800a133a467c005119d20660028818901300144044ad7800a35923c7c0050f1d2b1e00292ee81cb001407246ff800a1bfa0bfc00502fd29be00293448a1b001428642e1800a0b824e6c0051b79)) (q (ReplayFast.packedGroup 6 0x25a4256893c85db014402684d512c6554c429905b1f9e1484300938b1172237c44d95a112410a7e298806300ce0a8414f42e3933a13844c5429f80a2012c134c2691e850a562948fe2851717fc1e5427788ba3822134c45f1bd5099e2a68f4e84ab0e0c95342438aa21142120d0970d9508b611694690f2908ce33189d70c9d08c62718712845b19d487e8517102216f4414422b852a0bc203dc07b036100be01783a2843b15cc32742058f4a215c90a41ff8bde09c422984f283f30c944e693dc836306b40d881f781a207ca0fac8810db9077e136810883bb18241c383432565073e1368bc283971b940dbc709029f0a64005411181d2460a083c57511822b5a07ec0e102464e943c640af912e03f2054c06300ce0a7c005405b80123eb2005cf530efa3c9c005886d1d39002e793805b0b0602bc6d7808502a2154c7a6800b0622390c06e81071cea02a408883f7209e4da4397872b0ea21d5c08581b702ad04462a98f4d02220482054cf171c86041c73a80af1c821cbc054875103a9041e72180af02a2154c7a681e9001634a40a2814f1e2e072c08381510aa63d3420b840f1eb23d1c8278fa90e5d053e0a286950d3e11dc4b284b9130d02be6d781510aa63d340f4800b1a52104c0578e75028a053c0e5c4ef001206a2057c0df0aa63d3420983c5020e02bc0058311022249cc0908c2b1e2e390c1d481cb039e042c0fa82fb1e0202a49aa843329360f544de8240815302a439741cf81be02143a7872d0e861d649aa81590a4e08120e5c0df010a043491a91f70e9e11f432e872d0eb2124c9868157299e1f72088c55302223d32057cf53048602ba0a7c14927ba468c0709011200a12e43c740afa4be390c06e93350e821d5c7a9814f015e021438740af801602ba0dbc33b07063c5c79a83130d4e3d620a7c5531e9a127425f923b1ce9041e0628daf0016030448e8dee815f48fc0ac40ada51e4842005c00b1e9a49942a98ebc8017499475e80ad1cea04b40058def0aa23d4c7ab81d103b63a7479a80df015e1d3c08581cf1b5e02147938383034a35040a7875a815f3d4c05781a3015e1cb40058def24ca3af42a88f5703b63cd40e88d29209e0ea40db40af8eb21d0c39680ad1cea002c6f792651d7a15447ab81d11d3a037c26f8e43266a15b432e81cf1b5e021447f88bf225e0562056c00b1bde49940ff8ebc80b7069c7a9400b8016016a017c2fb073e072c0ea400b8b06002c04592651d7a390c06e80ad1cea00bc3a088a70eae3d5c0ab81d920a500be0568e751c86499475e81330016511c163802f03b2497a017d265005e3cd480e828d02863c0418c834e815b390c06e92651d7a04cc005808b0182053c39c875b0166055c0ac80ad0e9e1d0c99a862b288d02b600582750c3205440579265020e07741c080dd1d7a04cc019808b0182010c05681d5055a0f642b6874703be406c706878083bf1274115822d201e1c441fb83e107660fb47a3414fa4ca3af472181330e8a1d4499a9447015a075427082c7066e127417d8f4d1e2e051e0a78d5d09dd002e0a892651d7a02bc6938d2311ea1ce439b87450ea21d64005822903ee39d40ee812d015a07541c08677028e390c99a94470f261c720a3c1471e2e499475e88f50e6e002c793821d1c623b940fb8e750e721d440ea8301015a19dc0a880af03ba0e040ef852501be04b43ac808b0182010c38e8157066e11fc0fc421d85da4cb20fcc49d0eca00d413b872306ae138c3d18f4d0fd230ac25583f91e7d051e9328ebd11ea1ce43a881f71cea075417d814705ca3c9a0fbc5830016499475e88f50e721d147218133288e0b1c0fb901d02864d3a0fbd2651d7a23d472181330e721d14a2382c7001600bc19182f91e2e0a2c772900b137a3f7a0fac30703a9002e9328ebd011623d40058f0103ee3b9439c876d049207d411986750b0607e20a3c147005e0d3a0fcc7370eb21ce43a292651d7a349c6918e430266037499a94470516055c0ac847d2a9e0e0ca1241f7a4ca3af447a87370eb21ce43a2808b041607dc721813301ba4cd4a238157054e197419b838307561e2416841f783ee0bb479341f785f6404473a83071e2e051c41f400b9e02499475e88f50e721db43a888fb1dca075473a821d03ee002c06e82311c8607e42bc421da4ca3af447a87390ea2075473a876d11f63b9409981391c863c5c0fcc2e7202107de9328ebd11ea1cdc3ac808b0e721db478088fb1dca05640ab875103aa39d4396874502a202bc0fb838103c6149480e83a91e4e0d4c17190111c864cd4a23847d0cba3d4c16881a70f0e36bc83b908f10e107de9328ebd11ea1ce43a881d51cea1db478088fb1dca3cd410e8579114207dc0fc8f2724ca3af447a87370eb21cb404581571ea60d5c0d387a51b5e1de44389533261908760a18315100a3c9a0eac12d2425072e3a787590a8613c438e41b791163c5a017c02f00b73a744368f26805f087401783351e9a016c73a92651d7a153c133405b805e3d3409e81b70866091c02292651d7a016c39688711b5e07543a981cb1ea5075601780df066a24cc18386b11e01016e01792651d7a037c022813d048e1d3c02d830312663d5c79a830703b63c046f7825b04aa03047ac8ee5081600d438f41cb888e26c479f41b7a4ca06dc9388f56836f072c0db8f528397) (ReplayFast.packedGroup 6 0x505c47e87b50fee1fd410a840b0fae1f7c21e8589018e1c7c39680a3010e1874a7340f98bfe160c2de84e9115a22c43158adf06f60f2423e85f3083e196c2b385570d7203e421e87d50fa61f7c83b890109263eac1658525125a127c3358acd09a63dcc6da819d0a9e3b0a07cc8ad1162021410a83510cb6102406380a30e5e1cac3918757067e03e42c487e50f220b4c15581568c570f242f9841f0cb61b2480c8849108e432c3eb87df237a10f42c48215010a102406390c28bff160c2f0c21709d116f62de8583161e436c5584099867e03e404c45bd88e2160c2de85e118b21f6c56145e18b7a159c27885bf8aee16522decc1d08fa203c2a68cb28b1311f41e48901026e124a2c1cb5f08d22da227dc47d04e20a9c1ae87a70ff213ea2bbc4ab0aee160c33183790b1616b4590838d0b7a418c5609521175a19c42c445bd82c6162a2d6c58b0b0615dca498c568b53194c345847928a20b8a2c5c57714a1160e2bb858318ae29445b694c32af64c7c5d64589a2e63f0425e458386f61c1cab4457988e24e2c25e428f87020a3a2bbc37b0cbe11c48b984bc8aeb2c042368b028ac311ec2ac86731dbd14e631b92e48a6f1af43c7943b239514ce345878e8a2f14e463b852718d513960818c1c820b039c08244df8a4207fa26ac10910ad134636281b6897b2fe42368c08895b0ddc1dc404f8c12013a1b0c70706c112ae624846d18411296383814e88ef189c31092ac88df082c466445d8012114e0a287be88a30a9c25e444f855a0d5a119c0e72915006600c82328893006434c443f80321122012c0190049101600c844e87d700642df43e38032320a1f0c019111d004e00c801287b3006456a43d7803234421e0c01919a905ce00c81728773006465e43b7803232c21dac01919490ece00c8c9886a70064484434f8032313a1a1c01917e50c9600c866886370064532431380322972188c01913a50c1e00c89ca860300644e342ff803224a2178c019137d0bb600c908485c700644dd42dd803226da150c01913510a7e00c83c084ef00644c9426f80322622122c01912e9090e00c897083df006441e402d803200b203fc01900fd07ae40c853c82d315442a98f86815307ac05491f702d107ae36a8e2682d3154c73140a99caa47dc742401d8cee0072034c5c91775019e27281eb0aa901961c2838315ed018e1218eb8809b14bc372955313d9012e30081fe80830a84770401f8cf6166200cc0190151006e136889c8033006436287090096006c29f88b48037006400d8879111217ac43f891110f5006e02586f90d020064362806500ce15040b4801f05f60d3ca49801b087d007e02580190df215040b4869b0de21a04031804d00d2007c4b9890312d225bc4b185eb200620bc39285590ce611fc46f88851241007e02580190df215040b4869b0de2007c340804d0082270c4cc890f1722400c32b88f080830cd4031804d00d201044829003105e1c944738923276a230a020c3e30ce60104862954104c21fdc3fc84e509c6204c425858921f211b4237824d10ca16a20b4ce2b02d2244c4828903120e11fc7f941699c561b14340801b12e625a44b789630cea007446f9493087d007692d8657054a236200dc01d003e006c13b401f88da26aa00ec46d1385006e1f1867708da0b8c130401982d21c1c0f7804b0a4a275400f801d0032006c973846912aa1484300938b117223e449888a92b420e1cab741ef8e0e11b44be905b0a42180445c892103fe226a0b4c9d108da25da028c20d17a5013e99088251a0d012e028887900a20a7c4bb804f02d2012c490885f0082006c00c801d003e22f44bd92e68097006c025839d02c647540f7416990be010412288bd12e600244a0897b12410146027829f00a201340b488b304de14b416e84d5132252944d942dd8a5a22cc02082ed00022d6c46e8941135a2184462897b124909be027816908da0194028804b00d226ac46e84ef05c638120b4c529053e0144025826f1c0a11b44e886a11316195448a891f02d2179c44c89b484df013c1378051009a137c26a827788da2672137c46d08fe127434095410fea1fa44e183e30ce60b8c255404f853e0c4c1378277009e0ee4299849d00ca0144025806909de0b744c7404f853e0c4c178829f04de09dc189804f1f222672027c26f053e0c4c13b853700a2013c0268245209a1a8433e86a527424ba423c864d1f8a0cbc338866d121d09de189898d13b209dca489563133e19f43fc867125d22694180891684ef55544ec426f853e0bfc4d6831300a2012c4c6826f04ed0bfe17f829f06260144025827713021474234894485ff0a7c189806500a2012c034865504ee09bc4d7853105fe264427782dc85ff0144027804d048a19f435086a525d24e8418384790c9a269c5a183590622241c78282ff1ec109be00f80690a3a0f54830826f0a6214b44d0426f80d20194277805100960134702826f09c206640c6887c862725dc4be897312c219541898a550a56258c83089688627182432a905714aa210468189631f6219ac338907525d2240c180c38119390a7e14f83008623013c025858708be3772183c05100963e6422f8e0a86030c04383897c86031c1c178c46d13a90bb64ce88dd13550a7e14f89730c120bb432f896100a2013c3508c0100124e84830917312de))) (q (q (ReplayFast.packedGroup 6 0x101c24e80ad04b60c8c69b83191a560c9c1908c870aba156c2ac85570a66193c8088573195233dc166821b0ec21f141f48d3f0752256406a8cda825702b418c8d2b064e0c8417d8021190e15742ab812b0c9e1e3c2b9901119ee32a4166821b0ec61e5c1a0412b864e0c84643863d0256025c69f84110b1d04ae1938c870192030c66d8c9b037a2652094cc8d245a326a04bc0291a860ff402480ad063234ac010855d0aae025c69d8f8d188e33dc808803519521c7c1668ea6812f00a46a183fd00920bec010855b0aae00dc98b80610f321eb41e7848f0682025c65440ad863234ac1278cf71a2a0c840148d4303fa096c41d8221027e16c403f805581aa154c66d402980aa00a40948d05063234ac8e580ad04a6093c31e8d4d19ee402c0fe8f8d0ae22d0482a41298052092c1268d2b01a31a9c6a6402980aa32a4019814505f600842ae855901a2341402382350ebe04a466d812b0052326c060871307ee13ba014c12b0252336c17d855d0ab2034468282350ebe1dac0238055195200cc2ad9341199203743868085191a00a40eb805680534d0466d8ca9006600849fa8029035a4cdc69d80c908021c4a095c2fb0aba15640688d05046a1dc43e7855b025504a617d855d0ab2034468282350ee21f3c2ad81290257127425f84c11a964d4c69f412985f615742ac80d11a0a08d43b5804700aa32a4019855b18f2332406e870d0102022c9458c9a81a3034466d812918f233240a2855b0ab2345406a82571a022d1c69f8119193504a60688cdb00aa32a401980210ab6156424e811d098234fc02481291a760fe41f487c50e2602f4a4f412988263454088c25704dd03f62608d3f0092008402e83ff26c903461918d37063202d61d48d2a815b321c1258253049e34146a68cf706420c9c10e405fa482332202ec55b0ab212742608d3f07fe0fa202ac05501d2336a02ac0551a56321c1d48d3703f2076402bc5511a95015618a8319243a4042010c55d0ab201740108cdb026604e40968ca91a5632e402a82fb063240446828767051101560108cdb025a32e40998ca9027234ac09d8d430252321c07e4021816a00840298cb9025606046544053836a0442010c0b500ae017c2ad8cc9004234ac09e8135025e350c6548cb91392468c8668d4b037a12742608c9b1a7e119c0564021999203a4654812b197204dc6a180dd00aa014c02e855d0ab60aac64680d105aa20543af870b0116326c0de82370042341216ac6a71a9a017c02e85590aae1692155ccc901d232a409b8d430d4e353406e805500a6017c02e855d0ab615642ab80850e1a205c2d242898aba155c15540b5816a350c09b828885570b1c17382aa816b02d465c812b05110b4e04282d1832a3232165c18119910aae10d8cf6816b0bec02b805d0aba156405a81b5037e06f46648d371936022c1558d05046a1cf499742ab863234ac09a8289995203a60cc8d46816b0bec02a805300ba15742ad85590512326c05a80d901d203846648ca9011604d43868d2b0ed60c6411a8d04816b0bec02f805d0252321c2ae855b0ab24b4c9439005093a12e469f878f07d21f343b7823501690a2602f805d0252321c2ad8559019a1b649699287200a127425c8d3f0f1e0fa43e6876f004202d668283191a56404409a8ca8804315742ac823505f602d401090bc846f0c64946864481ef1c1c15e836116b63e72058c5c90211028e15a8448808319f495e40038006021c0db8041036e02c42fa80030146021c2ab8d83160a18341368bd900731ae401c40b180062a940438d8309a22b7a020c5210c0222e45fb400380062a341388087014608dc2f485570d722da421094910c161e12001c087014608dc2f484d100822b7c35e86010a42000c0588335066e0b3454b865f0dc619fc14c8a7b1c7a54f4170943e81630a9c3ec8a7a8007021c05184d100822b7c15382370bd20d442b38e0f01ee0b54001856f0162201a07bc78701633e9c02dd32314f5000e247852105121804371805b000501061538087014608dc2f4835108fa159c7078433042e2434452951b0b224c4431287770ef616842cf85a3067e1f0c3ef878b0e32254456c82d5091e010405e80f712360b3c2aa40418866159c00180b11ada1c22001c37f0a420104144800324e50a267a48ffd1de101061138040846f13442b38e0f09e22e1456e94e7190a0a9c2fa8271114a164430085210b3a0a0c98887770ef60cd43e1878b0e32197c3718ad905aa18d424785170aa902c62b3800b01623ff413282631dda3dfc2b490fb0925028e2b384f103f6028c5ef8b6f0cb617c41538b23070a542a051c0a316dd085621184250e1507ee2df8c58810f16f42c18567010e165410a8ab1179609c47cf82a7042e17d423e865b0eee1dcc3bd87c30f161b1c7d387190ade0b5416892a1091e0c145ce88a5183a15542cf82ce81ef09c415382170bea11f432d87230e261cbc3af82cb01ee0aac14487770ee61f0c3c586c71f4e0b441ae92a102aa0c14a8d82370ade07ec1e3870a846f161411b42ab85560292165c271054e085c2fa865b11a235240aa80a48557021421284fa842b159c04385950b0617842348abe810f021c07cc31f1839021e2c1808701472b0c2d68c591f9a21243bc93cd1645021e2de85830bfe03e445888ad079217cc20f865b0ace) (ReplayFast.packedGroup 6 0x100c09783cd007a32a201bc013006e003c65c80450042156c2ac855708020f3421d8d47191a011c695819d19b603246a886a11a9a094c9bb4053801e32e42ad8559093a1d5469f85510976352a023c55b0aae004c20083cd087632346a38047033a336a023c0d10192156c2ab801308020f3421d8c8d006e003c65c8045004215649bb8251017a345201ec43b005332340d18d46802710040098cdb019234540078cb9008a00843d6803700c2091c0148d43008e32a40a4801319b61ee43a687c50ed200f464d80cf1c9a340420b8d3f1a9a4cfc59b82511a96341467b939b2232332417d81d4807b00a46a18047195205243de872f0f721f1401b80531a7e00f40698cdd1919014e2ad855900b1011e01b87ad0026336c0148d430f721d343e2800f19720114010855d0ab6156406d870b00a601840238c9b1a2a020c64680d300aa34ac188840f1a7e016622f83e680ab003c65c930f05f6093c1258cf7143a3412029c0130192336a023c00f197220b424e930f05f61d2c022802100c234540238d37191e33242b682c70672051c6954047819e003c65c930f05f6036c18183091a5634144ad91191a9a094467b40298026336c3d6874b001e32e40148ca901b6123c9e04029806e1ee40148cc9006b06346a34029801e32e4022855d0ab6037c38580810116021464d8c8d019602da009c7b9006e00d40098d43091e00a465440138026035468a4013829a10043dc87c5006e003c65c803d1a7e4cfc6a58013293d00f63d687c1001e32e402280210ab2155c2078d01048e01840618c9b1a2a42bc02c8d4c806b1eb43a5800f197200d49288ca8806b1ee401b8029801e32e4022855d0ab606540c08c8d1992021406f870a8027003c65c80450aba156c0dd81c51992326c06f803c801f003c65480e90069003e014803500a633240098d3b006e15742ad80dd008e06f464d804301161c2c38687b90e6e04bc6a1800f1dde103c9958d3e801f004c69d855b006e00a401a80531992037402381bd1936010c2ae808b0e161ee40978d43001e1f3c2ac849d0982024469f4047805200d40298cc901ba004c69d80210ab247f424e80470f8e024469f84c11a86123c937812e808f00a401a8053199203740098d3b006e15742ad8769025e350c2608d3f0092351c3868085033a323201ac0131a7600dc2ae855b19b600d40238ca900aa352c0eb81d9039a326c69b8cc90086030404580dd2a8a1c3439b83852629015602a8cdb0052321c2a78d431aa20514465812280ab336c02b8047195200d40098d3b0042155c25f81cd099a350c6648d3f091e03740574047806a336c0098d3b0052321c2ac80e1219a12740238d4b097e075c0ec81cd16fe131c2668d43193634dc6648d3f0806030404586470f6e1ce49978d151a0a404417584fc808f154466d403599b600a48d18ca9002634ec2ac80351a86100c2a7848f015a352c3dc87ad0f8a1d2c99a93c1199203648348127093a191c69f40358052321c01a90bc8027004c68a403d81161c2a01ac8cb1aa1004e0098035012e336a01ac01319b600f46958029190e051420980351a9a099485782ed1936034c64680470d56048a023c55b093a12fc2608d4b1a7e397439f9352806b05140648029004215742ad8253081200d467b825d00fe39340698c9b191a010c018927f010603f438580d9024500d61298029006a03f444690cd199232a43a4812a802700f469580290ab2155c0238d430826004c13781111a9a110412e8d0519ee01548c690cd037e06f46548d3719360b34146925280ab00d42ac855700ba03f402c87cc808f03540a0803d1a56008420380551b2201fc682824704ca09740238d4d19ee045401a87d10f76018444980c3191a2ef464d4055880e0504014855b0ab210542068d4d1a7e045440a87c507d24e8c24e8b2f1a9500f60148c870ab615640a1826300aa00f47c484131a7e025c66d80531992125408c81bd193502f614b8cf6812f154c6a1405581aa033c66d8c9b012e01546a140978ab615642a88d4b266612fc664811900bf455c69f40298052350c04b8d05020e050c02f8d3b017a091c1268d4d1a2a015417640bd8052350c20382fb0aba156404b8d05046a155c08381290ee21f443b78ca90066017c69d8143008e008439080bd07c616946a64129820e025c68282fb0aba15642ab80e1202249f41638cf7049248e202fc107012e341402f8ca901c204a4124927d19ed017e0148d430806041c18a8d37012e341417d80210aba156424780ad0f821eb43b7874b04720a3468a8c9b019e072402f4107812e34140148d4305f615742ac8d2b049608d43b58769020e32a40968d3b025f100c056412d9a56025c682824b05f615742ac82350ed61d8c0838ca9025633dc8e580291a861dc43e881151c5e3532095c55d0aae0b3410d41078052350c69582fb0aba156404b8d05049608d43b887d1022a353464381291a764044623867f020d04a617d855d0ab2025c68282350ebe011c0148d43004200dc20187131a8e06640d18cdb018a323208ac5590aae094c20585a4812f0c6469583210052350c17d80210ab2155c04b8d4d04a6102c2d287d10f3a0d04163901119520b3441d8cf6815b156c2ab848f079d025e68a812b023a02b42648d3f012e030c0638128815b00a46a1812b022a)) (q (ReplayFast.packedGroup 6 0x13dc264868316c500a6372865f04da0e34304956d019e00a40c1c7af0aa224d2014cdff298e00a20abc6e5018a197c020838d02ae0604817956d0cde30a4a6389b28303182402e838d10ae214c42d8779202a3f3c38d93cd28ba07746fe938b1695055e33f80c51a0e167432f86bd071a17bc37f82bb02ae215c80a81a1101617342ed82290dc60dcc00f850701de47920abc351008201741c6902f2ada19bc0bf40c58cbe010402e838d0c12209c41287751f624c849e6902f2ada0314337865f02ae05fe3728c29179e0e6462f41578dca033c5a5897f0051033e08d88e507dd03161c688251f6240bc337956d0c124aec02088270eea4f34990805d17162cf45cf852b056a0bd45d0405d84da0e342ab85ef0c121adc02e88572ada11642308fbd0f020daa02ec26d202a116c7d74041839600c600385ef0c1201041c3827109e6013c1b387af255e0ebc1d58089018a04e432f803122e602944a78d52808311c402080070cbe45cc0818bc7023628d2020c0070196017432f804080bb11c432f86e522e6040c5e384bd00ba19f415a8449181901069e7800708e245cc5ac40078c120604020800701964f3ca818b7b06f62d42003c04103960dec17d815702fe17bc372814f0dae1b4c088812d124e24ac2ba80cf17c619bcaa9852f10721a4c4e785cf10ae215419f833d03da11cc23693770aa640543f487130b0e4e1c00384b0819f033c1bd8041029e1b5c36986e5022204b42ba81570c1253845f3852b2aea343442b83350ffa342431a412d809e04b4091859d066a18d20abc181071a2cb41c680cd870e055a020c37d008203340c592de808306d4331818102fe18243728183032a2fc402787af0b3a01041d541b583020e1c1bb8bf08307060c08d8195830218240c5902d0cde0df4631418b90b61c6c4298fcf10ae1ff43bc818106fa0ddc4dc81dd17e1060e0c080cf14c1060636281ca80830cd4020417f84da09c42ba826d04d60ddc57593cf01964fa44fd415786f615d2067c6e506f62ae451480cf02ad05a60a784a502b612940afc46d1875056e0ac846d163d056613893230c1a04243d24157946a0d9c531414d866e095201cc5590c2200e20a4c5fd02764d6c5a041478c1e19b48228576828b1a8c815413f8cfa197c35e85ab027640ac26284bb0402087c439413b8b561664996902a826f0e4485c8fd1100504d62bb8bde8267058c6b1412fa99a15d2096c387254d04ae23f86b91f624b2c5ce94ff173104a61c3838d0ae9049ea8d8b2a824b0e1c138829320360a1c141934721624c62091c3670096040a090c21715b2478c140411f855215da08cd58f074d04561c387a882232d440258bb8821b1c1c5bb4107968a09a207ec67315f903aeaa1818a81d314fc0b2911e81c728c478c40e1a3160822056c4ed0159037633182d70c9d036e351939c81b3038c17540d58cee451497940d188e23942067c60109bd033606680cf167d03365d580d1176e19540668841110d03469c58471172d033e5db8ab91f9a2104066cfb1019a0e3457c40cdaada14c45d140cb974611b45da407f856a41cc33186c306de0dcc94183b70bc601fc37d864e819306348cd40c7a35a3fa2060c27b005902f6383913e816f1be42a58c94816b31dc0018c7c815f2dac1ee40ada8da28ba04ece1b1d32123c74b4097829620fa048c1691d9615347664087810e30cc2938c2c810f14b42948c5a810b021c60a408387ea0afa040c30111c501fe27f81ee80c3121c1e1405f8d7621a202ec97f11ad0166981839480af09dc19440558d720272029c50d044d011e12183e0807b1b0c0bf40379f063e1473f8e4f1f02123c11140358c6e2e1a019c11f024a12140758946805314acac1402183560b940d740138dfa4902007c00f006600c40148ca8801f015466d8057001e004c0e8805519b600dc6a18d471aa2140c64a8d370d4a02d2007c013001e32e464d80351952036c0238083191a06446a34013999201640428c8d00421d0c3ac805519b6003c65c80131a7600dc6a184130b8a188c3178d47088e068c9ad8ca91a7e4cd41fd803d0926014c25487dd20ee3e9c27a812102b634ac1d4946e8043015466d800f1972037c06480371a86004c69d804500421d3c97e81d5093a455c6a88d3f0d4a0fec695833b0e3d016602a8cdb001e32e406f80450aba156c38687110e9e1d740ea805519b6003c65c80df0b8a18bc2e3855102ae056484890a309e901560098d3b006e350c209800f19720114010855d0ab6053402a8cc901be01646468031018e0214386870b0e56017464d80cd00fe091c38f83fb26aa4e4469f405d801e32e406f804680b306746a34055802634ec01b8d430826015424e8eee80ab003c65c81811952036c01980450aba156c416874f0e1a060c646808325da326a01ec55b0ab2057a01bc55319b600dc654800f197200f406f82ca807b154c66d8037195200f402a818105a6332202ac00f197201142ae855b07e21d3c386803105a1011e06180131a76003c65c8045004215742ad870d00aa1d3c22f810d0dbe34fa01bc0131a76003c65c8037008d01562ae855b2251011e2a68d4b001e32e406d8033008a15742ad882d0e9e1c346a3819d191a020c0428c9b13d2332201ec0131a76003c65c8037893a129c02f40138ab6155c00980371a86) (ReplayFast.packedGroup 6 0x42e3728ab902222de2022c3870cde14bc37588531f9e1fcc23f92290d6e215442b87fd02a620cc0ab835b02fe534c211842102aa0abc15881450fd2216c38d83ad008a423c3bc90cb0302077433382150e1a1ee43e3874f0216420425984e3093615ac1f34181884611fc02288f31516085438695810e9e0a0c0858213046242020bfc5af2a322a2a0abc5c90385054e313847702da29b20a2c66f0a5e1bac4298fcf0fe621543f487df103617242e0901f17f504b6047866f0a5e0e1c37588550fbe12740038c6d16ea4e2c0818121a25612aa047c66f0a5e0e1c375885b0e36214c7e788550fd2215c3fe8779093a001c25584e108f611c4257810303ba4e2c54440558cde14bc35b800700aa023c1538387256e1bac4298fcf2b422ae4673847f0955023e02a8007011e15dc00384ab01d714bc23f908f0ff204a44d2408f893a040c0608d83019e55fc297866f08fe023c0229169100e1adc373914f105621542dd8423084a25440a98ce6819f2ae40188bee811f1f9c3f487f310aa206c2e086e680ab19bc29786e5093a001c270847b0cba238404781030a42030402a87ff22d207a43ee91cd23fe0f141648f3d0896504c2a181eb06d21a947b240c18a4218040038d830dc62a845f4805d801a0172047c47b09c219bc2978471011e19748a1912f208a45a455c84390876170c26d408f800e2b3c0478c6c8143001c267868d224901261be8fc9115e0514115404580920114259406d9d5a3c1c1d48f18800f03ac28d8601019e0304050800700da0aa49c594a30a4a04840ff846d179d048654f8a870233114453b40a185520284003806d29c22f92050c0a1000e01b4a708ac881430284075c00700da53844d940a181820e1c003806d08663f2c5b98c2d2b4214c4ab740078142001a068c45114e9001e003849d01820344234810281a3034400380c1271640f44298fcf01d62b0407bd5a116d903ae0608007207a21543f48857202a01b48bc864327160344154866f0a5e1b9435b84e1138205dc3d083df027623bc2f68a6715162de4576829308c63eba068c00705520304337852f093a01b40508aa3207a215c42a87790fd20344081938b22f22f745a9864309c227040bb8bd307be04ec07b8bee81a311a400340a188da001e28f82a90cbe0304337852f01a21a1ca63938b02322a6c5a58bd50bde1824410885721961de43fe84b70242028407580068233034428f938b0c0212740608157023223840ff8a8281a3147c15480c10cde14bc24e8103025a22bc06883870dd621543ef815708e244ac61b41578a3e055c060412d893a0304081851f0552034409681579566048c611412d88e204664708b6481a311c45ea40cfa9c201b2060c0d100da538406080cf08da31aa07bd3cd0ae903a68fa8c7c819f01b40b2851f019e180421580c101a245e42438643109e14947ec938b29c20aa423684b7089a315c5fb8b850336455c27086bb0cba0a9c2b08c810276503c14c920a81a301b428f80cf0c0210ac8bc8487091211e49c594e10552030455f8c27185e2f645b482710d76311432e82a7029a17bc5d484b7089a543c05083c522ae00b414387770f861e0c56c8c41187616ac11d8688819f03041af40cd8cf60522062c4bd018711c462b40c180da1c1c074407d84ce3d2203cc67f00fa01e42d983470d5e18d427740b381a22a9c2368aae811b14141ec406d81661c1cacc80b30cf21c1c32f808d0552147c07b914913d628ac505806d14bd02ce059837d0a3e0aa432f80c10186288452389e3025a280a061c08d055202cc1be80c10a6241c44298fcf08da27ac51592a114150306525846d14d502ce32f94c70969023604683810cbe1c1c33c851f03e902b63838679202d023615480ac811319f4347843680bf11ec32c805e80cb01942ba8389171500a616080c106e9007e1bd8089003e19948b9802908e211b45c94029a2e60aa4372907900520fbcab640298576214c3f98471005228cc29585a88113197c8b9919880bb01041bd80cd0aea01462f7860904e213cc02783670f5e4abc80f93d10112168c1d58733075d003602086e5029e007c384837b00a2053c372870900ba164c1c6860901664aecab6852b011a0ebc23884750f661ff400685a31a0d02360a786e50e121b5c14c808c8167215c3fe8180811b07a4372956d2aa614943cd8f2f001205fc1d14051829e1b94384826d071a18241a893210f5e209449a81810535007e0e586e50082031400f80510cfa341c304865f0b260e34238808d10ae214c42d8779202a3f3c38d93cd28ba07748b980b317a616d41d99481068502ce1c688570ef24f34372867d0bde06840c08a0f0bb604641d9408d8cbe017430492bb22e62e4a006c26d0c121adc80a841910164e1c04680b30e721cdc3b6800d084d014632f802988e2033a00fc041018a341c2d1860900ba09b42c9838d0d6e0bec00f805110ae00a43bc90150832202c9c380c3011a055c1078a370469055e32f8285019f45cc081405184da0e34304902f2ada060c02840298c12197c02e8593071a215c429885b0ef240547e7871b28ba07745e982bb02360d4c47283730b16054434e8c30803f1b9402080c51a0e167432f805d071a055c014885710a606043bc90150fe61bfc15d80cf06a623949e6880b08f20dcc1148151003e)))) (q (q (q (ReplayFast.packedGroup 6 0x107c23e870729de42848b785fd0a4a13d46a787fb0196426c04290dd17c5021606b83a080b700bc238847d2a261fe442c852b16e2016c37289ec80b719ec02d838b175d016e1c086e50766210a022c01f08fa0114372852b2a261fe442c805b0bc21444065908b08e2023a02dc0450a56007c5b886e5000e018c02d8471011e051c703406388fa544c3fa87df0fee1f5c295865908e20f24274944504fe23dc2d3405b8716032a022c01f008a17ec20f86b9000e12945e080b5011e00460088b34808b11c400fc045003e11f425280f90a56016c5a48271070e55dc102949109ea1de480a85bb0b823f94571405b894a03e4022837d00b602146aa88531f9e018c50f90dd1421018e8e1820b00c502161c38a1e80c714ac23e89a51aaa1fe442b84f50ef217244668a3880b700bc4d9837d0d7a016c2998345023a120c34183db0bfa21cca138b4080b7129407c80450c6226946aa87f910a652447e78bc521ba2e4a02acf4b00c501161bd802f1366007c252804516be51fc1a140458cfa197c23e80a3008a0aec59d83a516ad011617182dd02a20a3a00fc045005e26cc33e865f0cba11f41bd84a500aa144402d801f07020e3416e82bb15e9016e51c811b1731015633e82c70d7228ec042811b02922e74587886f18310116022805b054e197423e8055182e02242528c1c811314ac1ac405584e217bc02a84a50112082c14187731f4e5684a434089863e00c4a9f804e80b70114163805b094a033460a80311825016ea8d8b0d00ab0b1c25293d1070e000a022c2c7008a2f4c0668bc9178e1294001804d801a15d2022c4a5179619b4ab18bc4803717ec5e9801b0ae900be0178045094a015402d804d08e231f2026c04500b61294219802f164e013487487f70ef24f342388b3480b7011401784a500aa0b1c0268085008a00bc2528055058e01346c1805b0006057a02dcadd01d22fda02ac2c7009a11fc35c849d0cca053c0448d8328660f4c8b9806f0142016c1e28c5717ee320432e91cd054e015202dc49d058e001c05083c500b604d40ad8ac280b719748e687e10fba41dc7d3881b0b921704084805b15490226044814f0cca17f4163804d093a001c27280c317960dec2bb800f29ee028432e830d078a1acc8e6812b0fb9030e163804d08fe1ae424e82a70186003c25e80cd0142197460c83c50ce61ca48e640c3956205645874089809a43a43fa84330bfa0b1c23f85270d72127400386bd08e2030c270865d225e023c8ce83c5178219fc22b4055a1c21f72017c04500aa00bc0a787070b0500be2528045009a149c24e8007019e49cc079802f1dde104c20b912501121a942a18f5681130df400382ef033205c2017c49d019e0df40798045009a149c0448101029e1a94756806d008a01342938f2303b239ac0e98e9303b612740178de08203001c085408986fa0224079800711c60404085c5471e45040615a927306fa001c09981632b1e36ec8f985d50d4a1a84080822b061a46b2067c49d000e01140268527019e13841be85431ef503ae4399054819f015425e847103cd015629080cf22924e2c3329433008a127405e83d300de2e040508b6f078a0152037c67b07da04ea02ac521019e45242708045009a22dc9c58b55151a09c402a898508fe149c339860702121e943f087eb21ba332c03740cfa716011406780bd16f9033e9c58045009a02f40014055a716011405e8b84809b001c02680552716017405e8b7680bb001c6c1913f0e0e2b4c638812717d90136026805d00aa02c63328567000e45cc84e870715a605a463b405d8cca001c02a938b021a427202ac14f000e0152026c049009a001c1bd8fc900ab1c1c608847118ed013600384a517d9012633280070a42427445b870717d9011600380450cca012402a805d009a14848b9909d116e2a840758be8809b017400384ab093a040c238847b0dca1adc066808f16ea296c5f4804d0cba530c42a919d17610176332849d00ba02c42909173213a22dc05083c5019e2f7454e80eb8c12554c42b81df0ae9033e23f866f0a5e19748b487dd239902c6372849d0206107c238914f0c1e023e06687a080bb127402e80cd0206013473d90e880bb19946c19173213a2d4c53f86092aa6215c058914e80ab0124337852f093a0e1c37588530fe6015423f908f02060174470814480bb1484337852f070e1bac4298fcf093a01742be95a114e90176542812316d9015600384ab0092001c470808f16e90126022849d2716040c0038049095655ec6754049893a4e2c081866f0a5e138423d84710092423c3fc885900ba03aa024c6e5000e2b3c52d805517d20ad4a61958f00922ca488c8bb10bb6173ca05822f0f4101561be8007159e0e1c13886eb026e21544298bb10fbe3f3c1a2867f06ae189c29b404580aa19bc297849d000e01141bd8d830206033c0bf847115162dd4007841f13362bb2067c49d1b06040c238849d1b06040c337852f000e017442a88530fbe1fcc874812118d90176a6686eb070251f44ff404580aa19bc022812f093a001c42a88530fbe1fcc02e938b0206033c874812080bb214c3f9865f0a5e12740038a7f169e11fc847810322e601745a9404580aa19bc297849d070e1bac42987f31f9e04b423f908f020614849c5810b008a43748758a6c808b0114304861715d9) (ReplayFast.packedGroup 6 0x11602886a50a3a4d6c96386c1003e0cd4404804a804b14740c3802528224dcc2bd80771aba424c7f040419aba233c1f684a08063000c38486c1008a097c02086910d821a6c02280ef24fa0114360825f009a142c018404d8d361a9402281650d821a449e9831b08ca080456389670a1e202430a825f012e55647f0889f066601dc37b83ed00a612847918e4b168a307a022c6910d360114026805700a214fc02dc1ad029606c202bc6c101ce49f2026c04d00a3000c384404d808a14543518513091249f421885d327b2425402692db079601ec8b840458d4a011414c802e809f361c0f1404d84be0be41cf8073012e1232025c4a113ee28949da8a06808b097c36084ff0061007e00f80452506087a022c3b9003e097c36080418a0e00c68ae8ac6803f0ee400180311aba01cc020869b0d461c240dc8fe102de0edc94186f90a0214ec0bd8371005a1754101857b28520fcc0308307274e007a020c00302fa319437c87088063000c34d834f0e1100be78f854d1e45007e1db82f10d8203940d4401b800629a2008c4bf08a500360d781b301e20362003ca9508da2a4a002c1b70007001400180b2800b02f40068003005e006c5438005000e2b14008837b02322a7a008c65f00060034017800522e6004200dc003001a00bc002938b0023040c2388ac8801b000c003800d159e0034001800708da2ada006c005001a14ac001801b0022360c54e80d11509004625e80030021006e0068003271612f4008c4711581003600680050006004400d811b025211f429589a51aaa1fe4429949109ea3f3c2e4811b1506356c54d401b88fa14ac001801b070e26946aa87f910a613d47e785c91ab6113c53e401b8006006c5b8801f1b062a3c2888a7e803f2a442888a808037000c1c6864080230014001867d00224e2c00d8a99154e0e1c0f2949080230de4051400d80062794001800713ce0014001800d13c22e6c5b8400d8a564e2c6c189dd13be11444ed400580062b742368abe8007000c00284a5001a4e2c062400d800600142528011000e1b140fd8b6f0cca053c62b800d02b645ca008c0070269001600180050022007c00384ab070e107407b401f800e15dc5ee4011800600149c58c090bf6001c255841f0aee2f742eb8b20800b000c2bc8004801b11c425e4005800a003408f8b4c801b00341c380510061003613886092642013c3b9859d003d0016304800504e24c841c3804f27a21dcc2ce801f0081001608f804d08e212f42908007095614ac8a4800d1309000e002802f008a016c00880032716360c290865f22e6012c79593cf000e015c5f080c1171a00241e9807907ae0034292853c80af14ac006c5750c1209b400684d52ae90046002805b005e01140018d83000e004402b805d17d22fbc2958575279a5354aba405d870e568484d885b00ba568484d885b000e546c30b86ed18d901760038d551651015e002938b00b600bc02280031b06001c5a98b750a5655dc01cd49116c90046002938b00b600bc02280030cbe45cc6c185210e0e001c2b3943307a600e41c3801116ea269423e852b0ff20814a4884f50ef240542dd85c1024a2bb201cc00717d22f9429580390f4219b4ab18bd4807304fc8c340118cbe001cad08387022a426c3d0885b1bda16ac03786050c6a41d419a93b50fdd000e32f91731b064e2c2908707000e000c5c28bf7016a31dc635865d04e20a9c1e9847d0cfa002402e8bc1023a01e401c801107ae04fc1e2900d188a1364a48864d0fea1fec3ef909b09320d5c1ae80f5070205440d581130156015a02ec14d170900e6004865f00f20a641eb879a80074e2c383800700724e2c383865f22e6360c001846d16d205a45ec405ba27e0012022c005227e00146c1938b0a421c1c003804500b600e65bb803900b9016e3008007144e07fc52d40459b064e2c2908707008a016c50584c31455016e30081ff009311b451040458cbe45cc6c1938b00062834517816914d500e60588048800b00140038a00803f11bc8154005800e001401c865f0cfe007c1cd8707015a265c0fa401f80720014022801f298611c4535404580721b94002801f08fa2dc4295951307021fe442c908b00b6011410688210f41016e1bc93850192476a022c01f0072001406680450bc20104a618a5e808b018c0208b788073007c00d84a5003e0114252805b003e09c40038039019a11c405a40398bf611c43d080391889016e00f8005003612942fd841f08fa0df402d827100e20b3c27a87f70ef2501c8e1407184e217ec01c808e80b7007c252801b008b11c45fb401b82522dc2008c67f0bfa5194a4c9125040207f4351832e800b007c02285fb00b601c4002841f0d7211c45e080111901001603880450cc6007c20f847d005e1c1c33c94ef0b9a17f488e852509ea353c3fb87fb0196426c002847118c1001638394ef0b9a447433c8701000a437400d40058a4a1c1cacb82bd058e00bc8f988d5000a06340544071808a198c00386bd0cf602141bc82b511c601c4383861b06c245bc8f9818d277a05ac0b38e61099613142cd4071808a021415a83790cf6007c02d866301420a8404483b502a2505c3fa87df018613a4480820b01ea01c2061d58f14c50286017847118d50216017801f008a021402d8469011f11c462240898bfa2322042c67b0cc6)) (q (ReplayFast.packedGroup 6 0x1848f491b906ea06940cf826b0baa01b416281b903ae12ac0398433002600ae5608c231642172c02740138056337c424884110961de483b871908da2d844af8b111566307c32b88a306aa242c979806708e6004c128923302ba36fa036ca5113ca27d450280b1278a228c32b8355086a2932030c39b0d7e058c02ec187032601b402bc69b01d9013602082990d7e510452791d5030a058c22e879a80830e6c14c836300824cf4a208a4f23aa1a940c2879a80830e6c80182bb0cf20ccc996836306920a6417d86bf0082046c4bc80370016127414c86a3158e1a6c242848305ba04140148185031e064c09880bf1b0a3d247388f511c7a3b842058251021d01061b180410d4a0d8c020869b0d7e0aec00686f506920e6c801829905f619e402b93e920f217542f18279020a0cb406d915701b2013202bc363008200342a2404da7ca39c46878e3c808327148eb4037817644c41ba40338caa12f2013cdfb17910096357800d0d51008e0648065015602a411680ae802b0054292800d0d221a6c351815103a6074402886bf0a8203bc039818d28fa064c0c88161064a0034067843306960d1400f8ac70546008c0128027009e00ae236804c804f46fc3fd909b0056009c042802f88da0322015c47d000e2ae402e85570cb20352013c27106b9009625580610172015c05e80cd01a21c0a011c34523821b34420907700461b4427c92f30842307a011c4ab0caa008c5678be928b22ec2011c46d0f922f441c18ba0803f1934245938d1fd1005600685490df200541a6909f068a067c0c3919b04e63c6200ac69b0df21afc1a5800d0d221a8c00a801f06ee1934803919b06da0bfc2ea80ef031a0c34063401f868a0cd400f802308da28841c18a1280470eac3d8871508da20d40624021942e0e0c513401f9432294400d8a2b13d6225496040158d360d341a280330dea1be435f8525001a1a4435286a311c62b1c16c80dd05b60ae409880150866007c0d481512aae25242f384451afa2cc401080230706285c06086d11429008e51380ad0da2288a010c7c91ed23b9c7b8846d0abd007e15b8443012609f200ac073001b0054006851d004a014200ac0150d4a0a6402a400d8d4a007c02886c1069a0d1434d8691002a00844b284d7069612b429e86f9001a408c1398f2e80430d2c1a683450d8214fc0b9928512ce233c0b294b502ca008200cc29d009d00363609489001a0b9406e850b03550056348801f002a0f64284802f011a17641a284ad00a20e84aa540158d82007c1a2802f0d221a9435180370056008c00c809f01c600542568272802b00ac1a681f300ee008c01381f701ca0f5484f807d0082005425e40e588960c9450440e3806e027c00f802f068a12b41d0409f8d22007c01586c100460064017850709fe4eb425a4037805e012c00f8345005e1a4401b88e304e6007c017831b069a427c02886f91e5d00de017801f06361a941a681f300ee227c84f81f70d820d1434d896509021224243850b005a027c10c83d507420fb4139803700fb065c78c402f805e038c3528fa100f9038e29f8050805f007c1a583450d821a44aac802f0a7e13fc0e388e301ba05d478c402f803e0d2caac819f0d4a00ba070c6b52349007e00f803d03720142001c0031345036600181f081af000c57040d18006312a067c003220903360018bb28193000c5eb40c580062922061c00316cd03060018a1a817b000c5f540b98006317205ac003170502c60018a52815f000c5d340ad800628b2055c003187d02a60018b1c814f000c63440a380062efa050c00318f5025e0018c42811f000c599408980063212042c00317e9020e0018c7480f7000c63f407980060dfa039c0030a4501c60018c0280df000c60d40638006255a030c00315a101760018aca80b7000c55e4057800631ba029c0031871013e0018c54809b000c612401f80060dfc00f4049809228aa01ec003003e00f41bf40419f0a3e042478e4e807b1b0434d80411012050c240803c808305bc02089ff08da27ca022c245058210141ba842f08620b0c01640418d361a94351804500a2135c020915705820f04a4e830127f61acc03984eb0172029c025c51d09690116001801f0d821a4434d86a50d461c2402083c10dea0c043598ac7042201cc27583651fc245ec90586030a021792020c0030e120e6c37c807309d63f8402a40319c46154c724401f8d821a4434d86a50d4600c40288233003e01049e980450296012c84f81f71fc201dc9b98e4b0896254c25e404b809605940b985130c26145484a864d293a178c1cf80e08097535c6ae4045803e0104352861480831a6c028853f0d8214ec37c801f0d2208cc35286a300b6142c56385d102964bb484f8fe100ee01cc187942901c60fcc4a689f2803f014428e801f004b14fc25a401f8d221a6c352801f004a10fc0c382f2804b014400f8347069200c434d86a3004a15fc28e86a50902121c020804529660f5c30d8082808b427c01740418d4a0bca00fc69b0d22007c352804500961204360851d0081012e34d8691003e011435286a300a214746ae86c105e6052c0c3934d0a3250a41de92c7008301044d940458d82121c3f140258a3a00c400f86c10d221a6c35180251aba4dcc6ef80ae804b1a8c34d803100a2009434886c1046601140b2839f009d) (ReplayFast.packedGroup 6 0x211c1ce86b5001e2bbc8cd836f0a4a150403082a300a22ec462d847b2595014623e8295125a30b433b8ba48057000c52d883508fa210483b82950055013e001801106ee412450c401b88fa0a545d24013800a006c0098041837252946ff401b802605e40018a2b13fe20d4420884d1f621c6caba8a6b0cf2006c24088e3141600f40088a18807b0cdca42401b800620d442086550d6a295c23d801102de015c50c8a0b25960cdc667803d198d004e0098003003620d4420907700da46fa00dc01308fa000c32a801b0d96210483b829517a9006e23e80030caa1b2c420907700820a5400d8b1a80830044002401b88fa000c32a86cb108241dc14a800529262d9455d94351749004e52d8be91652058c14c814f00a20e7400884a31d2900260b784048007006c001804f010a004c0418075073e025c04780a300ee43aa001c01b00ea0104001806f0a823dbc0048f8b033e024203ac04f010a01040098083011255dc03a809680df013c0428385011d013e00d80030236028c009808300de150404480970ce2558c027406f8006046c051804100de01441ce808f0532260a037c00305d20012020c013010614a404b40138036000c04b94eb08d201ba001c0730112004c00180828027006c0208085012e023c00980b5264601de3d387f900e9004e0398089012e023c30c8041010a09d41c2801301460e7c90e822905221e043f98075a922013a020c0730112004c00880a28027029c020801b00e602241ce809705f6058ca4982c1016a0a9419b808f053216341c48f0900f6191400940738dca0012020c0a700e60224042807510aa1fa4297867705f6013c0bb804107be02848b1808f00f608bcabe4075811214bc7b6808480e7029c03984e1009d01ce0018097010a029c04184210cee0bec027881b01fa09843fa807b07be01048b180a08007006c04b94a5000501b60bc842880d7403c07f8747288e18ea034c47108da01c2033c51907d64df2030cb6515da2a2c5ba85cb0169017e806856509b901762fb88c70d9d011600d803f88da00ae0158045149500ae0628a47147a415c420802b18be00fa022ca3d148e012c02e8a3f00021384008804506ee015c52085450a4e3dea022ca3d08f601144f1405d80960174240917b0969017651e8a4108fa01744f1804b148e004433c80c5147a415c2f58045056a0bfc4f98381039d011650980c5148e28f482b88470f160114501864b066e487c48c80e10416290ca018a4480bb0314523804b00220ddc5098a03115627ca022c0450189012e510887710ea03144b689f2808b195451e403f9f6255d44f9402b805620d442090771f6230d4aba89f513f252444f9402b805620d44208fb109024a740b780450bf200fcaba89f313e211ac4ff403f9f621adc29292eb0a32185c13694cd083618a2015c02b10a61c5402591c7144600fc255897f0b6e2852015c4ed2a22288401589f280971c548e38a23140a0e1c45d404593d6011429889e2808b27945cd80448093012402589eb00ba277c435886712f6276a02ec05713ba004400389db115627aa02bc16f095a0ddc03f404b80960122026d37b001a52cc1cf82b3243a08f41159456809752940594049956e11b4567401f91d20d2c00f40458c92415a00ac0151a6501062ab805e8057185c015880d108218843654037871e2174227402b84ea0e4c30b86e88053286400d8a5114ae2254a2a4021aa961494014804108da284c0158a13004200da020c04b00524f2402092c9001a00048678045018a28fc51e86b509c219dc23d865520ae3d8c7c28d6710820bf4393404588da00a2020c0290082285450b8a13063a0302020c0292a961494015802108da00de51080c5147a290415685eb0caa11f40348fd680430e0c01080ad14420c74511402b805611b4062402b8bd611b443b8875147a29044f1865520ae11f43688849108e21040a887790f1641dc8dc8fb91406192c2e485c101320cdc48c80e1243e560481b825126ed00a6aa585251432006c5238a510052296c21689ea8053006c5288a472592295c5c78469009228e4180917a802f2fa41538b748027186c85086a32811004614c800b00820e6c15d829905f60d4435f86e5009a1bd4009802b23d246e41ba82c12022004416281b90226045c0e081d7005200dc0d380730866011400b83d1061a089456383e5103e101c0304017817e027400b87f11c76369c24880a4802f02fc033889100ba015c754801680bb0e5c3d5873b0e624c54103405780d6123c7948de5051a3bea022c4ef082616e201bc1c10226175480881ab006e13bc7d684131e7a025201bc1c120220a64a398ac707764f92008c2bb073600ac1ba85d50082004c8dc9011058247a402686f505321afc008805705ee011401b814103e6067c02e93e4806f0e6c01586bf009a0104008805705ee46e49968013202247a414c83e5103e139c01b943900c3069c030401780ce385c247801680cf507470f40618aa637446c986e11d12022c29a403785760e6c01b405d91da01dc03a8a090d2e08fa022c66101d500ae026804107360a6435f816300ba0112009c04d0082004c0158045a6660a6490581851e4100ae009804d00820e6c15d91e9008a46e41ba84ab04d617540368525053207040158b5b2415004e02686f50a4a01041cd82bb0532))) (q (q (ReplayFast.packedGroup 5 0x1c001801b001e000c0038011073a524c005846d162a2c4c57b801d15c9002e006801100160b14010400b8026000c5ad85cd0bb6186c00a819f032646a4005900100b2078c01f400b85321bd400540158532186c2ed80110006004c5ad86790d8600541ba863f0c9a0b0c00b900109b2150437a80ed2306407200bd00d28250056009818f24d5004e1b6800700060034009801506e20dbc13585db0c7e0b0c02380170006006400dc46d015100660018cdf10921de42368a731f3e2c5a00bc46d15c900560018163007d004e1b686790d86198c47182ff200e466c077829f0baa176c04d87010e0a00b404083bb002a11540c4929f003d003600391990005001e14c800d000e003e01f8002800f0e7400185eb0c1a524c00881630582001c4a08541294e4ea45ad85cd0bb617641ba863f05464004806946504b21b2442487fd0c3e1674ac4941f01663d145ff83351231001e2368001001e01240038ab5003a2a0a007c00f167a0e24796855320dd003e1368657114622ac9e283550b3a032c238820b24962e4a006c0450cf2524c008800308da035c02d80c3071209b419b830b290a02ac3d9861b232d000e0078003001a308c59085290b962b02006c00f095600340028013001e0bec0dc8b2100322f742cb831718a10036006800f095500360078bad00e6003c62b801303720032009ca51001f000c32a800f06a2004c41a884120ee3e9c00b89ff02da090499186331432282c4bf8a5b052a012a00bc003002620d44208fa7108e1f7c4248779001e0d4432a8a57005247fc07a800313fe4c8c5058d57041624e44f54013800a004c0158b290056000c8e388411f4e211c3f487df00360bec009800f06a219540b693230c5a005c3778c5b010e1b6a015c003238e21047d39077108e1fa43ef801b073e0bec007865508fa0a5458d816d264618b45b2849701f630b200dc0130006471c42090770056006c5d8402b8006471c4208fa720ee004c00783510caa090437994911635004e001800f06a2001400686550d9621047d394a500260e0c477844e8027000c5d28afb00ba2e62006c53f0d0a4dec1cf94b3001a17640268165294a0fac033832b202208f403c82991db6283a007c01302a200140078179005628ac4ff8003106a211c3ef8655007214ec52b917523fe07a407a84b5009e14740d640398006195402783b68057003c0208004801f000c32a800f17d21b2c5ea95251081003e002801302a200ac008800f06ee000c32a86cb108241dc01e803916e900f600186550d96213438d884120ee014423e8295163600f45d24051976200f4594400f80061954365884120ee) (ReplayFast.packedGroup 4 0x1c14c846d1e423c8c2a88ead075e06741c0806524f6552c08e8d1d11d6017c8d3401188e2198c003801708da177c00886ef00ca004a008c5eb0d9a21243bc8011202a19e4003800100322c942938adb179d00662f586cd10921de4008884120ee405400d8adb17b6006454d401b94e62c4400cc5eb0d9a11d4426871b108241dc42387df10921ff43bc865508fa1b447dc85c90b82108c466828725664d542ce872f0d5e1ef419a94670762154c2494017802e001200ac471001b00340348002801b00140018007001a005c0038027006654144248841202a41dc25e801515b652445854017802e52940074017800611c42368071000e003200ac063108a252a005c005001e0e7c005814f0dee001c33c801508da016a00ac02f0036035c13885ef062e00dc23680aa80170e04007839f000e002c009c46d0bbe337c424884d0ef2405438d83ab075e04e400880130aea2a6c5c5956b12160cec23985628027337c4208fa71092405456d8a7321ba2bda008c88310c5002e29f86790532001c331816505be5294189800128f200942ee859d001600445e6895d12be25ec58840118caa488c3069198801b009c49b893b12f62c1a005c107077e0152004ca6d15ce2ba457285f9125d001e0068007037210aca5f851d02de002405b814e800f)) (q (ReplayFast.packedGroup 3 0x14008800700f211b400086790022001c00b85eb001a0bcc0f486cd109a1c6c1d783b10702019419a927b2a962bcc58c81e10b3a1abc32880350a7208f4808885100120e145a5400d800255a423886f90a4a11d423684730bd61b34425884d0e321c6c00980190aaa0ebc1d8800d038a07440eb8ead14f2397c9fb80df06060cc4751400d827a00340dd81c105323a4c6f08e6b16721fb2006c13d001a3ab47638dd5008648cc6cb81910346034c14b8447006249544008dc713de01aa00cc1e90aa61602009c46d066a0ec42a98f1f04c6408c902879e800317acab486cd109a1c6c00085410d4a1a8433c8471001a) (q (ReplayFast.packedGroup 2 0x19e40548299029e0e14005859d0b561a84a9e90330046030c114839f2439002e1c285ef002a10cc145924b0416517c3128773015e1dfc1cf88d31e5e48cc2238da0801300242368001015100260008015086618341c2829908da016c02993d10186002c7978f19034e06946d08d7b246602bc156803a8003) (ReplayFast.packedGroup 0 0x6003c0028001000e00bc000800908da016c2f780070cc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28330 : (runProg 6 (evenMask 217) (s28330,get4 s28330 0) p28330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h24 h30 h32 h40 h46 h48 h64 h78 h86 h87 h96 h103 h106 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u104 := (R u40 Z2030 40)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28330 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z845 65),(R (R Z4936 u15 15) u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 (R u4 Z1831 4) 40),(R (R Z5659 u103 103) u120 120),(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u117 Z2787 117),(R Z7018 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z175,(R Z4098 u15 15),Z175,Z175⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5076 u86 86),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u121 Z2121 121),(R Z5865 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3036 121),(R Z7268 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4322,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1344,(R (R Z5224 u87 87) u103 103),Z1344,Z1344⟩,⟨Z2323,(R Z6402 u24 24),Z2323,Z2323⟩,⟨Z3259,(R (R Z7577 u24 24) u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z679 78),(R Z4560 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1553,Z5411,Z1553,Z1553⟩,⟨Z2611,Z6726,Z2611,Z2611⟩,⟨Z3538,(R Z7772 u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z913 u86 86),(R (R Z4968 u15 15) u103 103),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u53 Z1885 53),(R (R Z5709 u103 103) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2914 57),Z7071,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z228,(R Z4165 u86 86),Z228,Z228⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5107 u86 86),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2194,(R Z6098 u64 64),Z2194,Z2194⟩,⟨(R u124 Z3095 124),(R Z7399 u24 24),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z541,(R Z4380 u103 103),Z541,Z541⟩,⟨Z1381,(R (R (R Z5273 u87 87) u106 106) u120 120),Z1381,Z1381⟩,⟨(R u78 Z2394 78),(R (R Z6478 u24 24) u46 46),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3352,(R (R (R Z7648 u24 24) u30 30) u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z695 78),Z4620,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5456 u103 103),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2678,(R Z6820 u24 24),Z2678,Z2678⟩,⟨Z3591,(R (R Z7850 u46 46) u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z967,(R (R Z5004 u15 15) u103 103),Z967,Z967⟩,⟨Z1957,(R Z5746 u103 103),Z1957,Z1957⟩,⟨(R u121 Z2936 121),(R Z7116 u24 24),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4218 u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5153 u86 86) u106 106) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,(R Z6218 u46 46),Z2224,Z2224⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7439,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4474 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1418 u60 60),Z5322,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2446,(R Z6542 u30 30),Z2446,Z2446⟩,⟨Z3412,(R (R Z7669 u24 24) u46 46),Z3412,Z3412⟩⟩,⟨⟨Z738,(R Z4695 u120 120),Z738,Z738⟩,⟨(R u65 Z1703 65),(R Z5505 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2728 53),(R Z6889 u24 24),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3942,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1012 68),(R Z5045 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u40 Z1986 40),(R Z5803 u120 120),(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7197,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4274 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,(R Z5193 u87 87),Z1322,Z1322⟩,⟨(R u48 Z2243 48),Z6318,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3207,(R (R Z7508 u24 24) u46 46),Z3207,Z3207⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4516 u103 103) u106 106),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1475,(R (R Z5363 u103 103) u106 106),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6638 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3488,Z7715,Z3488,Z3488⟩⟩,⟨⟨Z754,(R (R Z4909 u15 15) u86 86),Z754,Z754⟩,⟨Z1770,Z5551,Z1770,Z1770⟩,⟨(R u117 Z2749 117),(R (R Z6972 u24 24) u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,(R Z4947 u15 15),Z859,Z859⟩,⟨(R u40 (R u4 Z1837 4) 40),(R (R Z5668 u106 106) u120 120),(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u53 Z2808 53),(R Z7031 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4108 u15 15) u120 120),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1101 u30 30),(R Z5080 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2128 121),Z5958,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3040 121),(R Z7295 u24 24),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z503,Z4346,Z503,Z503⟩,⟨Z1358,(R (R Z5248 u87 87) u106 106),Z1358,Z1358⟩,⟨Z2332,Z6414,Z2332,Z2332⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7634 u24 24),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4574 u106 106) u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1558 32),Z5419,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2634,Z6740,Z2634,Z2634⟩,⟨Z3564,(R Z7790 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R Z4973 u15 15),Z917,Z917⟩,⟨(R u117 Z1903 117),(R Z5717 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2920 57),(R Z7081 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4176 u86 86) u120 120),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1244 57),(R (R Z5128 u86 86) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,(R Z6129 u30 30),Z2207,Z2207⟩,⟨(R u124 Z3099 124),Z7416,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z546,Z4398,Z546,Z546⟩,⟨Z1388,(R (R Z5288 u87 87) u120 120),Z1388,Z1388⟩,⟨(R u48 Z2403 48),(R (R Z6492 u24 24) u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3359,(R Z7652 u24 24),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z699 78),(R Z4634 u120 120),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1612 32),(R Z5463 u103 103),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2692 u60 60),(R (R Z6825 u24 24) u46 46),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3877,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5010 u15 15) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1969,(R (R Z5764 u106 106) u120 120),Z1969,Z1969⟩,⟨(R u121 Z2942 121),(R Z7132 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),(R Z4233 u87 87),(R u40 (R u4 Z352 4) 40),(R u40 (R u4 Z352 4) 40)⟩,⟨Z1291,(R (R Z5161 u86 86) u120 120),Z1291,Z1291⟩,⟨Z2230,(R Z6253 u30 30),Z2230,Z2230⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7450 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4480,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u124 Z1430 124),Z5328,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R Z2451 u103 103) u112 112),(R (R Z6554 u30 30) u46 46),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3418,(R (R Z7678 u24 24) u46 46),Z3418,Z3418⟩⟩,⟨⟨Z742,Z4705,Z742,Z742⟩,⟨Z1729,(R Z5528 u120 120),Z1729,Z1729⟩,⟨(R u53 Z2735 53),Z6904,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4050 u15 15) u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1018,(R (R Z5052 u15 15) u120 120),Z1018,Z1018⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5812 u120 120),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u121 Z2981 121),(R Z7227 u24 24),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4282,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1329,(R Z5200 u87 87),Z1329,Z1329⟩,⟨(R Z2266 u60 60),Z6338,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3233 u64 64),(R Z7526 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4524 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1481,(R Z5372 u103 103),Z1481,Z1481⟩,⟨Z2576,(R Z6674 u46 46),Z2576,Z2576⟩,⟨Z3498,(R Z7733 u30 30),Z3498,Z3498⟩⟩,⟨⟨Z758,(R (R Z4916 u15 15) u86 86),Z758,Z758⟩,⟨Z1789,(R Z5562 u120 120),Z1789,Z1789⟩,⟨(R u53 Z2754 53),(R (R Z6978 u24 24) u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z875,(R Z4954 u15 15),Z875,Z875⟩,⟨(R u68 Z1854 68),Z5686,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2818 53),Z7038,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4126 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1151 u24 24),(R Z5090 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2156,Z6010,Z2156,Z2156⟩,⟨(R u124 Z3085 124),(R Z7332 u24 24),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4354 u120 120),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1370,(R (R (R Z5258 u87 87) u103 103) u106 106),Z1370,Z1370⟩,⟨Z2342,(R Z6446 u64 64),Z2342,Z2342⟩,⟨Z3323,(R (R Z7639 u24 24) u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z687 78),Z4592,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1566,Z5430,Z1566,Z1566⟩,⟨Z2658,Z6780,Z2658,Z2658⟩,⟨Z3570,(R Z7812 u46 46),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3835,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z938,(R (R Z4991 u15 15) u103 103),Z938,Z938⟩,⟨(R u117 Z1917 117),(R Z5727 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2927 57),(R Z7106 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4187 u86 86),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1254 57),(R Z5137 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2214,Z6158,Z2214,Z2214⟩,⟨(R u124 Z3103 124),(R Z7426 u24 24),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4408 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1392,(R (R Z5303 u87 87) u120 120),Z1392,Z1392⟩,⟨(R u48 Z2409 48),Z6514,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3376,(R Z7657 u24 24),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z703 78),Z4673,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R u32 (R (R Z1632 u24 24) u30 30) 32) u64 64),(R Z5484 u120 120),(R (R u32 (R (R Z1632 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u24 24) u30 30) 32) u64 64)⟩,⟨(R u124 Z2706 124),(R Z6829 u30 30),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3881,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),(R (R (R Z5017 u15 15) u106 106) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1973 u104 104),(R (R Z5779 u106 106) u120 120),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2946,Z7155,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z371 68),(R Z4250 u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1310 u30 30),(R Z5170 u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2235,(R Z6290 u64 64),Z2235,Z2235⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z7472,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z599,Z4493,Z599,Z599⟩,⟨Z1447,Z5334,Z1447,Z1447⟩,⟨(R u48 (R u40 Z2463 40) 48),(R (R Z6565 u30 30) u64 64),(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,⟨Z3425,(R (R Z7683 u24 24) u46 46),Z3425,Z3425⟩⟩,⟨⟨Z746,(R Z4716 u120 120),Z746,Z746⟩,⟨Z1744,(R Z5534 u103 103),Z1744,Z1744⟩,⟨(R u117 Z2739 117),(R Z6934 u24 24),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3663⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4066 u15 15),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1032 53),(R (R Z5061 u86 86) u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5827,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u57 Z3012 57),(R (R Z7234 u24 24) u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4296,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,(R Z5207 u87 87),Z1336,Z1336⟩,⟨Z2295,Z6350,Z2295,Z2295⟩,⟨Z3243,(R Z7557 u46 46),Z3243,Z3243⟩⟩,⟨⟨Z637,(R (R Z4538 u103 103) u120 120),Z637,Z637⟩,⟨Z1497,Z5385,Z1497,Z1497⟩,⟨Z2599,(R Z6690 u46 46),Z2599,Z2599⟩,⟨Z3506,(R Z7739 u30 30),Z3506,Z3506⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4925 u15 15) u87 87),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1815,Z5575,Z1815,Z1815⟩,⟨(R u53 Z2758 53),(R Z6991 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z885,(R (R Z4962 u15 15) u120 120),Z885,Z885⟩,⟨(R Z1865 u104 104),Z5701,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2822 53),Z7053,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4146 u86 86) u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R Z5103 u86 86),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120)⟩,⟨(R Z2161 u46 46),Z6042,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3090 124),(R Z7338 u24 24),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z532,Z4366,Z532,Z532⟩,⟨Z1375,(R (R Z5263 u87 87) u103 103),Z1375,Z1375⟩,⟨Z2347,(R Z6457 u24 24),Z2347,Z2347⟩,⟨Z3337,(R (R Z7643 u24 24) u30 30),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z691 78),Z4604,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1591,(R Z5450 u120 120),Z1591,Z1591⟩,⟨Z2663,(R Z6794 u24 24),Z2663,Z2663⟩,⟨Z3585,Z7830,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3854,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z943,(R (R Z4998 u15 15) u120 120),Z943,Z943⟩,⟨(R u40 Z1936 40),(R Z5741 u103 103),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u121 Z2931 121),(R Z7110 u24 24),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z332 u87 87) u103 103),(R Z4206 u87 87),(R (R Z332 u87 87) u103 103),(R (R Z332 u87 87) u103 103)⟩,⟨(R u121 Z1271 121),(R (R Z5142 u86 86) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,(R Z6193 u30 30),Z2219,Z2219⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7431 u24 24),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4470 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1396,Z5313,Z1396,Z1396⟩,⟨Z2418,(R Z6534 u30 30),Z2418,Z2418⟩,⟨Z3385,(R (R Z7663 u24 24) u46 46),Z3385,Z3385⟩⟩,⟨⟨Z734,Z4687,Z734,Z734⟩,⟨(R u65 Z1692 65),Z5498,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2722 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3885,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R Z5031 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u40 Z1979 40),(R Z5788 u106 106),(R u40 Z1979 40),(R u40 Z1979 40)⟩,⟨(R u57 Z2954 57),(R Z7176 u24 24),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z387,Z4266,Z387,Z387⟩,⟨Z1316,(R (R Z5183 u86 86) u120 120),Z1316,Z1316⟩,⟨Z2239,Z6306,Z2239,Z2239⟩,⟨Z3203,(R Z7501 u24 24),Z3203,Z3203⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4506,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1470 u30 30),Z5357,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6594,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3443,(R (R Z7687 u24 24) u64 64),Z3443,Z3443⟩⟩,⟨⟨Z750,Z4732,Z750,Z750⟩,⟨(R Z1762 u106 106),(R Z5541 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2744 117),(R Z6958 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4080 u15 15) u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5069 u86 86) u87 87) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2083,Z5856,Z2083,Z2083⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7252 u30 30),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z456,(R Z4300 u120 120),Z456,Z456⟩,⟨Z1340,(R Z5216 u87 87),Z1340,Z1340⟩,⟨(R Z2319 u46 46),(R Z6362 u30 30),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3247,(R Z7569 u24 24),Z3247,Z3247⟩⟩,⟨⟨Z641,(R Z4549 u103 103),Z641,Z641⟩,⟨Z1533,(R Z5404 u120 120),Z1533,Z1533⟩,⟨Z2607,(R Z6708 u64 64),Z2607,Z2607⟩,⟨Z3531,(R (R Z7759 u30 30) u46 46),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4929 u15 15) u87 87),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u4 Z1822 4),(R (R Z5653 u103 103) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2762 53),(R (R Z7000 u30 30) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z849 65),(R (R Z4941 u15 15) u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1833 4),(R Z5661 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z7021 u64 64),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4101 u15 15),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z5077 u86 86) u103 103),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u121 Z2123 121),Z5868,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3037 121),(R Z7271 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4328 u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1347,(R (R Z5231 u87 87) u120 120),Z1347,Z1347⟩,⟨Z2325,Z6406,Z2325,Z2325⟩,⟨Z3260,(R Z7595 u30 30),Z3260,Z3260⟩⟩,⟨⟨(R u78 Z680 78),(R Z4566 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1554 32),(R Z5413 u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2613,Z6733,Z2613,Z2613⟩,⟨Z3539,(R Z7778 u46 46),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z914,(R (R Z4969 u15 15) u106 106),Z914,Z914⟩,⟨(R u53 Z1888 53),(R (R (R Z5713 u103 103) u106 106) u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2916 57),(R Z7072 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4166 u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1235,(R (R Z5111 u86 86) u120 120),Z1235,Z1235⟩,⟨Z2195,(R Z6100 u64 64),Z2195,Z2195⟩,⟨(R u124 Z3096 124),(R Z7401 u30 30),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z543,Z4388,Z543,Z543⟩,⟨Z1384,(R (R Z5276 u87 87) u106 106),Z1384,Z1384⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z6489 u24 24) u64 64),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3353,(R (R Z7649 u24 24) u30 30),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z696 78),Z4626,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5458 u103 103),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2679,(R Z6821 u24 24),Z2679,Z2679⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3874,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z968 u87 87),(R (R Z5006 u15 15) u103 103),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1959,(R (R Z5748 u103 103) u120 120),Z1959,Z1959⟩,⟨(R u121 Z2937 121),(R (R Z7117 u24 24) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),(R Z4220 u87 87),(R u40 (R u4 Z341 4) 40),(R u40 (R u4 Z341 4) 40)⟩,⟨(R u121 Z1280 121),(R (R Z5156 u86 86) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,Z6222,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7445 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4475 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1423,(R Z5323 u120 120),Z1423,Z1423⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6549 u30 30),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3413,(R Z7670 u24 24),Z3413,Z3413⟩⟩,⟨⟨Z739,(R Z4696 u120 120),Z739,Z739⟩,⟨Z1706,Z5508,Z1706,Z1706⟩,⟨(R u53 Z2729 53),Z6898,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3954,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),(R Z5046 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1990,Z5805,Z1990,Z1990⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7201 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4275 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1325,(R Z5196 u87 87),Z1325,Z1325⟩,⟨(R u48 Z2247 48),Z6322,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3209,(R Z7510 u24 24),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z628 78),(R Z4520 u103 103),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1476,(R Z5365 u103 103),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6642,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,(R Z7723 u46 46),Z3489,Z3489⟩⟩,⟨⟨Z755,(R (R (R Z4910 u15 15) u86 86) u103 103),Z755,Z755⟩,⟨Z1782,Z5553,Z1782,Z1782⟩,⟨(R u117 Z2751 117),(R Z6973 u24 24),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R (R Z4948 u15 15) u120 120),Z864,Z864⟩,⟨(R u4 Z1838 4),(R Z5676 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2809 53),Z7034,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4114 u15 15),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5084 u86 86) u120 120),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2131 u106 106),Z5970,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3041 121),(R Z7297 u30 30),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4349,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1363,(R Z5250 u87 87),Z1363,Z1363⟩,⟨Z2334,Z6422,Z2334,Z2334⟩,⟨Z3317,(R Z7635 u24 24),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4576 u106 106) u120 120),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1560 32),(R Z5420 u103 103),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2635,Z6749,Z2635,Z2635⟩,⟨Z3566,(R Z7791 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z922,(R (R Z4975 u15 15) u120 120),Z922,Z922⟩,⟨(R u117 Z1905 117),(R Z5720 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2921 57),(R Z7083 u24 24),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4182 u86 86),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1245 57),(R Z5130 u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2210,(R Z6130 u30 30),Z2210,Z2210⟩,⟨(R u124 Z3100 124),(R Z7423 u24 24),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4399,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1389,(R Z5291 u87 87),Z1389,Z1389⟩,⟨(R u48 Z2404 48),(R Z6493 u30 30),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3372,(R Z7653 u24 24),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z700 78),(R Z4636 u120 120),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R u32 (R (R Z1628 u24 24) u30 30) 32) u64 64),(R Z5467 u106 106),(R (R u32 (R (R Z1628 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u30 30) 32) u64 64)⟩,⟨(R u124 Z2694 124),(R Z6826 u24 24),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3610⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3878,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5011 u15 15) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1970,(R Z5766 u106 106),Z1970,Z1970⟩,⟨(R u121 Z2943 121),(R (R Z7133 u30 30) u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4234 u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1296,(R Z5163 u86 86),Z1296,Z1296⟩,⟨Z2232,(R Z6254 u30 30),Z2232,Z2232⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7456,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4481,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u124 Z1435 124),(R Z5329 u103 103),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2452 u103 103) u112 112),(R Z6557 u30 30),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3420,(R Z7679 u24 24),Z3420,Z3420⟩⟩,⟨⟨Z743,Z4706,Z743,Z743⟩,⟨Z1734,Z5531,Z1734,Z1734⟩,⟨(R u53 Z2736 53),(R Z6907 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4051 u15 15) u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1023,(R (R Z5053 u15 15) u120 120),Z1023,Z1023⟩,⟨(R u40 Z2033 40),(R Z5813 u120 120),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2999,(R (R Z7228 u24 24) u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z427 65),Z4290,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1330,(R Z5202 u87 87),Z1330,Z1330⟩,⟨(R u124 Z2276 124),Z6342,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3234 u64 64),(R Z7528 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4530 u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1487,(R Z5376 u106 106),Z1487,Z1487⟩,⟨Z2581,Z6678,Z2581,Z2581⟩,⟨Z3500,(R Z7736 u30 30),Z3500,Z3500⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R (R (R Z4917 u15 15) u86 86) u120 120),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1805,Z5564,Z1805,Z1805⟩,⟨(R u53 Z2755 53),(R Z6979 u24 24),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z877,(R (R Z4955 u15 15) u103 103),Z877,Z877⟩,⟨(R u68 Z1859 68),(R Z5694 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2819 53),Z7042,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4130 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1153 u24 24),(R (R Z5091 u86 86) u103 103),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2157 u46 46),(R Z6014 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3086 124),(R (R Z7333 u24 24) u30 30),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z525,(R Z4356 u120 120),Z525,Z525⟩,⟨Z1372,(R (R Z5259 u87 87) u103 103),Z1372,Z1372⟩,⟨Z2344,(R Z6450 u24 24),Z2344,Z2344⟩,⟨Z3327,(R Z7640 u24 24),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z688 78),Z4598,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1568,(R Z5443 u103 103),Z1568,Z1568⟩,⟨Z2659,(R Z6781 u24 24),Z2659,Z2659⟩,⟨Z3574,(R (R Z7814 u46 46) u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3837,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,(R Z4994 u15 15),Z940,Z940⟩,⟨Z1924,(R (R Z5728 u103 103) u120 120),Z1924,Z1924⟩,⟨(R u57 Z2928 57),(R Z7107 u24 24),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4190 u87 87),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1265 121),(R (R (R Z5138 u86 86) u103 103) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2215,Z6162,Z2215,Z2215⟩,⟨(R u124 Z3104 124),(R Z7427 u24 24),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u4 Z557 4),Z4414,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1393,(R (R Z5308 u87 87) u120 120),Z1393,Z1393⟩,⟨Z2412,Z6526,Z2412,Z2412⟩,⟨Z3378,(R Z7658 u24 24),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z704 78),(R Z4678 u120 120),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1659,Z5486,Z1659,Z1659⟩,⟨(R u124 Z2707 124),(R Z6839 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3617⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3882,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z990 4),(R (R Z5019 u15 15) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1974 u104 104),(R Z5782 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2951 57),(R Z7157 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4252 u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1311 u30 30),(R Z5171 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2236,Z6294,Z2236,Z2236⟩,⟨Z3197,(R Z7479 u46 46),Z3197,Z3197⟩⟩,⟨⟨Z618,(R Z4498 u120 120),Z618,Z618⟩,⟨Z1459,(R Z5336 u120 120),Z1459,Z1459⟩,⟨(R u48 (R u40 Z2472 40) 48),(R (R Z6568 u30 30) u64 64),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨Z3427,(R (R (R Z7684 u24 24) u46 46) u64 64),Z3427,Z3427⟩⟩,⟨⟨Z747,(R Z4718 u120 120),Z747,Z747⟩,⟨Z1750,(R Z5537 u103 103),Z1750,Z1750⟩,⟨(R u117 Z2740 117),Z6935,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4074 u15 15),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1033 53),(R (R (R Z5062 u86 86) u87 87) u103 103),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5828 u120 120),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u57 Z3013 57),(R Z7235 u24 24),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z436,(R Z4297 u120 120),Z436,Z436⟩,⟨Z1337,(R Z5208 u87 87),Z1337,Z1337⟩,⟨Z2310,(R Z6354 u24 24),Z2310,Z2310⟩,⟨Z3244,(R Z7561 u46 46),Z3244,Z3244⟩⟩,⟨⟨Z638,(R (R Z4540 u103 103) u120 120),Z638,Z638⟩,⟨Z1498,(R Z5386 u120 120),Z1498,Z1498⟩,⟨Z2601,(R Z6694 u46 46),Z2601,Z2601⟩,⟨Z3527,(R (R Z7744 u30 30) u46 46),Z3527,Z3527⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R Z4926 u15 15) u87 87) u103 103),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1816 u103 103),(R Z5577 u120 120),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2759 53),(R Z6992 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z888,(R Z4964 u15 15),Z888,Z888⟩,⟨Z1871,(R Z5703 u120 120),Z1871,Z1871⟩,⟨(R u117 Z2843 117),(R Z7056 u24 24),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4148 u86 86) u103 103),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R Z5104 u86 86) u103 103),(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R (R Z1231 u86 86) u87 87) u120 120)⟩,⟨(R Z2162 u46 46),(R Z6061 u30 30),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z3091 124),(R (R Z7339 u24 24) u46 46),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z535,Z4367,Z535,Z535⟩,⟨Z1377,(R (R (R Z5264 u87 87) u103 103) u120 120),Z1377,Z1377⟩,⟨Z2382,(R Z6458 u24 24),Z2382,Z2382⟩,⟨Z3339,(R (R Z7644 u24 24) u30 30),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z692 78),(R Z4606 u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1592,Z5452,Z1592,Z1592⟩,⟨Z2665,(R Z6806 u24 24),Z2665,Z2665⟩,⟨Z3586,(R Z7843 u46 46),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3861,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z958,(R Z5001 u15 15),Z958,Z958⟩,⟨(R u40 Z1937 40),(R Z5742 u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2932 121),(R Z7113 u24 24),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z333 u87 87) u103 103),(R (R Z4210 u87 87) u103 103),(R (R Z333 u87 87) u103 103),(R (R Z333 u87 87) u103 103)⟩,⟨(R u121 Z1274 121),(R (R (R Z5144 u86 86) u103 103) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2220,(R Z6194 u30 30),Z2220,Z2220⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7432 u24 24),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4471 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1399 32),Z5315,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2439,(R Z6537 u30 30),Z2439,Z2439⟩,⟨Z3386,(R Z7664 u24 24),Z3386,Z3386⟩⟩,⟨⟨Z735,Z4690,Z735,Z735⟩,⟨(R u65 Z1694 65),(R Z5499 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2724 53),(R Z6852 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3886,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R (R Z5032 u15 15) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u40 Z1981 40),(R Z5792 u120 120),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u57 Z2955 57),(R Z7190 u24 24),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4267,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1317,(R Z5186 u86 86),Z1317,Z1317⟩,⟨Z2240,(R Z6309 u30 30),Z2240,Z2240⟩,⟨Z3204,(R (R Z7502 u24 24) u30 30),Z3204,Z3204⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4510,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R Z1471 u30 30),Z5358,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6614 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3445,(R Z7692 u30 30),Z3445,Z3445⟩⟩,⟨⟨Z751,(R (R (R Z4904 u15 15) u86 86) u87 87),Z751,Z751⟩,⟨(R Z1763 u106 106),(R Z5542 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2745 117),Z6964,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4084 u15 15) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),(R (R Z5072 u86 86) u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2086 57),(R Z5858 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7253 u30 30) u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z461 u14 14),Z4306,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1341,(R (R Z5218 u87 87) u120 120),Z1341,Z1341⟩,⟨(R Z2320 u46 46),(R Z6386 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3256,(R Z7570 u24 24),Z3256,Z3256⟩⟩,⟨⟨Z644,(R Z4551 u103 103),Z644,Z644⟩,⟨(R u78 Z1536 78),Z5406,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2608,(R Z6710 u64 64),Z2608,Z2608⟩,⟨Z3533,(R Z7760 u30 30),Z3533,Z3533⟩⟩,⟨⟨Z833,(R (R Z4931 u15 15) u87 87),Z833,Z833⟩,⟨(R u40 (R u4 Z1825 4) 40),(R Z5654 u103 103),(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u53 Z2763 53),Z7009,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3763,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R (R Z4942 u15 15) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1834 4),(R Z5662 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2806,Z7028,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z180 1),(R Z4104 u15 15),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1099 u24 24),(R (R Z5078 u86 86) u106 106),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u121 Z2125 121),(R Z5871 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3038 121),(R Z7286 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4336,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1348,(R Z5234 u87 87),Z1348,Z1348⟩,⟨Z2326,(R Z6409 u30 30),Z2326,Z2326⟩,⟨Z3263,Z7615,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z681 78),(R Z4567 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1555 32),(R Z5414 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2622,Z6734,Z2622,Z2622⟩,⟨Z3540,(R Z7787 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z915 u86 86),(R Z4970 u15 15),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u53 Z1891 53),(R (R Z5715 u103 103) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2917 57),Z7077,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4169 u86 86),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1239 57),(R Z5114 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,Z6110,Z2196,Z2196⟩,⟨(R u124 Z3097 124),Z7403,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z544,Z4392,Z544,Z544⟩,⟨Z1386,(R Z5277 u87 87),Z1386,Z1386⟩,⟨Z2401,(R (R Z6490 u24 24) u64 64),Z2401,Z2401⟩,⟨Z3355,(R (R Z7650 u24 24) u30 30),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z697 78),Z4629,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R Z5460 u103 103) u120 120),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R Z2690 u60 60),(R Z6822 u24 24),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3875,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z969 u87 87),(R (R Z5007 u15 15) u103 103),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1967,(R (R Z5749 u103 103) u120 120),Z1967,Z1967⟩,⟨(R u121 Z2938 121),Z7123,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4224 u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1282,(R Z5157 u86 86),Z1282,Z1282⟩,⟨Z2226,Z6234,Z2226,Z2226⟩,⟨Z3158,(R Z7448 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z581 68),(R Z4476 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u124 Z1424 124),Z5325,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z6550 u30 30),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3415,(R Z7671 u24 24),Z3415,Z3415⟩⟩,⟨⟨Z740,Z4701,Z740,Z740⟩,⟨Z1712,(R Z5521 u103 103),Z1712,Z1712⟩,⟨(R u53 Z2731 53),(R Z6900 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3958 u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1015 68),(R (R Z5047 u15 15) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1992,(R Z5807 u120 120),Z1992,Z1992⟩,⟨(R u121 Z2977 121),(R Z7211 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4278,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1326,(R (R Z5197 u87 87) u103 103),Z1326,Z1326⟩,⟨(R u48 Z2249 48),Z6330,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3211,(R (R Z7511 u24 24) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z629 78),(R Z4521 u103 103),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1478,(R (R Z5369 u103 103) u120 120),Z1478,Z1478⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6646,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3491,(R Z7727 u46 46),Z3491,Z3491⟩⟩,⟨⟨Z756,(R (R (R Z4911 u15 15) u86 86) u106 106),Z756,Z756⟩,⟨Z1787,(R Z5555 u120 120),Z1787,Z1787⟩,⟨(R u117 Z2752 117),(R Z6974 u24 24),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z869,(R Z4951 u15 15),Z869,Z869⟩,⟨(R u68 Z1848 68),Z5681,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2810 53),(R Z7035 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z188 1),(R (R Z4122 u86 86) u87 87),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1146,(R Z5087 u86 86),Z1146,Z1146⟩,⟨Z2145,(R Z5989 u30 30),Z2145,Z2145⟩,⟨(R u124 Z3083 124),Z7299,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z515 u15 15),Z4350,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1368,(R (R Z5254 u87 87) u120 120),Z1368,Z1368⟩,⟨Z2336,Z6438,Z2336,Z2336⟩,⟨Z3319,(R Z7636 u24 24),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z685 78),(R Z4584 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1562 32),Z5423,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2639,(R Z6752 u24 24),Z2639,Z2639⟩,⟨Z3568,Z7800,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z928,(R Z4977 u15 15),Z928,Z928⟩,⟨(R u117 Z1907 117),(R (R Z5721 u103 103) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2922 57),(R Z7085 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4185 u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u57 Z1248 57),(R Z5133 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,Z6150,Z2212,Z2212⟩,⟨(R u124 Z3101 124),(R (R Z7424 u24 24) u30 30),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4402,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1390,(R Z5301 u87 87),Z1390,Z1390⟩,⟨(R u48 Z2406 48),(R Z6494 u30 30),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3373,(R Z7655 u24 24),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z701 78),Z4644,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5469 u106 106) u120 120),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2696,(R Z6827 u24 24),Z2696,Z2696⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3879,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z5015 u15 15) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1971 u104 104),(R (R Z5775 u106 106) u120 120),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2944 121),(R Z7134 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4238 u87 87) u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1302,(R Z5164 u86 86),Z1302,Z1302⟩,⟨Z2233,Z6274,Z2233,Z2233⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7458,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4490,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u124 Z1436 124),(R Z5330 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u48 (R u40 Z2459 40) 48),(R Z6561 u30 30),(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,⟨Z3422,(R (R Z7681 u24 24) u64 64),Z3422,Z3422⟩⟩,⟨⟨Z744,Z4708,Z744,Z744⟩,⟨Z1735,(R (R Z5532 u103 103) u106 106),Z1735,Z1735⟩,⟨(R u117 Z2737 117),Z6910,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4054 u15 15) u87 87),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1027 53),(R (R Z5057 u86 86) u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5824 u120 120),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u57 Z3010 57),(R Z7229 u24 24),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4291,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1331,(R (R Z5204 u87 87) u120 120),Z1331,Z1331⟩,⟨(R u124 Z2278 124),(R Z6346 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3235 u64 64),(R (R Z7530 u30 30) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4535 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1495,(R (R Z5378 u106 106) u120 120),Z1495,Z1495⟩,⟨Z2582,Z6682,Z2582,Z2582⟩,⟨Z3501,(R (R Z7737 u30 30) u46 46),Z3501,Z3501⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R (R Z4922 u15 15) u87 87),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R Z1813 u103 103),Z5565,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2756 53),(R Z6980 u24 24),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z879,(R (R Z4956 u15 15) u106 106),Z879,Z879⟩,⟨(R u68 Z1860 68),Z5697,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2820 53),Z7048,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4133 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1154 u24 24),(R (R Z5098 u86 86) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2158 u46 46),Z6018,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3088 124),(R Z7334 u24 24),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z529,Z4362,Z529,Z529⟩,⟨Z1373,(R (R Z5260 u87 87) u103 103),Z1373,Z1373⟩,⟨Z2345,(R (R Z6453 u24 24) u30 30),Z2345,Z2345⟩,⟨Z3331,(R Z7641 u24 24),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z689 78),Z4600,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1571,(R Z5444 u106 106),Z1571,Z1571⟩,⟨Z2660,Z6782,Z2660,Z2660⟩,⟨Z3577,Z7824,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3840,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z941,(R Z4996 u15 15),Z941,Z941⟩,⟨(R u40 Z1928 40),(R Z5731 u103 103),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z2929 57),(R (R Z7108 u24 24) u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4194 u87 87),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u121 Z1268 121),(R (R Z5139 u86 86) u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2216,(R Z6166 u64 64),Z2216,Z2216⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7429 u24 24),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4418,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1394,(R (R Z5309 u87 87) u120 120),Z1394,Z1394⟩,⟨Z2413,(R Z6530 u64 64),Z2413,Z2413⟩,⟨Z3382,(R (R Z7659 u24 24) u64 64),Z3382,Z3382⟩⟩,⟨⟨Z732,(R Z4680 u120 120),Z732,Z732⟩,⟨(R u1 Z1663 1),(R Z5495 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2715 u120 120),(R Z6840 u30 30),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3619⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3883,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u68 Z999 68),(R Z5024 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1975,(R (R Z5784 u106 106) u120 120),Z1975,Z1975⟩,⟨(R u57 Z2952 57),(R Z7166 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4253,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1313 u30 30),(R (R Z5179 u86 86) u120 120),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2237,Z6298,Z2237,Z2237⟩,⟨Z3199,(R Z7483 u46 46),Z3199,Z3199⟩⟩,⟨⟨Z619,(R Z4500 u120 120),Z619,Z619⟩,⟨Z1464,Z5339,Z1464,Z1464⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6582,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3430,(R Z7685 u24 24),Z3430,Z3430⟩⟩,⟨⟨Z748,(R Z4720 u120 120),Z748,Z748⟩,⟨(R Z1760 u106 106),(R (R Z5538 u103 103) u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2741 117),(R Z6936 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4077 u15 15) u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z5063 u86 86) u87 87) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5833 u120 120),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u57 Z3014 57),(R (R Z7237 u24 24) u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z440,(R Z4298 u120 120),Z440,Z440⟩,⟨Z1338,(R Z5210 u87 87),Z1338,Z1338⟩,⟨(R Z2316 u46 46),Z6358,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3245,(R Z7567 u24 24),Z3245,Z3245⟩⟩,⟨⟨Z639,(R Z4546 u103 103),Z639,Z639⟩,⟨Z1499,(R Z5393 u120 120),Z1499,Z1499⟩,⟨Z2602,(R (R Z6700 u46 46) u64 64),Z2602,Z2602⟩,⟨Z3528,(R Z7749 u30 30),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4927 u15 15) u87 87) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u103 103),(R Z5582 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2760 53),(R Z6996 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3801,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z899,(R Z4965 u15 15),Z899,Z899⟩,⟨(R u53 Z1874 53),(R Z5704 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u40 Z2865 40),(R Z7067 u64 64),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4149 u86 86) u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R (R Z5105 u86 86) u106 106),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z2189,(R Z6062 u30 30),Z2189,Z2189⟩,⟨(R u124 Z3092 124),(R (R Z7342 u24 24) u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z538,Z4368,Z538,Z538⟩,⟨Z1378,(R (R Z5266 u87 87) u103 103),Z1378,Z1378⟩,⟨(R u78 Z2383 78),(R Z6462 u24 24),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3341,(R (R Z7645 u24 24) u30 30),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z693 78),(R Z4608 u120 120),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1595,Z5453,Z1595,Z1595⟩,⟨Z2666,(R Z6818 u24 24),Z2666,Z2666⟩,⟨Z3587,(R (R Z7845 u46 46) u64 64),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z964 u87 87),(R (R (R Z5002 u15 15) u103 103) u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z1949 u46 46),(R (R Z5743 u103 103) u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2933 121),(R (R Z7114 u24 24) u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z334,(R (R Z4212 u87 87) u103 103),Z334,Z334⟩,⟨(R u121 Z1276 121),(R (R Z5146 u86 86) u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2221,Z6206,Z2221,Z2221⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7433 u24 24) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4472 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1405 32),(R Z5316 u103 103),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2440,(R Z6538 u30 30),Z2440,Z2440⟩,⟨Z3388,(R Z7665 u24 24),Z3388,Z3388⟩⟩,⟨⟨Z736,(R Z4693 u120 120),Z736,Z736⟩,⟨(R u65 Z1698 65),Z5502,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2725 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3907 u87 87),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),(R Z5035 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u40 Z1982 40),Z5794,(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u57 Z2956 57),Z7191,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4270 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1319,(R (R Z5189 u86 86) u120 120),Z1319,Z1319⟩,⟨Z2241,(R Z6310 u30 30),Z2241,Z2241⟩,⟨Z3205,(R Z7503 u24 24),Z3205,Z3205⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4513 u103 103) u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1472 u30 30),(R Z5359 u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6626 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3446,(R Z7694 u30 30),Z3446,Z3446⟩⟩,⟨⟨Z752,(R (R Z4905 u15 15) u86 86),Z752,Z752⟩,⟨(R Z1764 u106 106),(R (R Z5547 u106 106) u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2747 117),Z6968,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4088 u15 15),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5073 u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u57 Z2089 57),(R Z5859 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7254 u30 30),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z462 u14 14),Z4310,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1342,(R Z5221 u87 87),Z1342,Z1342⟩,⟨Z2321,Z6394,Z2321,Z2321⟩,⟨Z3257,(R (R Z7574 u24 24) u46 46),Z3257,Z3257⟩⟩,⟨⟨Z645,(R Z4552 u103 103),Z645,Z645⟩,⟨(R u78 Z1545 78),Z5407,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2609,Z6716,Z2609,Z2609⟩,⟨Z3534,(R (R Z7763 u30 30) u46 46),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4932 u15 15) u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),(R Z5655 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2784 117),Z7013,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3775,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z4943 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 (R u4 Z1836 4) 40),(R Z5666 u106 106),(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u53 Z2807 53),(R Z7030 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4106 u15 15) u120 120),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5079 u86 86),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u121 Z2126 121),(R Z5914 u30 30),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3039 121),(R Z7288 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z493,Z4340,Z493,Z493⟩,⟨Z1349,(R (R Z5247 u87 87) u103 103),Z1349,Z1349⟩,⟨Z2328,(R Z6410 u30 30),Z2328,Z2328⟩,⟨(R u124 Z3291 124),(R (R Z7633 u24 24) u30 30),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4569 u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1557 32),Z5417,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2623,(R Z6736 u24 24),Z2623,Z2623⟩,⟨Z3563,Z7788,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z916 u86 86),(R Z4971 u15 15),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1893,(R (R Z5716 u103 103) u106 106),Z1893,Z1893⟩,⟨(R u57 Z2918 57),Z7079,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4174 u86 86) u120 120),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1242 57),(R (R Z5127 u86 86) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R Z6122 u24 24),Z2198,Z2198⟩,⟨(R u124 Z3098 124),Z7409,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z545,Z4397,Z545,Z545⟩,⟨Z1387,(R Z5280 u87 87),Z1387,Z1387⟩,⟨(R u48 Z2402 48),(R (R Z6491 u24 24) u64 64),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3357,(R (R (R Z7651 u24 24) u30 30) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z698 78),Z4632,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5462 u103 103),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R Z2691 u60 60),(R Z6824 u24 24),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3876,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,(R (R (R Z5008 u15 15) u103 103) u120 120),Z970,Z970⟩,⟨Z1968,(R Z5752 u103 103),Z1968,Z1968⟩,⟨(R u121 Z2939 121),(R Z7127 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),(R Z4230 u87 87),(R u40 (R u4 Z347 4) 40),(R u40 (R u4 Z347 4) 40)⟩,⟨Z1288,(R Z5160 u86 86),Z1288,Z1288⟩,⟨Z2228,Z6249,Z2228,Z2228⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7449 u30 30) u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4478,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u124 Z1429 124),Z5326,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2450 u112 112),(R (R Z6553 u30 30) u46 46),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3417,(R (R Z7672 u24 24) u64 64),Z3417,Z3417⟩⟩,⟨⟨Z741,Z4702,Z741,Z741⟩,⟨Z1720,Z5526,Z1720,Z1720⟩,⟨(R u53 Z2732 53),Z6902,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4049 u15 15) u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1016 68),(R Z5049 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1995,Z5809,Z1995,Z1995⟩,⟨(R u121 Z2979 121),Z7220,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4280,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,(R Z5199 u87 87),Z1328,Z1328⟩,⟨(R u48 Z2253 48),(R Z6334 u46 46),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3232 u64 64),(R Z7522 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4523 u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1479,(R Z5371 u103 103),Z1479,Z1479⟩,⟨Z2560,(R Z6673 u46 46),Z2560,Z2560⟩,⟨Z3495,(R (R Z7729 u46 46) u64 64),Z3495,Z3495⟩⟩,⟨⟨Z757,(R (R Z4913 u15 15) u86 86),Z757,Z757⟩,⟨Z1788,Z5560,Z1788,Z1788⟩,⟨Z2753,(R Z6975 u24 24),Z2753,Z2753⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z871,(R Z4952 u15 15),Z871,Z871⟩,⟨(R u68 Z1853 68),(R Z5683 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2817 53),(R Z7036 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4125 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1150 u24 24),(R Z5088 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2151,(R Z5990 u30 30),Z2151,Z2151⟩,⟨(R u124 Z3084 124),Z7302,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z517,Z4352,Z517,Z517⟩,⟨Z1369,(R Z5257 u87 87),Z1369,Z1369⟩,⟨Z2339,Z6442,Z2339,Z2339⟩,⟨Z3321,(R Z7638 u24 24),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z686 78),(R Z4588 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1564,(R Z5427 u120 120),Z1564,Z1564⟩,⟨Z2649,(R Z6767 u24 24),Z2649,Z2649⟩,⟨Z3569,Z7801,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3833,Z35,Z35⟩,⟨Z935,(R Z4978 u15 15),Z935,Z935⟩,⟨(R u117 Z1914 117),(R Z5724 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2926 57),(R Z7095 u24 24),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z281,(R Z4186 u86 86),Z281,Z281⟩,⟨(R u57 Z1253 57),(R (R Z5134 u86 86) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2213,(R Z6154 u46 46),Z2213,Z2213⟩,⟨(R u124 Z3102 124),(R Z7425 u24 24),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4406 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1391,(R Z5302 u87 87),Z1391,Z1391⟩,⟨(R u48 Z2407 48),Z6498,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3375,(R (R Z7656 u24 24) u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z702 78),Z4648,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),(R Z5477 u120 120),(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64)⟩,⟨(R u124 Z2701 124),(R (R Z6828 u24 24) u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3880,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5016 u15 15) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1972 u104 104),(R Z5778 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2945 121),(R Z7141 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4246 u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1309 u30 30),(R (R Z5168 u86 86) u120 120),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2234,(R Z6289 u64 64),Z2234,Z2234⟩,⟨(R (R Z3183 u30 30) u46 46),Z7466,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u68 Z592 68),Z4491,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1441 u96 96),Z5332,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u48 Z2461 48),(R Z6562 u30 30),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3424,(R (R Z7682 u24 24) u46 46),Z3424,Z3424⟩⟩,⟨⟨Z745,(R Z4714 u120 120),Z745,Z745⟩,⟨Z1736,(R Z5533 u103 103),Z1736,Z1736⟩,⟨(R u117 Z2738 117),(R Z6916 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4058 u15 15),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1030 53),(R (R Z5058 u86 86) u87 87),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5826,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u57 Z3011 57),(R Z7230 u24 24),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4293,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1335,(R Z5206 u87 87),Z1335,Z1335⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6348 u64 64),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3237,(R Z7535 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z635 78),(R Z4536 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1496,(R Z5381 u106 106),Z1496,Z1496⟩,⟨Z2585,(R Z6686 u64 64),Z2585,Z2585⟩,⟨Z3505,(R Z7738 u30 30),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z785 78),(R (R Z4923 u15 15) u87 87),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1814 u103 103),(R Z5573 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2757 53),(R (R Z6981 u24 24) u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,(R Z4958 u15 15),Z882,Z882⟩,⟨(R u68 Z1864 68),(R Z5698 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2821 53),(R Z7052 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4134 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R Z5101 u86 86),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R Z2159 u46 46),(R Z6026 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3089 124),(R Z7335 u24 24),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z531,Z4364,Z531,Z531⟩,⟨Z1374,(R (R Z5262 u87 87) u103 103),Z1374,Z1374⟩,⟨Z2346,(R (R Z6454 u24 24) u30 30),Z2346,Z2346⟩,⟨Z3335,(R (R Z7642 u24 24) u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u78 Z690 78),Z4601,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1579 u15 15),Z5448,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2661,(R Z6783 u30 30),Z2661,Z2661⟩,⟨Z3582,(R Z7827 u46 46),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3841,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z942,(R Z4997 u15 15),Z942,Z942⟩,⟨Z1931,(R (R Z5739 u103 103) u120 120),Z1931,Z1931⟩,⟨(R u121 Z2930 121),(R Z7109 u24 24),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R Z4198 u87 87),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨(R u121 Z1270 121),(R (R Z5140 u86 86) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,Z6174,Z2217,Z2217⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7430 u24 24) u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4469 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1395 32),(R Z5312 u87 87),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2415,(R Z6533 u30 30),Z2415,Z2415⟩,⟨Z3384,(R Z7660 u24 24),Z3384,Z3384⟩⟩,⟨⟨Z733,Z4686,Z733,Z733⟩,⟨(R u65 Z1689 65),Z5497,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2721 53),(R Z6843 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3884,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),(R (R Z5025 u15 15) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1976 u104 104),(R (R Z5785 u106 106) u120 120),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2953 57),(R (R Z7169 u46 46) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z384 u104 104),Z4258,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1315,(R Z5182 u86 86),Z1315,Z1315⟩,⟨Z2238,(R Z6302 u24 24),Z2238,Z2238⟩,⟨Z3200,(R (R Z7485 u46 46) u64 64),Z3200,Z3200⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4505,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1469 u30 30),(R Z5352 u103 103),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6590,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3441,(R (R Z7686 u24 24) u64 64),Z3441,Z3441⟩⟩,⟨⟨Z749,Z4730,Z749,Z749⟩,⟨Z1761,(R Z5540 u103 103),Z1761,Z1761⟩,⟨(R u117 Z2742 117),Z6937,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4079 u15 15) u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1041 53),(R (R Z5064 u86 86) u87 87),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u40 Z2053 40),(R Z5834 u120 120),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u57 Z3015 57),(R Z7250 u30 30),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z450,(R Z4299 u120 120),Z450,Z450⟩,⟨Z1339,(R (R Z5211 u87 87) u103 103),Z1339,Z1339⟩,⟨(R Z2318 u46 46),(R Z6361 u30 30),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3246,(R (R Z7568 u24 24) u30 30),Z3246,Z3246⟩⟩,⟨⟨Z640,(R Z4548 u103 103),Z640,Z640⟩,⟨(R u78 Z1532 78),Z5396,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2605,Z6702,Z2605,Z2605⟩,⟨Z3530,(R Z7751 u30 30),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4928 u15 15) u87 87),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,(R Z5583 u120 120),Z1818,Z1818⟩,⟨(R u53 Z2761 53),(R (R Z6997 u30 30) u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3803,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z911 u86 86),(R Z4967 u15 15),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u53 Z1879 53),(R (R Z5708 u103 103) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2881 u24 24) u64 64),(R Z7070 u24 24),(R (R Z2881 u24 24) u64 64),(R (R Z2881 u24 24) u64 64)⟩⟩,⟨⟨Z225,(R Z4154 u86 86),Z225,Z225⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5106 u86 86),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2190,(R Z6086 u46 46),Z2190,Z2190⟩,⟨(R u124 Z3094 124),(R Z7357 u30 30),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z540,Z4374,Z540,Z540⟩,⟨Z1379,(R (R Z5267 u87 87) u103 103),Z1379,Z1379⟩,⟨(R u78 Z2384 78),(R Z6474 u24 24),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3351,(R (R Z7647 u24 24) u30 30),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z694 78),Z4616,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1598,(R Z5455 u103 103),Z1598,Z1598⟩,⟨Z2667,(R (R Z6819 u24 24) u30 30),Z2667,Z2667⟩,⟨Z3589,(R Z7849 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z966 u87 87),(R (R Z5003 u15 15) u103 103),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1955,(R Z5745 u103 103),Z1955,Z1955⟩,⟨(R u121 Z2934 121),(R Z7115 u24 24),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4214 u87 87) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1277 121),(R (R Z5147 u86 86) u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2222,Z6214,Z2222,Z2222⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7434 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4473 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1406 32),Z5321,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2443,(R Z6541 u30 30),Z2443,Z2443⟩,⟨Z3390,(R (R Z7666 u24 24) u64 64),Z3390,Z3390⟩⟩,⟨⟨Z737,(R Z4694 u120 120),Z737,Z737⟩,⟨(R u65 Z1700 65),(R Z5504 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2726 53),Z6886,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3930 u103 103),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),(R (R Z5043 u15 15) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u40 Z1984 40),Z5795,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7192 u30 30),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4272 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1320,(R Z5192 u86 86),Z1320,Z1320⟩,⟨Z2242,Z6314,Z2242,Z2242⟩,⟨Z3206,(R Z7504 u24 24),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4515 u103 103) u106 106),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1474,Z5362,Z1474,Z1474⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6634,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3481,(R Z7701 u46 46),Z3481,Z3481⟩⟩,⟨⟨Z753,(R (R Z4907 u15 15) u86 86),Z753,Z753⟩,⟨Z1765,(R Z5550 u106 106),Z1765,Z1765⟩,⟨(R u117 Z2748 117),(R Z6970 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4092 u15 15),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1082,(R Z5074 u86 86),Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R Z5864 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7261 u46 46),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R Z466 u14 14),Z4314,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1343,(R Z5223 u87 87),Z1343,Z1343⟩,⟨Z2322,(R Z6398 u64 64),Z2322,Z2322⟩,⟨Z3258,(R Z7576 u24 24),Z3258,Z3258⟩⟩,⟨⟨Z651,(R Z4556 u106 106),Z651,Z651⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5408 u120 120),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2610,(R Z6719 u24 24),Z2610,Z2610⟩,⟨Z3536,(R (R Z7768 u30 30) u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4933 u15 15) u87 87) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1828 4),(R Z5657 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2785 117),(R Z7015 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28330 ok28330)
