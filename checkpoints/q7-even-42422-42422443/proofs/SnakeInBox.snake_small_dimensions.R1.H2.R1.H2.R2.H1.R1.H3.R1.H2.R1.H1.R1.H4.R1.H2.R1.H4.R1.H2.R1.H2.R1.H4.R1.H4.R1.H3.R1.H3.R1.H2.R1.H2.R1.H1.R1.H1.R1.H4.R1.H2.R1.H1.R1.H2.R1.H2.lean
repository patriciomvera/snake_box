import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s29128 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 8412526037914533249156) (lf 1135032461027147876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044291) (lf 8486529212276024311894) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389501005) (lf 6493974571253223391252) (lf 8389501005) (lf 8389501005))) (node (node (lf 7379454317793767374980) (lf 98965106884660) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288653839) (lf 1135001672419770412) (lf 3288653839) (lf 3288653839)) (node (lf 44535523106831) (lf 1022424877485293588) (lf 44535523106831) (lf 44535523106831)) (node (lf 729145) (lf 7969786161343779700768) (lf 729145) (lf 729145))) (node (node (lf 10134659219) (lf 1035941173053407310) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 837769593765707830) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038389123694614) (lf 1022421580829409328) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3162391) (lf 855785090444673080) (lf 3162391) (lf 3162391))) (node (node (lf 12550660251) (lf 1144008873956327468) (lf 12550660251) (lf 12550660251)) (node (lf 516151) (lf 1135009369001164858) (lf 516151) (lf 516151)) (node (lf 811075) (lf 792710506405560332) (lf 811075) (lf 811075)) (lf 3457359))) (node (node (node (lf 1335431) (lf 94568604295212) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 810742498443296812) (lf 1384489) (lf 1384489)) (node (lf 663625) (lf 9298194966416557129828) (lf 663625) (lf 663625)) (node (lf 909415) (lf 1153025968144105492) (lf 909415) (lf 909415))) (node (node (lf 7453250302387237781643) (lf 837769595174993974) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 925745) (lf 7896044232040197341236) (lf 925745) (lf 925745)) (node (lf 1071971074416656526) (lf 1022435872735952918) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 139105000128748) (lf 936836689597956128) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 12147925139) (lf 139647037456468) (lf 12147925139) (lf 12147925139)) (node (lf 135801968320663) (lf 8412697182392592056374) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385289) (lf 936849884207251512) (lf 5973385289) (lf 5973385289)) (node (lf 3195173) (lf 140749837156408) (lf 3195173) (lf 3195173))) (node (node (lf 87971266199692) (lf 963870386419318838) (lf 87971266199692) (lf 87971266199692)) (node (lf 1144019321196298398) (lf 8412697194487219961932) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 108203214782563297027211302) (lf 666610816484802574) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342681))) (node (node (node (lf 1613957) (lf 138549069316101) (lf 1613957) (lf 1613957)) (node (lf 828759099802173604) (lf 9297996777246626889772) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14698520779) (lf 1022421578413490188) (lf 14698520779) (lf 14698520779)) (node (lf 2007267) (lf 6789194535126662774806) (lf 2007267) (lf 2007267))) (node (node (lf 113810124955787) (lf 927843786745823290) (lf 113810124955787) (lf 113810124955787)) (node (lf 3959840803) (lf 8043708256622689763380) (lf 3959840803) (lf 3959840803)) (node (lf 1728595) (lf 1022413883174158368) (lf 1728595) (lf 1728595)) (node (lf 17249059068) (lf 1153022670817132582) (lf 17249059068) (lf 17249059068))) (node (node (lf 7896026205551489900678) (lf 1035953267681312868) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717040857256) (lf 8486421110491804434490) (lf 101717040857256) (lf 101717040857256)) (node (lf 137453652033690) (lf 140752723673156) (lf 137453652033690) (lf 137453652033690)) (node (lf 3424565) (lf 140750642446404) (lf 3424565) (lf 3424565))) (node (node (lf 720663361889681550) (lf 963882481047224396) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14161584323) (lf 8486466157483194499150) (lf 14161584323) (lf 14161584323)) (node (lf 909421) (lf 747675609777618958) (lf 909421) (lf 909421)) (lf 3457381))) (node (node (node (lf 598041) (lf 981879285827190828) (lf 598041) (lf 598041)) (node (lf 3288702989) (lf 1135001672419541036) (lf 3288702989) (lf 3288702989)) (node (lf 100344827939109294114947084) (lf 1022418280012775438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974935) (lf 1153035863883120662) (lf 974935) (lf 974935))) (node (node (lf 5436219409) (lf 112159112200268) (lf 5436219409) (lf 5436219409)) (node (lf 31339638464533) (lf 9298140896832749518900) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133264076869) (lf 936838890701586468) (lf 51133264076869) (lf 51133264076869)) (node (lf 3326217) (lf 7969876242132420296752) (lf 3326217) (lf 3326217))) (node (node (lf 14563877015) (lf 138546787516423) (lf 14563877015) (lf 14563877015)) (node (lf 1126002723126591642) (lf 8412679170193105797178) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1576312102422495310) (lf 17180680286) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3178821) (lf 140751984640088) (lf 3178821) (lf 3178821))) (node (node (lf 11476983971) (lf 125354929586260) (lf 11476983971) (lf 11476983971)) (node (lf 1026930679425286276) (lf 1144031961552699476) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958115) (lf 1153029266276384782) (lf 1958115) (lf 1958115)) (lf 3359091)))) (node (node (node (node (lf 548871) (lf 3539325) (lf 548871) (lf 548871)) (node (lf 3691307043) (lf 138549069316208) (lf 3691307043) (lf 3691307043)) (node (lf 8486466154191170060422) (lf 1135024762163953750) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676941) (lf 6493992585651732906004) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812062219) (lf 1026919680013271092) (lf 1812062219) (lf 1812062219)) (node (lf 4228177935) (lf 7600878312461798129716) (lf 4228177935) (lf 4228177935)) (node (lf 100949364581849158054887438) (lf 1022435872601735188) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1007707) (lf 7010591498306157215776) (lf 1007707) (lf 1007707))) (node (node (lf 10403111059) (lf 1144027564110495822) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407757334) (lf 8043699250522946633782) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 1022435874480783408) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293463) (lf 882806688208945208) (lf 3293463) (lf 3293463))) (node (node (lf 12550627467) (lf 927840489888661556) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705591) (lf 8043708269816829296716) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859779) (lf 7674701295563557027852) (lf 1859779) (lf 1859779)) (lf 3260753))) (node (node (node (lf 1597579) (lf 112160790339660) (lf 1597579) (lf 1597579)) (node (lf 335911) (lf 8043600165833586163756) (lf 335911) (lf 335911)) (node (lf 14564270279) (lf 9372081021903331885156) (lf 14564270279) (lf 14564270279)) (node (lf 17114718439) (lf 936830092662407188) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797121270128132100) (lf 927841587722567734) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318323159184) (lf 837768494254080052) (lf 97318323159184) (lf 97318323159184)) (node (lf 62127843434573) (lf 1022405086678351898) (lf 62127843434573) (lf 62127843434573)) (node (lf 14093884496544902398014) (lf 140748226543648) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10256632912558071889926) (lf 117656804786262) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653868811560468630) (lf 8486529194683838267446) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384921) (lf 124806918553656) (lf 14564384921) (lf 14564384921)) (node (lf 3162407) (lf 936853182406590526) (lf 3162407) (lf 3162407))) (node (node (lf 10335977612) (lf 1135007172259708982) (lf 10335977612) (lf 10335977612)) (node (lf 4228325425) (lf 1026932872743518284) (lf 4228325425) (lf 4228325425)) (node (lf 1108016365720846502) (lf 675618015739559950) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3473755))) (node (node (node (lf 319495) (lf 139648581017726) (lf 319495) (lf 319495)) (node (lf 352291) (lf 7896125292435443646508) (lf 352291) (lf 352291)) (node (lf 13893197963) (lf 1022435872064864268) (lf 13893197963) (lf 13893197963)) (node (lf 2023635) (lf 7305739397988488773654) (lf 2023635) (lf 2023635))) (node (node (lf 927828394321764486) (lf 963872583764852794) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12550840499) (lf 9298086853637220974644) (lf 12550840499) (lf 12550840499)) (node (lf 5704933395) (lf 1022431475360464928) (lf 5704933395) (lf 5704933395)) (node (lf 3260675) (lf 936839988267057190) (lf 3260675) (lf 3260675))) (node (node (lf 2214797335) (lf 1135032459349426276) (lf 2214797335) (lf 2214797335)) (node (lf 101716906541208) (lf 927843783457488954) (lf 101716906541208) (lf 101716906541208)) (node (lf 51133398294605) (lf 124807858077766) (lf 51133398294605) (lf 51133398294605)) (node (lf 3473719) (lf 936857580453101638) (lf 3473719) (lf 3473719))) (node (node (lf 1318945) (lf 112160790151244) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 9298140911126400680014) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909411) (lf 792711606051405838) (lf 909411) (lf 909411)) (lf 3539303))) (node (node (node (lf 1384583) (lf 94566926385196) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 9298122878036193493036) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 1022431474152505358) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523800631) (lf 6789194537325686030362) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940559) (lf 1035940073407561804) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740181) (lf 9298185932829023305780) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544200349672429731908) (lf 1022413883576811558) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3260685) (lf 891809489551409200) (lf 3260685) (lf 3260685))) (node (node (lf 12416458905) (lf 1144052852743716988) (lf 12416458905) (lf 12416458905)) (node (lf 1024059) (lf 9371909862027747311674) (lf 1024059) (lf 1024059)) (node (lf 17248755921) (lf 1152999579327774732) (lf 17248755921) (lf 17248755921)) (lf 3293509)) (node (node (lf 55528894341157) (lf 139648580960340) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834058006599) (lf 1135026961187029076) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859755) (lf 891790797853736974) (lf 1859755) (lf 1859755)) (lf 3506547)))) (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (node (lf 127004935774371) (lf 6862999537914772619308) (lf 127004935774371) (lf 127004935774371)) (node (lf 4899528773) (lf 1026940569324912730) (lf 4899528773) (lf 4899528773)) (node (lf 15906480301) (lf 7010591491709087449108) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403029131) (lf 98964972896308) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567661928462) (lf 8412535051706494795828) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 114912858300559) (lf 1022401787874983958) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056411) (lf 1153022670414479392) (lf 2056411) (lf 2056411))) (node (node (lf 14161240211) (lf 125353251864660) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 8043708257722201391158) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108004270019068102) (lf 140749300326448) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3244315) (lf 7969885253729721565240) (lf 3244315) (lf 3244315))) (node (node (lf 120407194820755) (lf 1026919681690992692) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200551866551) (lf 1026932871938080844) (lf 140200551866551) (lf 140200551866551)) (node (lf 13134568224772871192612) (lf 7674728317161321299980) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3424597))) (node (node (node (lf 7158066364012550996100) (lf 117658348478550) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 401449) (lf 7527109346167288709164) (lf 401449) (lf 401449)) (node (lf 1663051) (lf 1022395190134030348) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510795824) (lf 693636812295585814) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11611021453) (lf 1026920779524898870) (lf 11611021453) (lf 11611021453)) (node (lf 11879645328) (lf 918833285667848244) (lf 11879645328) (lf 11879645328)) (node (lf 101553901283135817486237712) (lf 1022421579353014298) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141304358887615) (lf 7674638258362913259556) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 100615985504407) (lf 1035947770123173978) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655849) (lf 9371981917422762115126) (lf 3825655849) (lf 3825655849)) (node (lf 52233044189211) (lf 936853182742134846) (lf 52233044189211) (lf 52233044189211)) (node (lf 3408175) (lf 104459913625662) (lf 3408175) (lf 3408175))) (node (node (lf 105014166282395) (lf 102265185271866) (lf 105014166282395) (lf 105014166282395)) (node (lf 466977) (lf 1144026463994773580) (lf 466977) (lf 466977)) (node (lf 843877) (lf 7305631307199385174030) (lf 843877) (lf 843877)) (lf 3342685))) (node (node (node (lf 1368199) (lf 819749699107340332) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 918828889500385324) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 140752723214348) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 1153022669743390742) (lf 1728691) (lf 1728691))) (node (node (lf 2214731791) (lf 1026922978548154426) (lf 2214731791) (lf 2214731791)) (node (lf 12282388643) (lf 1135006070466052148) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 140752723378208) (lf 14430134467) (lf 14430134467)) (node (lf 3514795) (lf 7969822198936891752496) (lf 3514795) (lf 3514795))) (node (node (lf 3825410069) (lf 126451354222599) (lf 3825410069) (lf 3825410069)) (node (lf 3959775259) (lf 927843785336537146) (lf 3959775259) (lf 3959775259)) (node (lf 1567303803656110156) (lf 140752723771472) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3473723) (lf 108857960136774) (lf 3473723) (lf 3473723))) (node (node (lf 1319065) (lf 963883580558852174) (lf 1319065) (lf 1319065)) (node (lf 97926681079912863791333380) (lf 1035941171509903438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1007659) (lf 828740403070435342) (lf 1007659) (lf 1007659)) (lf 3506539))) (node (node (node (lf 1384581) (lf 1135001673023848492) (lf 1384581) (lf 1384581)) (node (lf 1062946280693907620) (lf 9298140892434703007788) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 936861435992506508) (lf 140752723230734) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114783975) (lf 1153025968546758682) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879587985) (lf 112159246647372) (lf 11879587985) (lf 11879587985)) (node (lf 828761849185206420) (lf 1135006070466281524) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1761367) (lf 1022431475763118118) (lf 1761367) (lf 1761367)) (node (lf 3211535) (lf 1153035865627951152) (lf 3211535) (lf 3211535))) (node (node (lf 50031738707987) (lf 927836091842150444) (lf 50031738707987) (lf 50031738707987)) (node (lf 434221) (lf 9298140900131284402234) (lf 434221) (lf 434221)) (node (lf 17181638864) (lf 6789122472035066576908) (lf 17181638864) (lf 17181638864)) (lf 3227975)) (node (node (lf 99517413499043) (lf 1135024764445753430) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687948871) (lf 1144039658134208596) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 1153035863346249742) (lf 1941613) (lf 1941613)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 9060384773) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 7896017206044386557996) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416069) (lf 1135026961187209306) (lf 5436416069) (lf 5436416069)) (node (lf 7584211023) (lf 828743701605318676) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476787339) (lf 1135006071070359604) (lf 11476787339) (lf 11476787339)) (node (lf 7583703085) (lf 9371765743541136310324) (lf 7583703085) (lf 7583703085)) (node (lf 131405532684431) (lf 1022413882503069718) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153060609606975724) (lf 7674728328156437577760) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10182981044251920580612) (lf 8926396500) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802102669463) (lf 1035927976699134006) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108004270018969750) (lf 855785090914435128) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3244321) (lf 972878680756518968) (lf 3244321) (lf 3244321))) (node (node (lf 10805797013) (lf 1144013272002838580) (lf 10805797013) (lf 10805797013)) (node (lf 139650796044470) (lf 8412679180088710447180) (lf 139650796044470) (lf 139650796044470)) (node (lf 1099004218327990436) (lf 1153035863212032012) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3178841))) (node (node (node (lf 565253) (lf 10604118021) (lf 565253) (lf 565253)) (node (lf 12416524455) (lf 8043618180232095678508) (lf 12416524455) (lf 12416524455)) (node (lf 6107553867) (lf 1022405085738827788) (lf 6107553867) (lf 6107553867)) (node (lf 811059) (lf 720658410059857942) (lf 811059) (lf 811059))) (node (node (lf 1171471) (lf 1135007170581987382) (lf 1171471) (lf 1171471)) (node (lf 3959857203) (lf 8486421107193269551156) (lf 3959857203) (lf 3959857203)) (node (lf 14027448465) (lf 1022435873004388378) (lf 14027448465) (lf 14027448465)) (node (lf 1153061709118619838) (lf 1153025969217847332) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 118209782210711) (lf 119855828041818) (lf 118209782210711) (lf 118209782210711)) (node (lf 466969) (lf 918836584202731578) (lf 466969) (lf 466969)) (node (lf 104576584825608357357961242) (lf 1022431477776384068) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227955) (lf 891820484667686980) (lf 3227955) (lf 3227955))) (node (node (lf 87421577519247) (lf 1135009371282964538) (lf 87421577519247) (lf 87421577519247)) (node (lf 1597507) (lf 1026933971449708622) (lf 1597507) (lf 1597507)) (node (lf 827465) (lf 7674584203072756809742) (lf 827465) (lf 827465)) (lf 3318163))) (node (node (node (lf 598023) (lf 837764097751072812) (lf 598023) (lf 598023)) (node (lf 12550758539) (lf 8486430109994477797420) (lf 12550758539) (lf 12550758539)) (node (lf 59929625501773) (lf 1022405085873045518) (lf 59929625501773) (lf 59929625501773)) (node (lf 16443547829) (lf 882787996645490710) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288473613) (lf 102263641997370) (lf 3288473613) (lf 3288473613)) (node (lf 6863008549520194945170) (lf 9298122882434240004148) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 981902380672499858) (lf 1022424878559035428) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3211529) (lf 7674701315354766327856) (lf 3211529) (lf 3211529))) (node (node (lf 5973155865) (lf 1135033558256893959) (lf 5973155865) (lf 5973155865)) (node (lf 105015911211163) (lf 1026922976333430842) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909938767) (lf 15234482268) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440961) (lf 114355518275664) (lf 3440961) (lf 3440961))) (node (node (lf 3422871587) (lf 1135020366399242318) (lf 3422871587) (lf 3422871587)) (node (lf 125907840311491) (lf 981902372551442516) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941731) (lf 1153025967741452302) (lf 1941731) (lf 1941731)) (lf 3408241))) (node (node (node (lf 1646737) (lf 837768495797583924) (lf 1646737) (lf 1646737)) (node (lf 1062946280693858444) (lf 9298185928430976794668) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062963875027648652) (lf 1022405086275698708) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16577781943) (lf 1153012774809681952) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 113258623828046) (lf 1543675923) (lf 1543675923)) (node (lf 1098977826827436180) (lf 7600896327959819272246) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106488855) (lf 828759095103651888) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195157) (lf 140749300269104) (lf 3195157) (lf 3195157))) (node (node (lf 1270064576834265106) (lf 1026915283644481580) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1564735) (lf 9298185936127558189114) (lf 1564735) (lf 1564735)) (node (lf 140751985574048) (lf 7674593209172499939340) (lf 140751985574048) (lf 140751985574048)) (lf 3457357)) (node (node (lf 125905692598437) (lf 1135026963469008986) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007486189767) (lf 139646433362004) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584194605) (lf 140747018567694) (lf 7584194605) (lf 7584194605)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 1144039660281905252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023109831) (lf 1026938370301657174) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389500973) (lf 6789122476433113088020) (lf 8389500973) (lf 8389500973))) (node (node (lf 1138699) (lf 963869285364187188) (lf 1138699) (lf 1138699)) (node (lf 7449485351) (lf 1144008871808729132) (lf 7449485351) (lf 7449485351)) (node (lf 52232238784527) (lf 1022425976996937748) (lf 52232238784527) (lf 52232238784527)) (node (lf 206716105588792) (lf 792721501521838112) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 10403094675) (lf 113258624057422) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 9297996782744185028662) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 1022424879364341808) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211543) (lf 855785090578890808) (lf 3211543) (lf 3211543))) (node (node (lf 14698143899) (lf 819754098831573044) (lf 14698143899) (lf 14698143899)) (node (lf 8523341879) (lf 1144016568390123578) (lf 8523341879) (lf 8523341879)) (node (lf 811043) (lf 1153018271025725452) (lf 811043) (lf 811043)) (lf 3178833))) (node (node (node (lf 1597575) (lf 98966650806324) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 9297969755648862617644) (lf 2751782949) (lf 2751782949)) (node (lf 729161) (lf 9371981942711529554020) (lf 729161) (lf 729161)) (node (lf 8523735119) (lf 7674728321559367811092) (lf 8523735119) (lf 8523735119))) (node (node (lf 1155085) (lf 837769595309211702) (lf 1155085) (lf 1155085)) (node (lf 7583703057) (lf 8043618184630142189620) (lf 7583703057) (lf 7583703057)) (node (lf 1071971074416623758) (lf 124804636835862) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2089087) (lf 936836689732173856) (lf 2089087) (lf 2089087))) (node (node (lf 12147957909) (lf 981902375571374166) (lf 12147957909) (lf 12147957909)) (node (lf 9076653869361651925158) (lf 8486484158687564480566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385241) (lf 1022431476971077688) (lf 5973385241) (lf 5973385241)) (node (lf 3227941) (lf 882809986878046270) (lf 3227941) (lf 3227941))) (node (node (lf 87971266199692) (lf 1026920781202620470) (lf 87971266199692) (lf 87971266199692)) (node (lf 516153) (lf 8486484170782192386124) (lf 516153) (lf 516153)) (node (lf 131407143297191) (lf 1153002877996924942) (lf 131407143297191) (lf 131407143297191)) (lf 3359067))) (node (node (node (lf 1105927) (lf 138549069389948) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 9371783753541599313964) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1022424876948422668) (lf 13758980235) (lf 13758980235)) (node (lf 2007251) (lf 7010555464011580047382) (lf 2007251) (lf 2007251))) (node (node (lf 711647915559436422) (lf 927843786880041018) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3959840787) (lf 8412643138097551884340) (lf 3959840787) (lf 3959840787)) (node (lf 5839167571) (lf 1022418281220735008) (lf 5839167571) (lf 5839167571)) (node (lf 3162371) (lf 1153025969352065062) (lf 3162371) (lf 3162371))) (node (node (lf 7896026205551422750854) (lf 125351842578439) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717040857240) (lf 918836586081779770) (lf 101717040857240) (lf 101717040857240)) (node (lf 137453651968154) (lf 1022431477910601798) (lf 137453651968154) (lf 137453651968154)) (node (lf 3359031) (lf 140750642462788) (lf 3359031) (lf 3359031))) (node (node (lf 855771900802187414) (lf 981896879556739148) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13624729795) (lf 9298122896727891165262) (lf 13624729795) (lf 13624729795)) (node (lf 893027) (lf 1153012773601722382) (lf 893027) (lf 893027)) (lf 3408231))) (node (node (node (lf 79791760605869320014184452) (lf 1026915281966759980) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3020201997) (lf 1144008871808499756) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939107644646129676) (lf 1022424877082640398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974903) (lf 82469681070102) (lf 974903) (lf 974903))) (node (node (lf 9731956877) (lf 112159246417996) (lf 9731956877) (lf 9731956877)) (node (lf 3557072917) (lf 9371927873127721943092) (lf 3557072917) (lf 3557072917)) (node (lf 51133264076821) (lf 1022435873675477028) (lf 51133264076821) (lf 51133264076821)) (node (lf 3178765) (lf 882802290162434096) (lf 3178765) (lf 3178765))) (node (node (lf 10805780629) (lf 138547525812336) (lf 10805780629) (lf 10805780629)) (node (lf 9224227823600260169882) (lf 8486466146488078221370) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1576329145188302934) (lf 5903597691702104670220) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3195205) (lf 17180639324) (lf 3195205) (lf 3195205))) (node (node (lf 12013854883) (lf 126454441230420) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878448541828) (lf 1026940568519524436) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958091) (lf 7674737325460087685134) (lf 1958091) (lf 1958091)) (lf 3391859)))) (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 6912663591) (lf 139648580960368) (lf 6912663591) (lf 6912663591)) (node (lf 8486466157489772093574) (lf 1144031961552912470) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15906676909) (lf 6789194534027151147028) (lf 15906676909) (lf 15906676909))) (node (node (lf 2885902347) (lf 1026919677798285319) (lf 2885902347) (lf 2885902347)) (node (lf 11142328850567661961254) (lf 819754093865517108) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 100949364644900102929465358) (lf 124804502618132) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1007675) (lf 7674674284960909033504) (lf 1007675) (lf 1007675))) (node (node (lf 12013723795) (lf 117656804573268) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 8412634131997808754742) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415255) (lf 96763667775536) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326231) (lf 882806688343162936) (lf 3326231) (lf 3326231))) (node (node (lf 14698111115) (lf 98966650388532) (lf 14698111115) (lf 14698111115)) (node (lf 8523341883) (lf 8412643151291691417676) (lf 8523341883) (lf 8523341883)) (node (lf 1859747) (lf 855760901188861964) (lf 1859747) (lf 1859747)) (lf 3342673))) (node (node (node (lf 1335443) (lf 113260301967438) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 8412535047308448284716) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 1135033558256975974) (lf 14027399365) (lf 14027399365)) (node (lf 16040911055) (lf 1153035863748902932) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797121270329483268) (lf 963870384741597238) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879678120) (lf 9297996781644673400884) (lf 11879678120) (lf 11879678120)) (node (lf 62127843434513) (lf 1022407285701640218) (lf 62127843434513) (lf 62127843434513)) (node (lf 14093884496544365527102) (lf 7674593222366639472676) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10256777027746147745798) (lf 1135024762902249558) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1515577) (lf 1026920778115612726) (lf 1515577) (lf 1515577)) (node (lf 119311374549144) (lf 140749837197368) (lf 119311374549144) (lf 119311374549144)) (node (lf 3227943) (lf 1153035866567475262) (lf 3227943) (lf 3227943))) (node (node (lf 10738630796) (lf 1144014371514466358) (lf 10738630796) (lf 10738630796)) (node (lf 4228325409) (lf 9298185946023162839116) (lf 4228325409) (lf 4228325409)) (node (lf 1108012517094375590) (lf 1153003977508569102) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490139))) (node (node (node (lf 581639) (lf 139648581034110) (lf 581639) (lf 581639)) (node (lf 483371) (lf 8043699245025388494892) (lf 483371) (lf 483371)) (node (lf 14698504387) (lf 124803965747212) (lf 14698504387) (lf 14698504387)) (node (lf 2023603) (lf 7674674279463350894614) (lf 2023603) (lf 2023603))) (node (node (lf 927828394254614662) (lf 963872583899070522) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12148170915) (lf 981883680853753908) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 1022435873407041568) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 140748629196838) (lf 3293443) (lf 3293443))) (node (node (lf 3825410071) (lf 1135032458745249799) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 8043708259921224646714) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 1022435876628267088) (lf 68725718605909) (lf 68725718605909)) (node (lf 3522871) (lf 1153035867104346182) (lf 3522871) (lf 3522871))) (node (node (lf 158331889188880) (lf 1135019266887614540) (lf 158331889188880) (lf 158331889188880)) (node (lf 1613893) (lf 8486529207877977800782) (lf 1613893) (lf 1613893)) (node (lf 909387) (lf 1153018271159943182) (lf 909387) (lf 909387)) (lf 3359083))) (node (node (node (lf 1646727) (lf 94565516541959) (lf 1646727) (lf 1646727)) (node (lf 130304007577741) (lf 8412697176895033917484) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 1022435872199081998) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798679) (lf 1153018271965249562) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715085) (lf 1035940073541779532) (lf 10805715085) (lf 10805715085)) (node (lf 101716973625493) (lf 9371972909123995729972) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544200349672429731860) (lf 1022424878693253158) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3293453) (lf 1153030368069730352) (lf 3293453) (lf 3293453))) (node (node (lf 14563942553) (lf 1144052852877934716) (lf 14563942553) (lf 14563942553)) (node (lf 3959857197) (lf 8412697184591615311930) (lf 3959857197) (lf 3959857197)) (node (lf 14564335777) (lf 7674512144379207122956) (lf 14564335777) (lf 14564335777)) (lf 3342661)) (node (node (lf 88253503491431971867082756) (lf 981902377114878038) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630151028807) (lf 1035953265466703956) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056395) (lf 1153030365788028942) (lf 2056395) (lf 2056395)) (lf 3252619)))) (node (node (node (node (lf 548899) (lf 3473791) (lf 548899) (lf 548899)) (node (lf 127005875314855) (lf 7527082324569524437036) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416071) (lf 9298185953719744233562) (lf 5436416071) (lf 5436416071)) (node (lf 1957999) (lf 7231952420594004721684) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 98963563118599) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567259275278) (lf 8486322028001467220020) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 131405666967751) (lf 1022405086409916438) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056379) (lf 7674701306558673305632) (lf 2056379) (lf 2056379))) (node (node (lf 7748434236364146507923) (lf 125351037140999) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 8412643139197063512118) (lf 105015777091735) (lf 105015777091735)) (node (lf 972895731106496662) (lf 140752723509296) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3277083) (lf 891813887597920312) (lf 3277083) (lf 3277083))) (node (node (lf 120407194820747) (lf 1035926880945750068) (lf 120407194820747) (lf 120407194820747)) (node (lf 140200551866527) (lf 1035940071327039564) (lf 140200551866527) (lf 140200551866527)) (node (lf 1099008066820260036) (lf 882782499087351820) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3473749))) (node (node (node (lf 106501) (lf 119857371365381) (lf 106501) (lf 106501)) (node (lf 466985) (lf 7600896322462261133356) (lf 466985) (lf 466985)) (node (lf 5302231115) (lf 1022398488668962828) (lf 5302231115) (lf 5302231115)) (node (lf 974947) (lf 6493974572352735019030) (lf 974947) (lf 974947))) (node (node (lf 112711552868493) (lf 1035927978779656246) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318323159184) (lf 7896125296833490157620) (lf 97318323159184) (lf 97318323159184)) (node (lf 12396716465226540187664) (lf 1022424877887946778) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 140204310388927) (lf 792723700545093668) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 118208171548823) (lf 119854284357637) (lf 118208171548823) (lf 118208171548823)) (node (lf 466999) (lf 1135007169977909302) (lf 466999) (lf 466999)) (node (lf 51133398212635) (lf 1022431477373730878) (lf 51133398212635) (lf 51133398212635)) (node (lf 3440943) (lf 140750239793214) (lf 3440943) (lf 3440943))) (node (node (lf 88521357582479) (lf 1026922980225876026) (lf 88521357582479) (lf 88521357582479)) (node (lf 401441) (lf 9372081008709192351820) (lf 401441) (lf 401441)) (node (lf 925799) (lf 7674566188674247294990) (lf 925799) (lf 925799)) (lf 3162463))) (node (node (node (lf 1630343) (lf 819749699241558060) (lf 1630343) (lf 1630343)) (node (lf 12550774955) (lf 9298077842039919706156) (lf 12550774955) (lf 12550774955)) (node (lf 51132727140427) (lf 1022398488803180558) (lf 51132727140427) (lf 51132727140427)) (node (lf 9224480056518695862450) (lf 855766398747000854) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473615) (lf 1026922978682372154) (lf 3288473615) (lf 3288473615)) (node (lf 12282388627) (lf 1144013269855010868) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1022408385884373028) (lf 14430134419) (lf 14430134419)) (node (lf 3547567) (lf 828759094633889840) (lf 3547567) (lf 3547567))) (node (node (lf 5972893717) (lf 126452897808486) (lf 5972893717) (lf 5972893717)) (node (lf 32439015923739) (lf 9298086856935755857978) (lf 32439015923739) (lf 32439015923739)) (node (lf 1567320846287716436) (lf 124809066020952) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3522875) (lf 140750776664134) (lf 3522875) (lf 3522875))) (node (node (lf 1319057) (lf 981897979068366926) (lf 1319057) (lf 1319057)) (node (lf 97926681115941660810297348) (lf 9298194954321929224270) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 614443) (lf 1153022669206519822) (lf 614443) (lf 614443)) (lf 3539307))) (node (node (node (lf 1646725) (lf 1135001673158066220) (lf 1646725) (lf 1646725)) (node (lf 8707655931444491223180) (lf 9371927868729675431980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 140754333843470) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114783959) (lf 1153035864151556122) (lf 17114783959) (lf 17114783959))) (node (node (lf 14027071633) (lf 1135019265209892940) (lf 14027071633) (lf 14027071633)) (node (lf 1098979476296319140) (lf 1144013269855240244) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48934106587159) (lf 1022435873809694758) (lf 48934106587159) (lf 48934106587159)) (node (lf 3244303) (lf 972874282844225584) (lf 3244303) (lf 3244303))) (node (node (lf 50031738707979) (lf 94568603877420) (lf 50031738707979) (lf 50031738707979)) (node (lf 1024053) (lf 9371927876426256826426) (lf 1024053) (lf 1024053)) (node (lf 14497218720) (lf 7674566187574735667212) (lf 14497218720) (lf 14497218720)) (lf 3260743)) (node (node (lf 125905692565667) (lf 1144031963700510806) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 126451354222676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194661) (lf 972855591146553358) (lf 7584194661) (lf 7584194661)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 9060614149) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 8043591158634331406380) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286981) (lf 1144034160576168026) (lf 5973286981) (lf 5973286981)) (node (lf 925807) (lf 1153022669609173012) (lf 925807) (lf 925807))) (node (node (lf 13624270987) (lf 1135006071204577332) (lf 13624270987) (lf 13624270987)) (node (lf 401449) (lf 7527109350565335220276) (lf 401449) (lf 401449)) (node (lf 1071971074416656582) (lf 1022424877619511318) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1153060609606975724) (lf 882793494069411872) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 83418980840614172431630340) (lf 9060614228) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642841239) (lf 100063075008566) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108003719927611542) (lf 882806688678707256) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3277089) (lf 972878680890736696) (lf 3277089) (lf 3277089))) (node (node (lf 10805797005) (lf 837769596852715574) (lf 10805797005) (lf 10805797005)) (node (lf 1144019321196298398) (lf 8486466156383682871372) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9003074083391570215076) (lf 76972122931212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211609))) (node (node (node (lf 1155205) (lf 10604290160) (lf 1155205) (lf 1155205)) (node (lf 11879653541) (lf 8412553061706957799468) (lf 11879653541) (lf 11879653541)) (node (lf 6107521091) (lf 1022407284762116108) (lf 6107521091) (lf 6107521091)) (node (lf 679987) (lf 738672808569372694) (lf 679987) (lf 679987))) (node (node (lf 5301739535) (lf 1135007170716205110) (lf 5301739535) (lf 5301739535)) (node (lf 3959873587) (lf 918833287546896436) (lf 3959873587) (lf 3959873587)) (node (lf 14027432137) (lf 124804905287706) (lf 14027432137) (lf 14027432137)) (node (lf 1153061709118554302) (lf 7674728330355460833316) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 6715326495144419672198) (lf 1135026961925505114) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974313) (lf 7896125300132025040954) (lf 101717107974313) (lf 101717107974313)) (node (lf 104576584816600607743361050) (lf 1022435875822960708) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277107) (lf 936856480941473860) (lf 3277107) (lf 3277107))) (node (node (lf 105014032031895) (lf 1144016570537721914) (lf 105014032031895) (lf 105014032031895)) (node (lf 4765294659) (lf 1035941170838667342) (lf 4765294659) (lf 4765294659)) (node (lf 827433) (lf 1153011674090078222) (lf 827433) (lf 827433)) (lf 3342687))) (node (node (node (lf 204817) (lf 918828890909671468) (lf 204817) (lf 204817)) (node (lf 1417261) (lf 981879282807242796) (lf 1417261) (lf 1417261)) (node (lf 51132727140365) (lf 1022407284896333838) (lf 51132727140365) (lf 51132727140365)) (node (lf 138554908639412) (lf 7674737329858134196246) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 5435957261) (lf 1135009369605242938) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 8412697181293080428596) (lf 1482805) (lf 1482805)) (node (lf 51133264076883) (lf 1022425978070679588) (lf 51133264076883) (lf 51133264076883)) (node (lf 3227913) (lf 7969849220534656024624) (lf 3227913) (lf 3227913))) (node (node (lf 10268893333) (lf 1135033558995271782) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998078634) (lf 102262098264122) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825364451415) (lf 16845095004) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473729) (lf 140751447752784) (lf 3473729) (lf 3473729))) (node (node (lf 11208532131) (lf 1144027565653999694) (lf 11208532131) (lf 11208532131)) (node (lf 125907840344261) (lf 1026938369496236116) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056429) (lf 7305793436785970806798) (lf 2056429) (lf 2056429)) (lf 3441009))) (node (node (node (lf 1384601) (lf 918833288956182580) (lf 1384601) (lf 1384601)) (node (lf 3288686631) (lf 9371972904725949218860) (lf 3288686631) (lf 3288686631)) (node (lf 1695823) (lf 1022407285298987028) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 6789194540624220913696) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 113258758045774) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296204436) (lf 8043618185729653817398) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232641372183) (lf 1022418282294476848) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227925) (lf 140749300285488) (lf 3227925) (lf 3227925))) (node (node (lf 1270064576834265098) (lf 1035922482899238956) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 4228341815) (lf 9371972912422530613306) (lf 4228341815) (lf 4228341815)) (node (lf 140751985574048) (lf 6789194529629104635916) (lf 140751985574048) (lf 140751985574048)) (lf 3490125)) (node (node (lf 125906229502117) (lf 1144034162723766362) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 1144052852273938516) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501029) (lf 140747018584078) (lf 8389501029) (lf 8389501029)) (lf 3219847))))) (node (node (node (node (node (lf 90119) (lf 3473789) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 126454441312358) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 9298185951520720978006) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315497005) (lf 7674566191972782178324) (lf 7315497005) (lf 7315497005))) (node (node (lf 1006739467) (lf 981883683873701940) (lf 1006739467) (lf 1006739467)) (node (lf 4228259855) (lf 9372080991117006307372) (lf 4228259855) (lf 4228259855)) (node (lf 52232104501263) (lf 936830092997951508) (lf 52232104501263) (lf 52232104501263)) (node (lf 1024123) (lf 792721501656055840) (lf 1024123) (lf 1024123))) (node (node (lf 12013707411) (lf 113258758275150) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 9371783759039157452854) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 1022425978875985968) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227927) (lf 1153025970560024632) (lf 3227927) (lf 3227927))) (node (node (lf 12550627475) (lf 837768497341087796) (lf 12550627475) (lf 12550627475)) (node (lf 1040447) (lf 9372080998813587701818) (lf 1040447) (lf 1040447)) (node (lf 1876195) (lf 7674674273965792755724) (lf 1876195) (lf 1876195)) (lf 3211601))) (node (node (node (lf 1204363) (lf 102265185689658) (lf 1204363) (lf 1204363)) (node (lf 3288670247) (lf 6863008545114027376684) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 1135032458745348196) (lf 13490512069) (lf 13490512069)) (node (lf 1040495) (lf 882786897133862932) (lf 1040495) (lf 1040495))) (node (node (lf 9887652990688889487364) (lf 918834388467810358) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583703085) (lf 8412553066105004310580) (lf 7583703085) (lf 7583703085)) (node (lf 1071970524325265550) (lf 124804636852246) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 14093884496544902529118) (lf 972865486616985632) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 810731505810817156) (lf 1026938369496236039) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651925142) (lf 981884781841825846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691760790363645214744) (lf 101161714286648) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260709) (lf 891817185998585918) (lf 3260709) (lf 3260709))) (node (node (lf 10738679956) (lf 1035927980457377846) (lf 10738679956) (lf 10738679956)) (node (lf 516145) (lf 981896876469731404) (lf 516145) (lf 516145)) (node (lf 135805189808295) (lf 7305586271203111387150) (lf 135805189808295) (lf 135805189808295)) (lf 3391835))) (node (node (node (lf 122887) (lf 138549069316103) (lf 122887) (lf 122887)) (node (lf 368683) (lf 7600977387255553949740) (lf 368683) (lf 368683)) (node (lf 13893198019) (lf 1022425976460066828) (lf 13893198019) (lf 13893198019)) (node (lf 2007219) (lf 792716004097916950) (lf 2007219) (lf 2007219))) (node (node (lf 7600770206283894702214) (lf 102263507550266) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 92484965266054652776169490) (lf 8486430114392524308532) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6107603027) (lf 1022424878290599968) (lf 6107603027) (lf 6107603027)) (node (lf 3187075) (lf 7674737338654227218470) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 125353386180708) (lf 1253401) (lf 1253401)) (node (lf 833265998702641304) (lf 9298077849736501100602) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1126020317460381850) (lf 1022435875957178438) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3408183) (lf 7969930297422576746566) (lf 3408183) (lf 3408183))) (node (node (lf 855771900802187406) (lf 1026932875830526028) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14161600707) (lf 8486484171881704013902) (lf 14161600707) (lf 14161600707)) (node (lf 893003) (lf 6789194530728616263694) (lf 893003) (lf 893003)) (lf 3424615))) (node (node (node (lf 1187975) (lf 1026915279751708679) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 8412679162496524402732) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 1022425976594284558) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800679) (lf 140747555438614) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715087) (lf 981896877879017548) (lf 10805715087) (lf 10805715087)) (node (lf 11363446580124630417428) (lf 8486529193584326639668) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 48933972254741) (lf 124805576359972) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195149) (lf 882802290296651824) (lf 3195149) (lf 3195149))) (node (node (lf 12416393365) (lf 139646433361927) (lf 12416393365) (lf 12416393365)) (node (lf 483381) (lf 963872582355566650) (lf 483381) (lf 483381)) (node (lf 1576329145188302926) (lf 6493893502061884063756) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3227973)) (node (node (lf 8338730055520019054755) (lf 10604118100) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878649892996) (lf 1035947767908483156) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1958059) (lf 7969885230639977381902) (lf 1958059) (lf 1958059)) (lf 3424627)))) (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 88859811120682653817520134) (lf 1144052854421438588) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 9372081014206750490710) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484301) (lf 7674638249566820237332) (lf 16980484301) (lf 16980484301))) (node (node (lf 5033385995) (lf 1035926879402246196) (lf 5033385995) (lf 5033385995)) (node (lf 11142328842870677880846) (lf 7896026217641687826484) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 100949364644899552838074382) (lf 124804502634516) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2072827) (lf 7969822190140798730272) (lf 2072827) (lf 2072827))) (node (node (lf 14161207443) (lf 119855693643860) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091763) (lf 918834387058524214) (lf 105015777091763) (lf 105015777091763)) (node (lf 118211661586583) (lf 124806381666352) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162395) (lf 1153029269094957112) (lf 3162395) (lf 3162395))) (node (node (lf 14698373275) (lf 963869286907691060) (lf 14698373275) (lf 14698373275)) (node (lf 8523341879) (lf 8486430127586663841868) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 855760901323079692) (lf 1876069) (lf 1876069)) (lf 3375445))) (node (node (node (lf 1597587) (lf 10604290132) (lf 1597587) (lf 1597587)) (node (lf 335909) (lf 8486322023603420708908) (lf 335909) (lf 335909)) (node (lf 14564270277) (lf 1144040757645934694) (lf 14564270277) (lf 14564270277)) (node (lf 17114718415) (lf 140747421220884) (lf 17114718415) (lf 17114718415))) (node (node (lf 11610988683) (lf 981884783251111990) (lf 11610988683) (lf 11610988683)) (node (lf 97318323159184) (lf 9371783757939645825076) (lf 97318323159184) (lf 97318323159184)) (node (lf 62127843418129) (lf 1022408385213284378) (lf 62127843418129) (lf 62127843418129)) (node (lf 115457101795695841518534718) (lf 6789194542823244169252) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 84023517546404981246148614) (lf 1026940570734198874) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655861) (lf 9298185933928534933558) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 140749837393976) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 972881979425620030) (lf 3309863) (lf 3309863))) (node (node (lf 88521357615255) (lf 918836589168787514) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228259873) (lf 1035940071998275660) (lf 4228259873) (lf 4228259873)) (node (lf 9076870067985174806694) (lf 1153006176531857422) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539291))) (node (node (node (lf 1171591) (lf 810742499852582956) (lf 1171591) (lf 1171591)) (node (lf 352267) (lf 8412634126500250615852) (lf 352267) (lf 352267)) (node (lf 14698504331) (lf 124803965763596) (lf 14698504331) (lf 14698504331)) (node (lf 1859795) (lf 7969822184643240591382) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 981886982274367546) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 1026919677798547508) (lf 12148170899) (lf 12148170899)) (node (lf 6107586579) (lf 124805307924512) (lf 6107586579) (lf 6107586579)) (node (lf 3416479) (lf 7010591507102250238000) (lf 3416479) (lf 3416479))) (node (node (lf 5972893719) (lf 1135032459483644004) (lf 5972893719) (lf 5972893719)) (node (lf 4228341787) (lf 8412643141396086767674) (lf 4228341787) (lf 4228341787)) (node (lf 68725718605901) (lf 124808529150032) (lf 68725718605901) (lf 68725718605901)) (node (lf 3391803) (lf 972886377472131142) (lf 3391803) (lf 3391803))) (node (node (lf 10805829777) (lf 1144026466142371916) (lf 10805829777) (lf 10805829777)) (node (lf 55531042086981) (lf 1026933972255146062) (lf 55531042086981) (lf 55531042086981)) (node (lf 811083) (lf 7305739393590442262542) (lf 811083) (lf 811083)) (lf 3391851))) (node (node (node (lf 1187973) (lf 94567060602924) (lf 1187973) (lf 1187973)) (node (lf 130303739076749) (lf 8486484153190006341676) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 124804099964942) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798647) (lf 828747000140202010) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 112159112429644) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025317) (lf 1035926877858742324) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544182333624451366932) (lf 1022425978204897318) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326221) (lf 936845485690978352) (lf 3326221) (lf 3326221))) (node (node (lf 14564139161) (lf 819749700785061932) (lf 14564139161) (lf 14564139161)) (node (lf 8389091381) (lf 8486484160886587736122) (lf 8389091381) (lf 8389091381)) (node (lf 17248755873) (lf 675616916227932172) (lf 17248755873) (lf 17248755873)) (lf 3162439)) (node (node (lf 88255274378863047984037892) (lf 1026938373388664918) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630151012419) (lf 125351842578516) (lf 56630151012419) (lf 56630151012419)) (node (lf 1663147) (lf 936826793993306126) (lf 1663147) (lf 1663147)) (lf 3375481)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 7600869300864496861228) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973286983) (lf 1035947768579670106) (lf 5973286983) (lf 5973286983)) (node (lf 7584211047) (lf 7969822183543728963604) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624254603) (lf 98965107114036) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 819754095744565300) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 1022407285433204758) (lf 114912858267791) (lf 114912858267791)) (node (lf 2072701) (lf 855771896305139744) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 125353386082388) (lf 1220629) (lf 1220629)) (node (lf 135802505339063) (lf 9298086854736732602422) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108004270019068054) (lf 140749300523056) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3178785) (lf 936849883871707192) (lf 3178785) (lf 3178785))) (node (node (lf 120409073901723) (lf 98966650617908) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551833759) (lf 112157702914124) (lf 140200551833759) (lf 140200551833759)) (node (lf 1099008066820260004) (lf 1153029266142167052) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490133))) (node (node (node (lf 172037) (lf 119857371365383) (lf 172037) (lf 172037)) (node (lf 11342766245) (lf 837764094328520748) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 1022399588180606988) (lf 6107537483) (lf 6107537483)) (node (lf 974931) (lf 6789122477532624715798) (lf 974931) (lf 974931))) (node (node (lf 13758734477) (lf 1035927978913873974) (lf 13758734477) (lf 13758734477)) (node (lf 1466419) (lf 8043699249423435006004) (lf 1466419) (lf 1466419)) (node (lf 14027448525) (lf 1022425977399590938) (lf 14027448525) (lf 14027448525)) (node (lf 1153061709118619886) (lf 1153018272636338212) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 100615985488019) (lf 119855693824090) (lf 100615985488019) (lf 100615985488019)) (node (lf 466997) (lf 9372080996614564446262) (lf 466997) (lf 466997)) (node (lf 52232909840411) (lf 104460249169982) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457327) (lf 140750239809598) (lf 3457327) (lf 3457327))) (node (node (lf 105014166282391) (lf 1035930179480633402) (lf 105014166282391) (lf 105014166282391)) (node (lf 3825606689) (lf 963883575726997582) (lf 3825606689) (lf 3825606689)) (node (lf 843849) (lf 720654012013346830) (lf 843849) (lf 843849)) (lf 3244383))) (node (node (node (lf 139271) (lf 837764097616855084) (lf 139271) (lf 139271)) (node (lf 11611234443) (lf 9371864818334892130348) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140421) (lf 1022399588314824718) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980549861) (lf 855766398881218582) (lf 16980549861) (lf 16980549861))) (node (node (lf 5435957263) (lf 102263507779642) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 8486466143189543338036) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 828752498033885220) (lf 14698569923) (lf 14698569923)) (node (lf 3383707) (lf 828759094768107568) (lf 3383707) (lf 3383707))) (node (node (lf 3825475609) (lf 1135033558256893957) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124557991190806554) (lf 963872580610719802) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1567320846287716428) (lf 124809066037336) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3350935) (lf 140750776680518) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 1026933975342153806) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904068) (lf 1135020364117442638) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 109412288176133264657432618) (lf 855762000700489742) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3285391))) (node (node (node (lf 1253521) (lf 1144008872412823596) (lf 1253521) (lf 1253521)) (node (lf 1062946280693907596) (lf 8486529189186280128556) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1062963875027697804) (lf 1022399588717477908) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114783927) (lf 140747823874074) (lf 17114783927) (lf 17114783927))) (node (node (lf 14027202705) (lf 1135019265344110668) (lf 14027202705) (lf 14027202705)) (node (lf 1098979476296319124) (lf 9372080995515052818484) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232775721031) (lf 124805710594086) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260687) (lf 1153040263674527792) (lf 3260687) (lf 3260687))) (node (node (lf 1270046982567772170) (lf 963864888861179948) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1024045) (lf 8486529196882861523002) (lf 1024045) (lf 1024045)) (node (lf 17181638816) (lf 7674584201973245181964) (lf 17181638816) (lf 17181638816)) (lf 3342663)) (node (node (lf 125906229436579) (lf 1035947771666677850) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 1135033558256894036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389533805) (lf 1153040261392826382) (lf 8389533805) (lf 8389533805)) (lf 3473785)))) (node (node (node (node (lf 1138823) (lf 8926396423) (lf 1138823) (lf 1138823)) (node (lf 1035927981128999046) (lf 8412526040109193527340) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 598085) (lf 9372081016405773746266) (lf 598085) (lf 598085)) (node (lf 8523735143) (lf 855765299235373076) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476885643) (lf 1144013270325116980) (lf 11476885643) (lf 11476885643)) (node (lf 7583703081) (lf 7600896326860307644468) (lf 7583703081) (lf 7583703081)) (node (lf 936862535504150670) (lf 1022425977131155478) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 140754468946164) (lf 7674737335355692335136) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10182981059645284720644) (lf 138547525812308) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 100617327796375) (lf 1135007169977679926) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 1022424879901212728) (lf 1777753) (lf 1777753)) (node (lf 3326241) (lf 1153040264211398712) (lf 3326241) (lf 3326241))) (node (node (lf 10403094669) (lf 918834390145531958) (lf 10403094669) (lf 10403094669)) (node (lf 139650796044446) (lf 963882477960216652) (lf 139650796044446) (lf 139650796044446)) (node (lf 1892455) (lf 140746884349964) (lf 1892455) (lf 1892455)) (lf 3227993))) (node (node (node (lf 1220741) (lf 10604118023) (lf 1220741) (lf 1220741)) (node (lf 12416524453) (lf 8486340038001930223660) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 1022408384273760268) (lf 13893214411) (lf 13893214411)) (node (lf 13651140118577370775602) (lf 7305658333195195957270) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 9961593089371192508422) (lf 918836587491065914) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3691405347) (lf 9298077846437966217268) (lf 3691405347) (lf 3691405347)) (node (lf 14027432081) (lf 1022407286104293408) (lf 14027432081) (lf 14027432081)) (node (lf 1148555360443678910) (lf 6789194543922755797030) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 7895918115861830975622) (lf 1144034161180262490) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107974297) (lf 8043699252721969889338) (lf 101717107974297) (lf 101717107974297)) (node (lf 104576584825607806998102042) (lf 124807723843652) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3309875) (lf 1153035866970128452) (lf 3309875) (lf 3309875))) (node (node (lf 105014032031887) (lf 927853684028194892) (lf 105014032031887) (lf 105014032031887)) (node (lf 13356277955) (lf 1135020364117213262) (lf 13356277955) (lf 13356277955)) (node (lf 925769) (lf 7305658328797149446158) (lf 925769) (lf 925769)) (lf 3514795))) (node (node (node (lf 335889) (lf 918828891043889196) (lf 335889) (lf 335889)) (node (lf 3288703013) (lf 1026915279752036396) (lf 3288703013) (lf 3288703013)) (node (lf 51132458639373) (lf 1022408384407977998) (lf 51132458639373) (lf 51132458639373)) (node (lf 1040503) (lf 891795195900248086) (lf 1040503) (lf 1040503))) (node (node (lf 3288604689) (lf 1135009369739460666) (lf 3288604689) (lf 3288604689)) (node (lf 31339638579221) (lf 8486484157588052852788) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972369477) (lf 936838889090973732) (lf 48933972369477) (lf 48933972369477)) (node (lf 3260681) (lf 1153025970023153712) (lf 3260681) (lf 3260681))) (node (node (lf 10805780631) (lf 138546787516421) (lf 10805780631) (lf 10805780631)) (node (lf 1126004372998078618) (lf 1135009369000935482) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364451407) (lf 17180680284) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522881) (lf 140751447769168) (lf 3522881) (lf 3522881))) (node (node (lf 11476967587) (lf 117658348077140) (lf 11476967587) (lf 11476967587)) (node (lf 918844288368394372) (lf 1035945568885194836) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941707) (lf 7674728318260832927758) (lf 1941707) (lf 1941707)) (lf 3457393))) (node (node (node (lf 1646745) (lf 918833289090400308) (lf 1646745) (lf 1646745)) (node (lf 3288686607) (lf 1035922479812231212) (lf 3288686607) (lf 3288686607)) (node (lf 44535523139599) (lf 1022408384810631188) (lf 44535523139599) (lf 44535523139599)) (node (lf 974937) (lf 7010555469509138186272) (lf 974937) (lf 974937))) (node (node (lf 3422724115) (lf 963883579015348302) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 8412553067204515938358) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 828759096714264624) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277077) (lf 7231979461982978293816) (lf 3277077) (lf 3277077))) (node (node (lf 10671579283) (lf 94568604106796) (lf 10671579283) (lf 10671579283)) (node (lf 516155) (lf 1035930176393625658) (lf 516155) (lf 516155)) (node (lf 827491) (lf 7231916387398939181068) (lf 827491) (lf 827491)) (lf 3408207)) (node (node (lf 6641602578041397330052) (lf 1035953269224816740) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118211393151171) (lf 981902374027870294) (lf 118211393151171) (lf 118211393151171)) (node (lf 7315693645) (lf 5903633724897170210836) (lf 7315693645) (lf 7315693645)) (lf 3375485))))) (node (node (node (node (node (lf 155655) (lf 3506557) (lf 155655) (lf 155655)) (node (lf 3691323431) (lf 1135033560538775654) (lf 3691323431) (lf 3691323431)) (node (lf 8486430125394151096454) (lf 9298194958719975735382) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484325) (lf 720657310414012436) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812045835) (lf 1026919677798285317) (lf 1812045835) (lf 1812045835)) (node (lf 4228210703) (lf 6863008549512073887796) (lf 4228210703) (lf 4228210703)) (node (lf 100949364644900102929465414) (lf 1022431474555158548) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1040507) (lf 1153018272367902752) (lf 1040507) (lf 1040507))) (node (node (lf 14161191059) (lf 1135020364855738446) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 7600977392753112088630) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 1022431476434206768) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277079) (lf 7969876246530466807864) (lf 3277079) (lf 3277079))) (node (node (lf 14698111123) (lf 918833290633904180) (lf 14698111123) (lf 14698111123)) (node (lf 4228341815) (lf 927853679062138956) (lf 4228341815) (lf 4228341815)) (node (lf 1892579) (lf 1153022669072302092) (lf 1892579) (lf 1892579)) (lf 3244369))) (node (node (node (lf 1335435) (lf 112160789856261) (lf 1335435) (lf 1335435)) (node (lf 3825541159) (lf 7527091331768779194412) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 1144039658134306916) (lf 14027399367) (lf 14027399367)) (node (lf 909391) (lf 891794096388620308) (lf 909391) (lf 909391))) (node (node (lf 9887797105876965343236) (lf 918834388602028086) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703057) (lf 8486340042399976734772) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 137998776385558) (lf 1712209) (lf 1712209)) (node (lf 14093884496544902529086) (lf 140748226527264) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1237015) (lf 117655261069319) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 9298140897932261146678) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384969) (lf 101163324899384) (lf 14564384969) (lf 14564384969)) (node (lf 3309861) (lf 1153030369009254462) (lf 3309861) (lf 3309861))) (node (node (lf 10738679948) (lf 100066162245686) (lf 10738679948) (lf 10738679948)) (node (lf 516129) (lf 8486529206778466173004) (lf 516129) (lf 516129)) (node (lf 1108016365720846534) (lf 7674521152677973508110) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3440987))) (node (node (node (lf 188423) (lf 138549069406332) (lf 188423) (lf 188423)) (node (lf 3959791659) (lf 918828887621337132) (lf 3959791659) (lf 3959791659)) (node (lf 14698537163) (lf 1022431474018287628) (lf 14698537163) (lf 14698537163)) (node (lf 2023651) (lf 1153018271696814102) (lf 2023651) (lf 2023651))) (node (node (lf 927820697673220230) (lf 102263641767994) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12282405043) (lf 927840486801653812) (lf 12282405043) (lf 12282405043)) (node (lf 5704933443) (lf 1022425977802244128) (lf 5704933443) (lf 5704933443)) (node (lf 3195139) (lf 891803991993270310) (lf 3195139) (lf 3195139))) (node (node (lf 1677910037) (lf 1135032458745249797) (lf 1677910037) (lf 1677910037)) (node (lf 101717040758936) (lf 9371864826031473524794) (lf 101717040758936) (lf 101717040758936)) (node (lf 1126020317460381850) (lf 124807858061382) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3424567) (lf 936857580318883910) (lf 3424567) (lf 3424567))) (node (node (lf 855771900802154638) (lf 1035940075085283404) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 14161633475) (lf 981897975981359182) (lf 14161633475) (lf 14161633475)) (node (lf 892971) (lf 7674638246268285353998) (lf 892971) (lf 892971)) (lf 3457383))) (node (node (node (lf 1253511) (lf 1026915282100977708) (lf 1253511) (lf 1253511)) (node (lf 95119232770189) (lf 963864885774172204) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 936826794463068174) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800663) (lf 140747555454998) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456911) (lf 981896878013235276) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740197) (lf 1026919678603984948) (lf 101716973740197) (lf 101716973740197)) (node (lf 51132995510293) (lf 124805576376356) (lf 51132995510293) (lf 51132995510293)) (node (lf 3244301) (lf 1153029268558086192) (lf 3244301) (lf 3244301))) (node (node (lf 14563877013) (lf 139647037456496) (lf 14563877013) (lf 14563877013)) (node (lf 483373) (lf 9298122885732774887482) (lf 483373) (lf 483373)) (node (lf 1576329145188270158) (lf 7674485122781442850828) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3260741)) (node (node (lf 1351717) (lf 138549069316180) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 119854284357716) (lf 1630279) (lf 1630279)) (node (lf 1859787) (lf 891790797719519246) (lf 1859787) (lf 1859787)) (lf 3473779)))) (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (node (lf 100616656707747) (lf 6715425585324827770924) (lf 100616656707747) (lf 100616656707747)) (node (lf 1646665) (lf 8486529214475047567450) (lf 1646665) (lf 1646665)) (node (lf 16980484269) (lf 1153018271562596372) (lf 16980484269) (lf 16980484269))) (node (node (lf 9597722763) (lf 98963563118597) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567661961230) (lf 8043600170231632674868) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 114912858300615) (lf 140752723279892) (lf 114912858300615) (lf 114912858300615)) (node (lf 2089211) (lf 828750298675085344) (lf 2089211) (lf 2089211))) (node (node (lf 12013756563) (lf 119855827861588) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 9298077847537477845046) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 124806381682736) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195163) (lf 7674737348549831868472) (lf 3195163) (lf 3195163))) (node (node (lf 102815008776339) (lf 981883685417205812) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911309471) (lf 963882476215369804) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778560549) (lf 1153025967607234572) (lf 6778560549) (lf 6778560549)) (lf 3391829))) (node (node (node (lf 1597603) (lf 10604306516) (lf 1597603) (lf 1597603)) (node (lf 3825606697) (lf 819749697698054188) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 1144052852273938544) (lf 14564335817) (lf 14564335817)) (node (lf 7583965233) (lf 140747421237268) (lf 7583965233) (lf 7583965233))) (node (node (lf 13758472331) (lf 981884783385329718) (lf 13758472331) (lf 13758472331)) (node (lf 11879678096) (lf 7600977391653600460852) (lf 11879678096) (lf 11879678096)) (node (lf 12396576851988690042896) (lf 1022413882771505178) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141304358953151) (lf 7231916400593078714404) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10256777044238822162438) (lf 1026940570868416602) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3825655861) (lf 9298194941127789690934) (lf 3825655861) (lf 3825655861)) (node (lf 52233044189259) (lf 1022424880303865918) (lf 52233044189259) (lf 52233044189259)) (node (lf 3359023) (lf 1153040264614051902) (lf 3359023) (lf 3359023))) (node (node (lf 88521357615247) (lf 927843788423544890) (lf 88521357615247) (lf 88521357615247)) (node (lf 466993) (lf 1135019264605814860) (lf 466993) (lf 466993)) (node (lf 7584145509) (lf 6493974567954688507918) (lf 7584145509) (lf 7584145509)) (lf 3195229))) (node (node (node (lf 1237127) (lf 810742499986800684) (lf 1237127) (lf 1237127)) (node (lf 3959775267) (lf 8486421102795223040044) (lf 3959775267) (lf 3959775267)) (node (lf 8043708269824413548682) (lf 140746884407308) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 828744801116946454) (lf 1859763) (lf 1859763))) (node (node (lf 1140973581) (lf 981886982408585274) (lf 1140973581) (lf 1140973581)) (node (lf 12550856883) (lf 98963563380788) (lf 12550856883) (lf 12550856883)) (node (lf 14698602707) (lf 124805307940896) (lf 14698602707) (lf 14698602707)) (node (lf 3482023) (lf 7674674293757002055728) (lf 3482023) (lf 3482023))) (node (node (lf 2214797333) (lf 1144039658738401380) (lf 2214797333) (lf 2214797333)) (node (lf 3959840795) (lf 8486430117691059191866) (lf 3959840795) (lf 3959840795)) (node (lf 68725718556749) (lf 124808529166416) (lf 68725718556749) (lf 68725718556749)) (node (lf 3440955) (lf 1153040265150922822) (lf 3440955) (lf 3440955))) (node (node (lf 1319071) (lf 113260301549646) (lf 1319071) (lf 1319071)) (node (lf 97926090784102505085681668) (lf 9298185947122674466894) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811051) (lf 7674674275065304383502) (lf 811051) (lf 811051)) (lf 3457387))) (node (node (node (lf 1253509) (lf 1135001672419213317) (lf 1253509) (lf 1253509)) (node (lf 792728653582860428) (lf 981879284283686956) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1062963875027697860) (lf 124804099981326) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7986667575) (lf 1153022670011826202) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940557) (lf 112157702848519) (lf 14026940557) (lf 14026940557)) (node (lf 134702591025301) (lf 9298194940028278063156) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544200348022960848916) (lf 936839988602601510) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3162383) (lf 936845485825196080) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 837764099294576684) (lf 1269787) (lf 1269787)) (node (lf 8389091373) (lf 981886980865081402) (lf 8389091373) (lf 8389091373)) (node (lf 17248690337) (lf 6493974566855176880140) (lf 17248690337) (lf 17248690337)) (lf 3211591)) (node (node (lf 88255274414891845003001860) (lf 117658348290134) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687883331) (lf 1135032458745249876) (lf 56630687883331) (lf 56630687883331)) (node (lf 9224444023323630321834) (lf 936826794127523854) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 819747502366670982) (lf 810742496564248620) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 598087) (lf 9298194960918998990938) (lf 598087) (lf 598087)) (node (lf 8523751535) (lf 828743701471100948) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403045515) (lf 1135006070465789957) (lf 10403045515) (lf 10403045515)) (node (lf 401453) (lf 9297978767246163886132) (lf 401453) (lf 401453)) (node (lf 113813078204559) (lf 1022408384944848918) (lf 113813078204559) (lf 113813078204559)) (node (lf 1711436586065690716) (lf 1153025968949411872) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10182836929063844724740) (lf 126452897726548) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107859607) (lf 981884780365381686) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 140754334122032) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211553) (lf 1153035866164822072) (lf 3211553) (lf 3211553))) (node (node (lf 8043618172539877081226) (lf 1135006072748081204) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015844192414) (lf 1135019264605585484) (lf 105015844192414) (lf 105015844192414)) (node (lf 1062975421309026468) (lf 936825694615896076) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3424599))) (node (node (node (lf 303109) (lf 119857371734106) (lf 303109) (lf 303109)) (node (lf 11879653543) (lf 7896044227642150830124) (lf 11879653543) (lf 11879653543)) (node (lf 5167996939) (lf 1022401787203895308) (lf 5167996939) (lf 5167996939)) (node (lf 811091) (lf 7674566193072293806102) (lf 811091) (lf 811091))) (node (node (lf 7527046280383705464964) (lf 100063074762759) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 8412634130898297126964) (lf 3691421747) (lf 3691421747)) (node (lf 14027448521) (lf 1022431474957811738) (lf 14027448521) (lf 14027448521)) (node (lf 9445881521099734106302) (lf 7674701308757696561188) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 118208171532435) (lf 119854284357639) (lf 118208171532435) (lf 118208171532435)) (node (lf 466985) (lf 7600977394952135344186) (lf 466985) (lf 466985)) (node (lf 104576584825608357357961290) (lf 1022425980218163268) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522863) (lf 7674737355146901635140) (lf 3522863) (lf 3522863))) (node (node (lf 105014166282383) (lf 102265185501242) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441185969377509408) (lf 981897974504915022) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 925797) (lf 1153009475066789902) (lf 925797) (lf 925797)) (lf 3277151))) (node (node (node (lf 204807) (lf 837764092583575559) (lf 204807) (lf 204807)) (node (lf 12550758563) (lf 8412643133699505373228) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 1022401787338113038) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980549813) (lf 1153025968278323222) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214731789) (lf 102262098051079) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 963869283820683316) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 1022421580024102948) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 1153022671488221232) (lf 3178761) (lf 3178761))) (node (node (lf 5972959257) (lf 1135033558861054054) (lf 5972959257) (lf 5972959257)) (node (lf 105015911276699) (lf 981886979388637242) (lf 105015911276699) (lf 105015911276699)) (node (lf 1567320846287667276) (lf 140752723837016) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 3408193) (lf 972891875030270032) (lf 3408193) (lf 3408193))) (node (node (lf 2617548835) (lf 113260301779022) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 1144027563506401358) (lf 125907571876035) (lf 125907571876035)) (node (lf 1958125) (lf 855762000834707470) (lf 1958125) (lf 1958125)) (lf 3375473))) (node (node (node (lf 1384593) (lf 837768495663366196) (lf 1384593) (lf 1384593)) (node (lf 1062944631225090188) (lf 1026915280557473836) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062962225558880396) (lf 1022401787740766228) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577781975) (lf 6494001599448057430048) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 1144026464598868044) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 7527109351664846848054) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 140752723427366) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178773) (lf 96763332231216) (lf 3178773) (lf 3178773))) (node (node (lf 1270064574753816586) (lf 981879287370694700) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8389042221) (lf 1026922977138868282) (lf 8389042221) (lf 8389042221)) (node (lf 17181573280) (lf 1153011673955860492) (lf 17181573280) (lf 17181573280)) (lf 3375437)) (node (node (lf 99517413531813) (lf 119857371545690) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 138546787516500) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194637) (lf 78071634558990) (lf 7584194637) (lf 7584194637)) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 94568603549701) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 8486313016404165951532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973352521) (lf 1035953266137808996) (lf 5973352521) (lf 5973352521)) (node (lf 7449927759) (lf 855765299369590804) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624369291) (lf 1144013270459334708) (lf 13624369291) (lf 13624369291)) (node (lf 401425) (lf 837768492375031860) (lf 401425) (lf 401425)) (node (lf 8781587041621250719886) (lf 1022431474689376278) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140754468946156) (lf 891800693458386976) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 10268876947) (lf 139646903238740) (lf 10268876947) (lf 10268876947)) (node (lf 105015642742935) (lf 1144014369366638646) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401685) (lf 1022425979412856888) (lf 5973401685) (lf 5973401685)) (node (lf 3178789) (lf 140749837140024) (lf 3178789) (lf 3178789))) (node (node (lf 10805747853) (lf 927841589400289334) (lf 10805747853) (lf 10805747853)) (node (lf 139650796011678) (lf 9298122895628379537484) (lf 139650796011678) (lf 139650796011678)) (node (lf 6912794663) (lf 140746884366348) (lf 6912794663) (lf 6912794663)) (lf 3277145))) (node (node (node (lf 1351813) (lf 10604306544) (lf 1351813) (lf 1351813)) (node (lf 12416589993) (lf 837764096207568940) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 1022413881831981068) (lf 13758980291) (lf 13758980291)) (node (lf 2023669) (lf 747680007824130070) (lf 2023669) (lf 2023669))) (node (node (lf 113810124972175) (lf 918836587625283642) (lf 113810124972175) (lf 113810124972175)) (node (lf 3691405331) (lf 9371864822732938641460) (lf 3691405331) (lf 3691405331)) (node (lf 941365585509941392) (lf 1022408385615937568) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17249067261) (lf 1153018272770555942) (lf 17249067261) (lf 17249067261))) (node (node (lf 7896026202252887867526) (lf 1035953267547095140) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 833265998702641304) (lf 8412634134196832010298) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 137453652033738) (lf 124807723860036) (lf 137453652033738) (lf 137453652033738)) (node (lf 3375413) (lf 107758448508996) (lf 3375413) (lf 3375413))) (node (node (lf 105014031999119) (lf 112160789921868) (lf 105014031999119) (lf 105014031999119)) (node (lf 13624713411) (lf 8412679181188222074958) (lf 13624713411) (lf 13624713411)) (node (lf 925737) (lf 7674593210272011567118) (lf 925737) (lf 925737)) (lf 3424613))) (node (node (node (lf 598033) (lf 963864887317676076) (lf 598033) (lf 598033)) (node (lf 26941055082509) (lf 94565516869676) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 1022413881966198798) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974951) (lf 936831192174034966) (lf 974951) (lf 974951))) (node (node (lf 5436088337) (lf 1144016568994218042) (lf 5436088337) (lf 5436088337)) (node (lf 3825639445) (lf 981883682330198068) (lf 3825639445) (lf 3825639445)) (node (lf 51132995624981) (lf 1022431475628900388) (lf 51132995624981) (lf 51132995624981)) (node (lf 3293449) (lf 7674728336952530599984) (lf 3293449) (lf 3293449))) (node (node (lf 12416393367) (lf 138547391594608) (lf 12416393367) (lf 12416393367)) (node (lf 1126004372998013082) (lf 1144016568389894202) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 69825364418639) (lf 17181728860) (lf 69825364418639) (lf 69825364418639)) (node (lf 3547567) (lf 140751984623704) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 119857371365460) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 1135024762163740756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941675) (lf 882783598598979598) (lf 1941675) (lf 1941675)) (lf 3482023))) (node (node (node (lf 1646761) (lf 98961684070407) (lf 1646761) (lf 1646761)) (node (lf 4228259879) (lf 9298194935630231552044) (lf 4228259879) (lf 4228259879)) (node (lf 52232238784583) (lf 1022413882368851988) (lf 52232238784583) (lf 52232238784583)) (node (lf 974905) (lf 7674638256163890004000) (lf 974905) (lf 974905))) (node (node (lf 1812127763) (lf 981897977524863054) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 8486340043499488362550) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 855780692867924016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326229) (lf 7674701319752812838968) (lf 3326229) (lf 3326229))) (node (node (lf 10671579275) (lf 1135001674701570092) (lf 10671579275) (lf 10671579275)) (node (lf 8523341883) (lf 9298194943326812946490) (lf 8523341883) (lf 8523341883)) (node (lf 843875) (lf 7674638245168773726220) (lf 843875) (lf 843875)) (lf 3440975)) (node (node (lf 8412490009117514285188) (lf 125354929684580) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007486173379) (lf 9298140915524447191126) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315693613) (lf 6789077440436839301140) (lf 7315693613) (lf 7315693613)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p29128 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1443d54d7784c209746bb46c38d860052854c47b0965429e0618099013617ba852c2a1052e2a02851c4090b120f1432950a18bd2096412b8653213f13442698030889f00b4012844ea13b06ac0d28091016d124607484912137026c062509993b2157c4f8509780a6144a84acdd905023b0a849c253033609d2848c429085a0f22714c43d0941389e0348021040136867148da10902389a847c04f00a20ca2846c8bd0a9e2312845c37506d22152844c29703d23ad2843c4cb0ab614e23c0c7df0f0142162ad86a48a07140c32947c5852e1f12841c2b7065a0c12397c80d0e5d41d683a8062a103018c83a80aaa0ff01b403882a88f8b0914145477f8f8a1fcc3bf47c18fbe1f02362c0450d891b6e3f586db00c51c763c581cb0eaa1c7282ac4b320aa018a82bc06320ae07aa3dfc7bf0fe6200a83ec15f010141ee28481c6a0f31e64380c7f90e0141de3e387a8a0c305a483047e390021f8c31e46dd8dba018a826c1cb209a1c1237cc7fb0df141d683286d8a0e703e40954fbb82c204ea372cfbb0dc941c61bd8b34a0df0ae415d8a96a0db0c1c40887478fe61d1a3f2c7f30fca18f2835c7150ddf1fe4377479d8f3a41363f5871897932f248268bfe9793156c2af8bc8a0d30dfc1c18b02a0cf1e14832c7fb0dc9418e0b5906181e2020282fc36f06da213282ec36706ca21cc0fd889aa0b703cc04050598dca1fec38150578e421b6236ec6dd02321f5437e4fc580c63f143cf50558db61fac3c35053847e0aa2391c7eb0e4541460748080a09f05b4040504d8aba2f0a80fc14b02b213fa7b7d01f1edd08ae11581eaa0831a442a185410bc64102825c1811ef5412616b82d52019411e34786710c521ada3cbc7f30f2d411607a80808ea71d7c3a947c78fbe1f1a821c297051d410632486bc8bb7176c2eb83951ecd3f962bf8fe4a07f199430e86a4a07b039c062503b8bce19342a25039847e0d2281bc43d08dd40463498f6906c23dac16a82d7202140d638a870d8ff21c32819cfc500c53da634985ed04ae09647b447cf8f9e1752818c69d0c8614fa807c6730d69151e349865105aa0b5c8078546a05f138c79647ff8d2606342a185410bda19441b146cd8d9a1ffa816c4a90c613fd634486011fe940ae34a86c0a053060428c50258c224092813c253204b02d413a47a3901a1e8a355c6870d55408e31186aa9f171a4c7c550218cd21aa280fc5c50d2d3f8634982cf1fc1146634982cf071e0d72157c69307261af2155c2af00ee0aaa289c5190c92144a80ec6250d4f1a1c334838d0d4d406e22484450061406634386970e6e405e34386650c3a1a9a2d0c57f0b41405611a85948f971f3435246d58daa1f2c2ea47ab8b0e162c10c46d18da21eaa7c3c6010a9a202e2ae86870d2e1ff436a87a310163e1a809c8010f494046226900f889600c2806c443087e00c2805c6a51f233e443d250098ca6027c1e381110061401e3078270a00b3fac40850038b12162c01850018d0e0e143554fff8cce157c35247798fbe1de27fec60d0d3d3f5e7eb84629ff71ffc40087d88d8b1b1437780bc9ff318447d14ff7898a152429b4ff590161b543fe854d0d2d3f762ee85871fba16541fc863f0b4d3fce30b8ff18d0e1a9a7eec5dd087a11147ee4fef8b0a182c7d14fed853218c27e7c67b02720c9239bcfcf10151b4e36987368d9f1a1c3674feb8fe61f127f4c24b05153f9e122829905150d0e1a185d49fcb0fc42d04fe381da0ac2367c245070a1b3a39ac5d50f521f7c3e746cf8d5a204c3678735052e0a2a7f0c38f06b53f7e05a82768b8f171c2e9863104fa122a7eec3dd0b2d3f6e12582bb06a93f6626184fc8d4b1a1c3524fd78f4620343bb4fd582da0d227e9c24b05420a2a7e8c7a31f9f20343fe4fcd8fbe1cd27e5c68704960e2c14986ad1f931cd43ef88129f8f0404092421780a2085a7e2c7d50db93f0e1de840685f700fc11a81db04010bc6178864505f53f060288237042d3efe18a83469f7b1be47ddc7fb0e2d05ee267854082f305ec0058178820f041c08286529f730b241ad4fb7827619ec09e4fb5858e0c92249c427092612fa7d9c64b0ca214427d8c231046639ea7d7c03d02ca02022d1c5870b4617ba7d6c1db03fd3eae02983c3087a10127d4c05104a208627d3c237046a09c274cc421083a3a627d2c425084e11ba7d1c69304a617ba7d0c43d0bdd0006006800109ce0f3a7cfc051047202027cec5870d1e19c43294f9b83320be27ccc19f05f11c863fd87209f2f08d402881db04353e56028823704391db63fc876c9f2712ec0404f81839e15d234dc68d0c0e195434d41938d223e020c8c191032600c27bfc687057619a41aa8f7f0d4d3e46366880e9f1f0ff40184f8d827214523c6c7a3098a0f3436a878d09d1164e2c285929f170d741af86450bbe1a827c4c691088215127c3c6870c4610e435286350a6d1d76369875c9f0b0f640184f838d22133c7c0c4470a7d3dde3488f769eff203c3a6c8010e993df634387a30f4a1b5436687fd101e1a5c2e086a49ef7094c1af4f79859e0e7a7bbc4471eeb133c2a34f738d0e189412286a70f9b1754407834390021f321a0c34300f60d027b8c3350d053dbe34484c50a9614da7b6c80d10153dae2a2865106c13da62a284d509ae00c27b3c6750d793d9603a807b0565) (q (ReplayFast.packedGroup 6 0x17ba8abc5df06c145561ae835f0c96179435b5153859e0e441ae51338bfa44ca8a8c6e90df9453e03a82b0a29b0f1426c514b886a118a8a4c2050521451e084813ca28b0cb415b8306a28719d41c886b6a28317941b1513f8cba449289ec62b0cee100c2d3513b856e1f9289cc6250d5544de32f87e4a26b17ec3018a76a2670f342c8513183f60be2897c39f2221428616490a11f7144b611d82b0a25710e4313848ca2530ccc341512797aa100c61550b58cb242d2892c6970e6e1aa2891d0a106c1440e35c86bb0c96440a890c609223f19642c9511d811e00c288dc51f09fd442e15d910aa233056c09d511783f6165288ac20b0515444e2bf866d0fc94446164835c9f1b189c7c6510f8f721a0a886c6db0de5442e15b8aa8a21317b413a510782c20502882c2390439440e2f2835aa0131ac435790091f4544060b4834687ff0ffc01850ff85920bd287ec15d0275430626190c0a1f707ec305859aa1f3171434b50f7831a404287ac44121ad43ce0c68f88a1e3183c35050ef898613a2876c25306b543ae1648652a1d31b4440a86a89efb19747be50e7901e1b3434b50e58bf61a5a871c2531f7143860f88270a1bf131486950dd888214fa86dc3c107b9436633886290d69435e30880b508e93df67be85370b8a172c34b87370d49434e2a587fb1efa14dc40790d2a1ab1d7c3c350d38b961a92868c3e70b4d433e0c68360a02b169c2d585d7100f405486782168f2b1e5440350cf83b61652866c3bd0809432e265851f2061432631486710852169a863c4e51c5d43168098536a1870f3c3b58062a183147c27e463d8da218f2818c3cd206142fe04b80c2a17b057c09d50bb84a60d8285cc4fd0f2e1e9a065c097019540c62a490310f1d42de25a8576a16b07ec17950b3901e404c3c747fba0261b343fd46c9825a1c0436450b1812e0312857c4b5087a126a856c6010d2d42ae300854d21023f4434b50a78c5a403a843c60d0d314206265854d086a14da839c5e30d694186262905d887214da818c4e90f221e9a810c02d02753fde084813a89a7144c28884d302753f9e267853e9fbf092c1aa4fdd8c5a1ad27edc79709f93f2e07380c89f1b09143e7449d8bc612727bfcf210d023d827b7c3bd08113dae36186c88f1f10d43c7480d806642022e3c6270b8d200602690a68ff71a147b747f98d2240c23f9c36920b91b3e31286ce8fe318ac7ee47eb8c4a3f2a3f4c6931ed51f9e1c48f7e8fc319ec7c647df808e41ca3eec23f20c11f563439086845700dc11547d38c363f9a3e8c6111fbd0e1e1c38fda8f7b1a1c810478f8d123fda08bc035022d07b601b81ec83df00dc0f741eb806e07aa1e8c03907a10f3e01c83ce87a700e41e940a9806602a2052c0330149029e01980a6815700cc055412d808e04b2095c047025504be023812e8253011c094411b806a046a05ec04501790836024820c823b00d408e43d580720f5208cc03502310fd602583f487ef012c1fb43f380960fca354c6870d511e26400878e8e77203439d4743901a1d0a00ac7d500291d9e3ea87668e4b1f5439246e98faa1ba237ac7d50de91dce3ea87888ee31f543b946df8fd61b7a3b2c7eb0ec91cae3f5872a8e0b1fac38246fb8fd61bea3afc7eb0ee11d2e3af874a8f2b1ef43ca477b8f7a1dea3e7c7df0f9d1eee3ef87dc8f731fcc3f847418fe61d023c8c7f30f211d563aa87ba8f631d543d8476b8eaa1daa3d0c7550f411e2e3aa878a8eeb1d543ba46e18f721b82396c7b90e591c9e3dc87268d8f1fec36347af8ff61eba3b1c7fb0ec51c3e3fd870e8d871fe436147b38ff21eca394c7f90e5118f63f4863c8e7b1f9c31e473b8fc218f22eac7d30ba91ce63e885d4858b1cec16246e18e7a0b1236fc7390589018e37080628db31b7c03146d78db2018a364c6d700c5005636480148d971b2c00a46c78d8e00523d2c80f10021e9429e50238d0e408a1aac68b06a91a5e34286968d5b1a1c356453d8d1214f229bc6890a6d14e634485388a771a2429d45918afa164284dc04d213542462c490909f77013c7dd503d809a40f2813c611204d3dee3498f7aa0971a4c825500f8d1e403a7dbc04f1f6d08d611a8216a02b161480a4fc7807a3f1a7e1c0531f85401e12990069ffb1a347fe4fff8c463ffa7bac6911ee905ee348817a9f731a4c7dc4fad846a3eb210cc0510431086e028821a843f014410f440980a61022206c0530819101e0298406880b014c202440b80a6102a35cc68f0d711ade34786b68d771a3c35d46b58d1e1ad235ec68f0d793d9e3478f66843b014410e41ff807e07fa2a1c6910a851506348854086c71a4c1b1453f8d2214fa2a2c6910a891a76346869c83cb162c0f243c98b120f22063c04d018d032e02680ca8b5b161c2d6413d809e04f209fc04f027d050e02781428283013c0a040c9809a0322061c04d0185031602680c4816f00ec05b4125807a049209dc04f027516562c285948b3316142cc45ab8b0e16aa2d4c5870b51169e2c385a683fb00fc0fe4201807e0802101c03f04050f7e02083de87bb01041ee43e380820f8a1f0c04107c10f9602083e486b71a4c1ad435d8d260d721afc69306bd0d8634983608b2f16142cb459b8b0a166a350c68d0d411a7e346869e8d331a3434c4491809a1242713c03f1c4d40ee348903a8f57) (ReplayFast.packedGroup 6 0x496606b80df188d46ce37c91b2a4af1be408e525581ce0ac2926c5e10bce126c9268c8ca4a70bac9185251811e031a674c231045233a2927c707025549362c38c8718fe31f43178c8308fe167c5e8524b990613e463a524980ee01d41a4524780fa01fc1a44bb588fe13d45da52458a62328a921c14d09ee41e609590790a49490657385b115d91b9605286e5039548c62c2858b246148fe2c78cc4a47b05240954bdd8b0a161c5ee85b117b548ee323864d0a2948e62738acca46f0cd455b52358b0a16241f0523385fe324a8f2c03d23c948c611e82009aab35246aa84f9194948be11b8218a3cb040c0489002a2eb19543504fc58316061c0184c738c5a3d9a489c6170cba3fc243fc65923c9001e02380071b550fee7e28524863b182c2c9411b82c2142409f4007809637ac00389251be9001e0248dc3000e0c5c8ba4007863a012c6f589130a1237d41fd80071bc23e5c32c922e800f48c46d1804b1bd6244c2848df509e201246e184e5000e21fc639858d05f636ec17083451ba5001e27284f1000e015c02c82db02361e8637f87a10a4948c60258deb122614246fa831d1f8e0bbc8ba4f97877a0f821fdc04b1bd6244c2848df509e201246e183fb084a3e5c6f08dbb0b1e31cc2708df898e7002402b80590a4a0f4c3cfc7670f3d244e6398df5122601f403f8681068e374a489cc731bea244c09f815f22e9244e18e802d0202368c917865907c2378427289130d02163c6e982ed1b7548be0248dc3068a45d2639c04b1bd60584287431d809637ac18e892582c21424287c4290a550c8622384a0863b0c746db815d1bea01246e1804b1bd631cc6388321124a16948ef813b036a3764287910122eb1a046e949258092370c0258deb18e631c4492802d0056042c10d850d00fe1022492c15d0092370c0258deb18e631c409f813b0a1a06d40f18dd90436143e11b82391b960ea46e94321863a36dc0248dc3063e0c5c6ec8dd30752372c11b80f105610c760248dc3009637ac6398c7103920c7428683210a1e0c7c18b8dd90756374a287c04b1bd631c418e8c730092370c2d291df0a1a249409f8dd3076a453c6e5450d8a1a143c329431d8092370c917831d03c648c48ba8dd2a4630ed47e08dcaa45f08dc11c90a39b960ed46e9492582be0d1409f82cd021a194a190cdf50092370c0258deb18e63dbc6f083211f2e36ec2cc858f1226147c4924321809e0c8418e90a3084e15e2916c23904353f1e0ad8fc6a45708dc2d55229859e19e4192522785f616a2912c2d504ae0d6a911c60907b2166a910c61104ed487607290be8a8f06542a3921ca43f11042a1521d832a3da41b145478ca2151a90dc16f2433132c29e521787061ef4199910f102148561c88f66a1a713142ae90d2a42719a47f852118dea1c4a907c3b10d05483629e86d1102a3ffa905c15d027948267e8853aa40f1a5c7e8905c9d2739fc74983a91d1548160af81408a8f15142268546a10b199c84252038c1609d2863cf43218e3d82405c54b10154806166810705f147fe3dc87daa3fb0b3c1ad43538b9e0d4c3f1473d8f9e1cf28b5d16b1fe147ee86d83dd077a14428fcc2b70e7547de3c08486a3eb1a3c33a91f3858e194a81bc4b5206d02ce05982b0a3e3192c17951ef83f6182c13851ed9eda3fc28f5c2cd02420bd28f4c27904ea07c412a8030a3cf049c7da4f89899e3e228f2c60b222d428634990a0a3c704f41ca813ea3c306d418d8fbaa37746ec1ee51df821a042c32951dd82c2142409e447988f21774238471d81be1c7425751db85aa095c1b051d988220eec08c876b079d475e3058594800b0014053434582be08e418b83449f430f841ee86091f4147563808128a3a7177c2f68474a3a30bac09247758cb2166a251c7750e15127624e84a2a39f012c0238e5ca39b18a435e516d80fe45b28a7c07b229d472e12d82aaa39308fc1584e298c5a38a28e3c5d70bc611d23b5c76b0dfd1b1604486c4a38b01fc15851c3884218bc14582910492093406a8f6aa38317742f68270a37f183c236c6570d41119e233846d0bdd46f616582d10689463e071918ea37712d4202410f821e194a8dcc0e9092a031a8dbc0f9023146d60ef8200a367045c00580a4861f0c6418786528dd71c9c3755151a2a204628d8c0fb023146be37a87b6a35b1c0c37c8118a35714c438251a981f2046437b87010fbd1c460428710a34f419437851a58c1617bc1338594a2b7045c8ad812aa3470ef41ee4711817a468c378470581fe05dc09587050e21468e83280a6a34305dc38686e2a33f023c07180c4a33b193c3238326a337111c2a24f8fa13e45c428881371f1d466611d8200a2b3406c8ac519785ea0be48cac23d03fd464e0a4918301fe415637987050255107e20f80df20a946461b38a22a31f023c05b40bf817e0e728c6c43d21ad462e26785149efb156c7be518986ea28da2e0c5c11fe1461e39d87eca30b034c0688e7ea307022405e518181be03546d7517f82ca0be28becd450b3e33ca8bdc4e3023145e605a82a8a2ef0c4c8bac15f068d45ce3aa870aa2e3427c28a516f84960a3a8b6c07d068d3dbe2128f6ea2d71ee4408516983ae07aa8b3c26903fd459607382a894230dd41b483731421458e3228360a2c305740a0515f81ca03228aec11722b71be438151598c56))) (q (q (ReplayFast.packedGroup 6 0xe044d453718b66281a9b7c47908ea010480653658d824d941bc936da39a4dae50385b314114da634484c50fc54d9e19a8a96a6cb1b041bc91cd26c64d942d9838116654d961c08b2ea6c748542f28fe09f0b0e0459a41f583ea3e129b0c2cf071e0d8a909c3832425431684284cb0ab64314407535f84960aec1058749860a0a2c7e68748a6bb3ae41318d8ea3e318fc8f850e184a243829adc10102794d6605a81cf034d13562258fc5089b15042a184d7089a00c2225c4d5089614fa9abc441016a184423b535184a60b243e881f126a14d5601f8071007a01bc1a382f0a6a3094c81387d10c2208ec158803f00ca412498342119f3a4d54108934d26a14d56038803f26a745fc179421183e20794179821122fd4d46018934f80a64cca9a6c3c526654d2e0f881e4a69319342f75347839215ca9a2c39f07324d0e0c08f93859242ea25ec4bd1f254d069a086510a7d4d062a1853f0c86135417981f11f894cfe1298270a67b183c52f5143a2861794986533b84a647f28c6c4b523194ce626790dca3331844910919904e91fe68a782b1024a074c0d547138d3e17743fc4015802a1c4c0bb4beb8b6e2faa8acc58722b1448e34991228f9b1a1c3e650e78bea439a3cfc41b0f3d3e862128fa08dd7088c37552ad82ca4ab290bc65d242d3ef60a78fbca377109c8dd51a58b0a469220fc157083d4b8e07f92e2a09b03fc82651af811246ba2e8c14903950d4e2e88352a66718a499952138c2e484a82dc04f20b54aa606a92a8a557035495552a7883a4a9a94ac14d252949b6111926c8e23033c38847fb8a961fea8bac60922e94cb6076932ca653058499452af847a4aba95fc15b257d45a61119168a4ff176493f51d182ca47428f0c10b23c1459e11d9166a30b03548c2518181c2460289ac5f522691f7e0a387de870f1a2c1c34007808a001a7cbc4251f2d4cde071925098e70e546395335885a48d28e6c671239943ee32c90faa19b1094866423583b608d27e1c4251f853eb601f8faca66719c42d347cd8afe1f3480b530d872247f2873d0e72425488e166930ca0934034824818506c11e860a987a084ab19640fd87d1244609541288031059a048417c53319f221ab2827c23f209d4cbe1ef8029016d4cb611d826905654cae11d81fca653142c09f53278fc61d141825325885e14aa991c60d0d414c860dc90b0a63f19dc2d5531d808e053436d511f83fa447c0ff531b8452163c0eb81eca2f708fc8a78346879f03ec0a9917a801300e43b286db00120f3a98cc0e7217d4c5e2f285ed09494c562eb85e504e14c4e07480c6a5db03bc9765311813e02742f7530f88d64b42986c2cb00614c2e07a82aca0b7057482d479f8f3e0f3a875c69321d54c2616582cd20354c1e85d8fa3260b06240c29002a1df153c87753038866117a980c5890b0e1934323851125ff109c20349f393e6276c2ac89faa5fb1bbc38080bd001604a297dc61b051d4be61c791108c2b15fc30a86d4a5ef181c8ba52f59f72195c979c5df0d4140be0ae813d09ae14fa238c47108ea18247cb4f5781ca42c27a6d02f1c3d1f9e12587e69be737cc7ab84811e9949c607c9270a36f051c8db52f182be0c4c09d4fab893a3dbc9688fab0c5612827d0d0cd077a3e82977c58f17b54bb623580b6822310148d88408821f044408752eb88b64ba604280cf014d4b9e13385eea59f0eec96752e58a621582971c0d12099006600f801902ce10bc04052e188520202954c08925514b7e213849508094b76215846b07b94b6e819871b039509e622883dc84df09bc2ef8278a5b31c5c0e552d789460fda950c16b25411e7e3cf8524a5ab07f418e8200a5a710b429543b9805a0ee409e84f107e54b461de842507b946be06a84830a6202f48d78564a587053c96152cf88260fca826c149209a04aa938c147235a49c2966c1ad228d4b2e04292c9819e02f28efd1df02794b1e0b68346a58b10a420252c381f23ef2960c3bb09f60fca95fc101037e04f295ec315061a194a425c6750d712126425884901014aee31686baa57313ec8d452b78032007c04052b5802e007404042ed85da0b9c32952b3882611fc25751b3a0ca46ca958c45d014d4abe1738200a55b049417482ef0ca546c631585a8812b053c8d84093812602542f752ab890602f2954c48101791b7601a86dca54f0eec2cf83f4a54b06f485f52a382c2451a950c03b01d6020294fc62d0d794a7624e843d093649a48e3529b872a085a1e0c3c107c54a6624b84990bdd4a5e27391d8a52b13e409546eb81521bac8b4479d83961e742925293805e0802948c0fb02a6138c3d0c7a102314a3e0848fbaa51b00a406341ef8446075c0f7528b847a16528d4c14723514a2603a80790a5518f631e853a9f7b072c7de811899f70ec41d98cfaa50f025c801519381a2464a93fc5e924fd4a1694289bb06f626aa942c37f0706266a941c0d118d14a067b686a8a4ff09dc9308274a4fb18bc664527b8c1e49e632086a097d716cc5f5527788ae036c055527585be054408b5273828e49c607c8128a4df161c2db85b1175a0f345f9526d85c645a2935c0e324d3023c0615267807e00ec13b526581ae498e04380a4a4c316142c59198a4bf03840698c68a4bb0b8c566517f868245fc1a3525b8842107469c505783ae415a92bd2570dad) (ReplayFast.packedGroup 6 0x18f6199837d0cc64d7c3458735017245bc39987e50c7a160c2c0825b229e3efc07382b1044207dc66a887f006e07b44a587270d951cd69e081c48c7b198c3f293c119fd0e1e1be83868c730b2c9a543878d7e0e1c1958333166622ec45c86390fa613540c182cb27590e1e35f863d16660e1c15d8663277d18f635f863d0d7e1d3c45d88b90c721d445934639917222ec3198b0f04aa16dc5964633898a186c125868b0bee4e1439a86330c721d4a3a7c1cf0d7e1d3a3a8c4d503060846013802b059609440f88541272a079432182111f291d3e33182bb0496186c1c3935f0ea21d3c7e6874725f60a2c18385b70172081409381c7278321fc35786b10b52308231ec63d0576198c1508387277f1d3c3a38305040a082c61593bd8c5219c42d453bb872a47342d98b7ea773147c2754ee58d7e0d6477287aca76f040c09247ad93720d944cb47538d161e9c3d687e50ea6173c1aa53b59f8e068a9d9c42d07b94e162a49384a76302b40d34e1783a2048c77947d98b6630823acc7590fb2385a9d7c4390a754eb62a081f10c860bca39ac549086a1cd29d5c5b71411488630885e5238e488493381f709794d2e128934aa75317742f68276a73710f49cd53a788f2109423853a1807e00ec1374fa3832e040c0d54ee586b24e8477286bf1f454e9610285a8a7431afc4dc5371816a40949b881a6a72b150c26a81f1238147be35f91ef17014dc62b791d2a3df21fc8f7511b8cc2446a9b6cb8106ce2a02770cee10ad23b7a945c4bb07c147be2db8b78a2770a845c051318b6e2e02772c6bf10fe3b92816c02d032d402608781969f8326e47d1c36712fd3e1632c91309e0f304c70ac5b71831384e331913a9a1703b405b47358e6a4e12302c19d04ed146630287ce88cf07c413b43599f0a146435f835908ce0e4c1df4cfd833a0bac13747f982124bc23acce1709c6139c783463d85422cca1dfc2a114110d661ac86bf08ce1abc35883930722342c1ab8cfd22f60efc85a8ee4877f119c1c883930d7e0d6435786b11a16061467e914f22f64d9c09283bf076e1d643a3863c8fb3384c2708e148c7b265c4d487d90cc6081484143bf831a1afc0e48ef30c7909ae0c2914f024a0d5c0c486b104a61afc34987f9035601a40388237047609ac80181e51f464024018865b077e165a779c0b5035518f61c989f90d1205bc1c889cb0c7a15246924cfd831a0e441c982530d7e409c67e91ef1dcb28242db8a0099fb05bc35f834126ce33e467e863d932e26a44fc89cb056e198c2628549086a18f2685cf9323b64d9c6858fc11dca0edc3ac87470fb3265c4d486632106082c3ec4ee5a1760b5c7c9914f024a07240d24d0b9086211c87b939488cf0d6435f904b26d90d6635f90a5251606340c08189030a1a4c9d0835707220d6423347d98b52281a233c6b10d5e1afc23347d386662c9a30ccef71de6138477245d5887214f2297c6192059119e155816f141225fc4d489f90bf24dc430d824506661a2468589cb0a5e17542339101047a3e6c2db86591401119e23385728bab26a4331851d02da1a0c1a387f504723f342d487d30416281a233c843108e400c23385d5035615f417781f51401175634484a7096a18c44ec87d908720d0a297c689048a186c2fc8ed31daa33e429785b30baa281c36993a38b5208143e953a1a516060435f936ca5174e64945539f80ee01d41a3537186e2265a945c6bf273e0e4c1c886b10d5e476c1558693141226a44fc8333272a0b241b085df0bd209649c7928b034a440411c85a926e14a2e42388430242048c01892ad05de0d1c9a6928b140e16bc500539586824e529b3c33326cd4e569ca938f13f14e7e1af835d0bca4e7632586bca73712d425053998a82150c32885ed06c14e5e32c81f4a72b0cd44cb5393854a25fa9c8cc250b6230aa78cc6490a89146628c8f190d814e362bf866d04164c9a9c2c4c527093c6678c82530c1e1a8432283610302282a9c2c4350a753a2676683b31d113c66129860f25ee1a84322836103023c623fccfe30ff1146628c86c0a023178c2374fd7877e0f8a28cd385055614627dfc23f068d146628c816f030206349c6901125ea195c99186a10bb217c47df8f19184e306c5d884c5079a152421a8ee30a7609847eb4fbf85920f8c1e083e5005e43ac03e807f03fe3efc1795011a71a3c641b88af2933316dc53d4519a5e64e341b88af3113a227c152901115c64e4428c8998a7230d049c0938f9cd23b4c2988ed4a5e70b2432b92f306c14e3653d85b715054e1697b86c09a1713142a484351a164e120fac6090b2607d42ca5383877e0f72031c0630f1612ba9bcc5950b3210941de860907b94dce330851f0d054d9614b82a115053e167c286bf26c93e169c193791f0a4dca9c5c16702494e26029840100614de69bc8f1914154de61bc9379059e4dda9c3c07f0a554de69bc818106f23e2a9c2c7350a754d2625384789e3316dc5014f1182c204f2746ce8d07520eac7404f09a69214fa693cd271a4a1cea726cf1b1c9a13ec7884ed18b66308a70bcf191c2e13947844e8d9da20eb47465383a5ee4d929c0c33506662a629bfc4c50a754df6027804d038d4dee9688592878f0f1c26c4fb39f663eec28d5379870226aa7c2d0291f094dde0c0835ca6e70de4360937326eb47f42f28f66a6e7)) (q (ReplayFast.packedGroup 6 0x1d860b785f50a961a5c3fe84c50ec126661db837906bd1d861299027144a4c348bd43598522184410885f50a961a5c3fe87a310061e4440287bb098a14ec29c84310b96173421d843906b20a843408631133213a21acc4510bea1a5c404875d10061ee43c888050f761ff43429373221a16dc2de867d09d20f441ac8760a21b4dcc12984510d061cec29082b5054218c488680df143d44361db837906b5349e10885f50a961a5c40187b906661bce33186830a3a1bca5c6ca37147a44f451946f38bea1bcc34b4a4f8c12165a512d0bb056a349a50fc4af0ace1ecc3c146f390121d7440287bb0542186c1c086310de60eda50cd2d10cb21662379c4a7268d185619985b726e616cc43f8b99171644f45d3429184220a4430a86f3143228440b7915304220dd41b98a0e94330a4430a8a1906ea0dcc5094a1986ea17d42a5869710061ee42d9833326e620143dd83731432287c150861b227a18c42548a14903f16cc5c6461585221bcc40f8a4f0bea152c34b88050ffa1a1430a83750b6628f48e6839512dd185657b8a25086a091430a8aff0c5219c4583d1ef0eed293e0b7911122a60e4c1ba896c903f17d42a5869710061ee4199866326e61a0c2de85bf0b66148c40f8a4f0bea152c34b88050f760dd4513ca3d146e0a8430d913d0c6212a4519481f82de17d42a586970ffa1e8c164911106c20de41c9824306ea289c830881e944f05bc1648361048620143dd8fcd0542186c147881f090618c240fc8050f763f34150861b051e18c4022808901aa02f440f910c8de717d42a586970ffa1e8c26293850a7610e43798a27149f0dd45184a27944e29161c89374944f0dd451346f390061ee419993730b660dd45228a49227a293a148c2910de62c1c889932706e64d2a9afc3950ea54d2e2d98aa7239a0e544c2532786e62a1a8f7c3792399444e2fa854b0d2e200c3dc88050f760ccc9b985b306e62a6c7f7caa1154e0a8430d913d0c6212a454e4b0782de17d42a5869710061314129930d1ef642ec1bc86af0d620e4c15a8b0706e6260a583c7470d0a0ccc3319113060a08141b985a913251bce2fa854b0d2e1ff43d18803098a4e1429d84310b9a10e4379837315351bce3428253261a1bcc58385b70c5a3fbc58546f38b6e384c55b8aaf0c5a3fba36fc5b715f90a468f7816f1f260b6c2fa854b0d2e1ff440187b90f2220143dd8fcd098a1a142db82a10c3616cc318887f16ea2cfc31486710b5212b42548205169a473489e837916c20a2c14886610a3e4dcc2e7808b049202f439d84eb06661bcc07e86dea3df17d42a586970ffa1e8c26293850a76174c2e591ef244316dc43f8b3ea3df201487183790d5e1ac443f8fcd0b6e0a8414585b3040a16a45d351d3888218449ab90d70976437426a844b07c2190c8c8c1f30b29452e7cb849a8e6b15fc39a502582de3a9622385428acb1ecc2b24cff89de33fc08a80a303412bce08a84ea8eaf1394752473d816a474c81243598f66159a108c35904221cf45c1875715e646fc1b38a82a277085426a4af386ca2bca837c1830a813e5628e87e09e0f133c3294ee58b6230b267fc54922951d5e10886c08ea704e40e142d385a600c239ec73d0ea61d5a66ac6790b552bae2918f6a8fa70f8423c473d84221d5c39e87d30d812a5e306846c94830f2c08a84ee93330f2c253846e8eaf0d6410887570d8125860c1921e92bb16dc5bd47d99eca3efa3e9c36725ee26623abc5b725ee2dea3a9c2110d820d9497b85b715d51cf68df86c084230d6435f8ee504221cf43a8c75106ca46423a8ca4106e22aaa39ed36d0e7a0e549dd91cd0b661d5a39ec753214a0df42d987570c5219c43a885b70b52169c39e8b2c8eef3f349d147518c36092c15d83330ea11d5e1b38a7e8ea716cc5bf86290ce216dc2d485a716f21cf611a865926f11cd633587e484230d6435f8ee504221cd439e836515e11cf61ac86bf1dca084439a8753072a47342d9873c8ea71afc1ac8ee504224d9c39a837d0b661cf4314867120de092c15083650c362a5c3a8c663274a1d2239ec36515dd1cd65c08aab27762c0c331833517021a3c89d861b0b662dfc31486710b6e2de4305858716060e0415b85a90b4e081411a90830e92165c3a282430b9e3e84968936926722dc2108c21123dd18f6492849c84231afc1088395239a1b2c1088395239a1afc31e46cb985621fc2d88c248c7b21fc22fc5b70fb1107e0c19040870f02d470b922084231afc1088b330b6e21fc59642838afe197c9b44211870e05bc35f86cb12c6257c141821118310a0e1c3816f0d7e1b2c9ac81cf0cc60ccc1a8834f06fa1a2c262817102e60a0c20f8205264e17243a4441f898a25744b0837d0d162ebc2a48435083e309431e90fb0c424b449998c2a883f198c199857d0bfa0f343f1873b264e1cf43ab87ef0eee081c31383b70d06107c22f42838d7e0a549b88baf086a0a0c43f8c24850715f42fe932705061cf2108c21109a91b2e36586bf06fa0e1c1a783510666198c150861b0e92081431c935f02de073c3a885b70e6a013407382b100e213543a74751839e1b2c35f837d070e0d3c1a883330cc60a8430d8749040a4d7c0b793a10b6e1cd402693950e9f21fc78346cb8d7e0df41c3834f06a20ccc33182a10c361d24102816f098a05c40b985b7039e) (ReplayFast.packedGroup 6 0x4a7c5e2454786f21abc358839114521ddc591446386660cd419585f504a6118c4028fcd0f76151c2d987ff0bea1abc35883910542186c2db86310ba6129c2d485a70b9608d496880b9064214dc58584a91625174e5498b29059242d22a3c333066a0cac07ec5b301fa0e4454785b7059242d459040fda1c6473456e40b38026084407e80b30a8e159490f8375030625ba2b2c3751471151e05985650ba6151c8ff93728a8f11042a345d3a672232c46491d28acb16dc5b5887f06e62a8a2b1c5b7119a2a8c12a8b6a8a8f17d4150861b0c62129c86b40b3816614ec05984eb04a60dcc98688af151e0b161c39350816702cc17e85b70b660dcc1ba82c509d7063490f42c594da29ac50d86290ce216a43048659100d02ce17e85b70b660dcc129861124ce13ac16285870c5219c42d48ff9046a3e9c9d480b304e113ae12986110d1e110486e8f090ca21ac41ad42c5981e24c412a8adc81fb004c10880fd09d617d416284e9100a200c3dd87b926e616cc1ba85f5144e28c219cc5e31fcd0b161b982c506e60ce42d993730bea153c2db8697100a1eec3958fef0c5219c42d4887f00a21b7c468913b16d513ae275853b86ea2914514885110a643da148c2910d2d14e659188b51166151c4d244eb8b6e094c1b9930d03b213aa29bc60b0b2d13ae547887f1641118e34b854f261a2c2445288a721ed03f600980fd0cc608442fa846309d2200c3a387b926e616cc341851d07020dd451c8a37147a19cc26786290b5214541028127061113a634b83750a9e28c2231c2fd04220ce49b985b308c61bcc10844638a9e2cf459d8b41086f05ec8e68183072d0ce62fa87ef0d9a1a5c1b9854f058b488454d40fd802603f2104c18d02f507660c6939881fb084407e85bf0b7a198c2fa82910d2e200c3dc868306ea148c0ec82a1070217d434b88090eba0edc30d88050f7618c440187470f223f343bc82090ff90a462a7837503b3216c42e90f7149503f610885bf0b7a0e042d9861b0542198c2fa80fd0d2e201440187fd10121de47e687bb0f221d1c3dc875d0c621a0c1db80df0a4608240ec86290ce216a410283050c760a42104c0df0c3617d434284a9052218dc31d84c9098e13741838305008e082416286d5051e10dc05e8337a0d6072a162c5d3049a118c0198f6a852314dc0e587190db64c74024830881fb094c1c085b30542153c07e866305fa076431486710b4e4b4414886830a3a138430c917b1e150a4633886290b52081415787ed0e860c1415a90cf138503f62a785b30c360a842fa80fd05221d6c7e687bb0c62120c2e581d885230e042d982a1076e07643148671055e19c431481c90c36198c2de85bf0b52081414886310fb61f5c3a387b90e5e0c249b986830b96158c0688827263a1ed2148c4a7090615cc2e5851d221e1cca0eccba311d623a487b40fd8a9e0e041b9861b054217d40ec87f50fee1eec3ae8631076e16f407e41d9a6e618545578ab31f062ad207ec0df095e15943c1401384220a4469382c503b20ce419b83350a9613142fa869710061e4429b84510ffa1e8c40287bb1f9a1a142db82a10c3603f42de85b30d0219fc318853b09d213ac1e580fb00262dd48908aa683b30b140ec82ab042217d42a586970542200c3dc85b326e63bdc30d85f5100a1eec15086311f9a14e424185cb0cfb0dd451e453986ea2e32162c1d91a4e0a4410882c506720cdc19a854b098a17d434b88030f2214dc22887fd0f4620143dd8fcd0d0a16dc150861b0b7a16cc340867f0c6213a427583cb01fa14ec0b780fb22a6004c5499121165103f630d84c50a96174c07e42c58556084422882c502de0a842fa854b0d2e20143dd861b0c6216cc3fe87a31f9a13148a9867d0db2417424185388db316f410885f50a961a5c40187b926e6287c77b467d81aa14e62e5835986ea28b2162c61b0bea152c34b87fd0f46131429d85390ba6173421d84390cf90766693829104220d640ec86d905891cee8ae81288dc303ec08b46d986720cdc19a84c50bea152c34b87fd100a1eec40185b30f2214dc7e686850b6e0a8430d85bd0d0219fc31884eb01f61cac009c6710c5216a4102861b239a172c1bc804501aa470c36c858100261b8439d472b96ea21fc5534537806a00e427742c5842217d42a5869710061ee49b987fd100a1eec0ec85b302de20243ae87a31f9a16dc150861b0b7a18c429b872b058a15b424185cb15fe2d8c9af89b48a6f129c262854b0a6e10c486b472b8c220b1423d84830b962bfc5b18b75136a04e43f085130c863f0c2c945cb8c5219c48e685a906f24522162c451143e037c1db8379239a46345a741d98bea152c34b87fd0f46131429d85390ba6172c2e6843b08721cac2a584c508a217d434b87fd0f4614ec2e985cb01fb173421d8439066a17d434b88030f2220143dd8fcd0ffa1a142db82a10b7a1a0433f863109d213ac39d83d101fa1d8c3b382c50f0a076425780d505191cae228867d8bea1a5c40187b926e616cc3c888050f763f343fe86850b6e0a842de85bf0c62159c39587b50e761d9433e83d109d11cae50f856701aa1ed4146872b03b208321acc2911a4e08441ac816f1f2616cc3b0833522a62a4c3148671055e260a3b0c54b098a1d840b782530bea1a5c404875d10061e44150867d133213ac0e481150349)))) (q (q (q (ReplayFast.packedGroup 6 0x16b289ac5f50d2d44a6033812487fb0ff41e45121871a2bca80ac59325a2405288dc6430a7d445e2a790ad0e6e3ffa88ac1831d49444e0af813ea21f185c873510d84961b5287cc53106a914662198518a1431a143f187e5101e200c2e04f919f224212785c657214118ee33c863a86730ce478546d58c4e10cc36a409d887202727edcfdb102143a62f282748b83170434b50d1834e3a9499b81c48b4318742d050cfa0261b3487c85d2a1970e2c57944fd8cc2147c261879721a213f22f9c5f30f9d422e07280c4a0d744d434b5067831a42ea169c54f21590b4616882d2a0c3060c0bd502fa016403c0c1902ea09303440e550419fce40c62f1900ea05f178c7ba502ba2e61582805c397143d3fbe1ce8f329fdb091414b91149f4f17b42a24fa18cba3b6a7b5c03f007a0be2785c6730d793c260ad935a8a731a8c29c4ef7860e049c28a4edb870a2bca746d0b30d51349e3128b8c99ff4e741b14b8da0161e3a399c60b0e652db62ad90ca96c7491c1f246df8dbe42ea5a7c20b0b412d062ae9060962717e47f64b09a5021fb2583c55b21bd2bfe2ad90e90fa92bce3128ff0955f1ff47b68912954f47b43fe4a939f2e3c2a141d0170506203a536c1c70386290604b80c6945b060497c4a298a2a144c2688406944f4cdc0e04a25846e0aa250fc6730d71286603c91c4941f147c78e49b5831a3da235bc6750d6d2696261866113490abe33982ae934b1ee43cb851f26e60cac8f384fe9263049c49849998592094c98387d103e2412249bc42b07c924ce1ca8f6692630cac7da473b81f2051c39d48eb94ee16c453e48af915e1fda474c367143523360c08978916b094c98648af8fda228e33191f890bb1a2c15d8663230e1fda42dc2c702460cf417a4853885a0f92413c2a10c3618c22cdc041007e166a404c3930de506860e481a0900f0e4c82547f78cc644a23edc4c520611dde1ca8139038d1dd626193b88ec3130c88d475b888211d23a9c57f0c3e10e43e747438afe44da230c4a708c2028c0d3473383f61dd45208f848e5f0e3c0e781810ea51bee37d87868dbf06041cf45218a421b7a379c18122211b7e29192da8db311d4362d28b08ed19fe2f38652832b065490f467d896a15ca31dc62b0b4d18660938205065118562c783d08ba7152c9bf40fd81fa029a2e5c2c906c1158e1e693028a8f0354257853b8d8a1e0a29cd34521c513ae05a82aa886f0f3467f42118ae6069428e8af280270844009902a82eb10cc3e7409d8c4e1f3a009c01306d20842009c013042202740ba843689d34104231c183136d10de1ba8a3e82eb05d446a88d923a613545a1854f0c021a5c40187b9086e118c554833526e62d947f384e90bc63d9a274c395136d118e43f863916ee08542d88b7c886f2c04199846326e62df421b8b6482eb05d45b744d780fe08620bac175239a2df4231c22b0b6221fc5bb417586f21abc35889b7072a2c040ba822b86e62aa20bac663066613142a586850456201440187fd0e8e1ee43d193730d062d94291887f16ee15f42fd85b10fca2df415f913d0b522d44102862703aa10e418487cf02560934381870f02e908ae46a88d90d2e43943008b7704aa2d0a04ec01304220274115426b86664dca115c22b04d50d6614b897c84d70dd41359111030225f2190c29714410a4614b8a6e84d70dcc1ba8a2084570e4c107c37512f902760098211013a438c82583731329075626293ae813b076400983930722269c19983790422083c3fe88090f461d740ea83b706e6072411589c9013a409a115c9951f2605bc9c289f683ab0e4c14a81d5204e27220eac2110c020a6c14f829507260e444d386630666083c40187b90d06148c29093730ffa1e8c40287c10d621abc1b993a1132a096c7c9887f02de06240c29385126624dc5fe8c110dae16c41e68721182a164411585a703aa4e22107c393041e43941b9826a813b1ac405a9351013909ae4ca887f13fd083e2a589f683eb059c28740fda0ce12ba059c16f1f25027613581a68027084400980b306560cd4199820f01fa0dd40fa933921ba487c22586430ca2192432684d705220274508908b10b20bcc17a84d50306048c9ad81db064d0a4686e8643052107d646785631471027634788a311422a1c2db85b315fa2bfc30481f50b2618a480a809d1f410a46308844126ae435c02084bb23a60f8488b887881fb083c1998335065614ec27580fc841f0ccc19a832b0bea0a4410784e9100a0d643dd8fcd0bea0a8430d86310b660c8433a8463239a4a7c5a084a9169d118e33a83790d620e5433e877712dd0c86253861b08c62bfc31683210172172a1acc5f505220cac19a8333041e13a44028afb0cea28e42d98b6d0c522c1a107c5f506b214e440286970a9e423445f8af7153613549a0863903e2083c9d491c101620ac229cc7bb1f9a17d4150861b0b6e18c42d984a70e5618a48e685cb01720c8423183950a7212a44d64539953a21fc5a6446395ee12a457c4359954621fc2db8b6a852317d42318291100a151c1998335065616dc2d98359239a14e433a82cf064a48548a985e3032a3f9c951902f0ba50d661bc86af0d620e441ac87770b52169c5158a0f046a28622a3c3330a8d174e19582a105561a047468eda8a8f17d42d987bb0542186c3188547239a2e8c59184a90cea) (ReplayFast.packedGroup 6 0x28027e7c6590cae190c98849a58cb2195c5f786250cae196432e86430c7e3f3c602851f267a485c3528b2d134a204299ec55b18264c468378a009f9f195c32c9311267a2de48f78fcf16594cf6888818114013f3e32b86590cba190c1bf8ff110221ee47e7832b0d0614743f08a009f9f195c32c86451f9e2802993cb3f0b9e2c2a98ec6570d814c4635180130cb247345f58bf397da16c45f9530d8cae279a957c5b717dd466e3518012a157126c82bc42908114026150852e9ff74c448044ef781e20aca696cffb104d25761308d9c8e5725743954b7f854a14ba395c72b16fd34ae0c1919a96fb13ec7a9472b8e562df2606c39510952a162ad90aa947b0adc3f1495d96fa16dc97b8b7491473db476d472b8b6e0dcc1ba872b1479227611190568e8b079c569473f875a3c120f3c95d00260bf41a0833323de198c6968d2b113a0adc1b98371170a25a44b58a8504a643dc60e84c526d2384c45788a30e8a1e9c28e851f0e7e303477b8bb30fa23c7c0f384e305c93bde9c2816f21763dec325865106f23bda44ec95d15ea227c44e91ef155a0bf41a08333002643dc571854b1e3d257617e8341066647bc957895d155a227444f89b515c615240098f1e92bb4abc17e834100261a6c19991ef261a1a7c2ef87e912ba2e0a986c013261a35841b88a72a61b152478f52afa61a004c9578d6106e22952986cabf255f004c7fe49b5936a1fa236fc6df21d94176265855920b941d683a9264a3df0da48f751ff81f21b728f7c3070b9e2fec1b3836514c646fc56950a1886a1f3a30ac41d0c29199633391ee8b4319942d04a698d7e42820efc1df255d1fa60c683610c8a29a43f451ed8b62169c61651d394da039c0e350a1a2b61a64850863f20e5456e2eb85dd22431ad4324853ea237152c2a78ba4a1f3178c29f4d618c1e1a7a474c07d11d1357611a93789a6b16cc2d88ae6982f08d42d44a7f8d7e1a6a2cdc6070b3529a62ee86a091d301d425f486f81121c12365c1470d9521760c181c08d9703e48ad45cf85fa0d2c34582bb10de23a4183801306ca0da41b385cf0d964364331902f14d21fbc42e87e30982130c83789f090bb15fc42e46cba1b22a043658af090bb436453f8aef0b6e21fc61045cf86d20c1c00988e910de21742e790d90b66305a2e7c3690b661314183801311d221bc86c85cf039e281a42ec369060e004c4378c19098a2174504452f8bee14ba474c86f060e0da46178367150a0d9457a887f0b6e30a242ec1cf0b9f0dec15d85750a3a1fdc42e87ef0b9e35746b0874d21f121be4378307002623a25ffc513084e28a2474c71311d129a61999373181216cc60348e98d3e1a74307865706ca23a2437c30700260ccc17e8ffd0d3e1a74307865706823c7c2a4836506ce284a2e1c16f04210e2633b91fe860f198c89083670b860c1c1b292f70712195c5344389860e21bc97b880f06ce170c1c4866305760d2c17e932317fe34d42be85b726d229ba69ac6a3149a29ac9b48549073234d25ffc30710de20443dc86a10bba4bdc199937306ce170c7f38a650b6e299a437c86f060e1a8497b83670b8629742db933c94d328842db8a1c90df0d9c2e183070cae0d9450b474f899e446c35045c3860e46fc17e8341101e0e24351866305760d2c2e1833323da21bc1b2874e8b87170c4378365112f2b6c2db8ade90df4bdc18345c390220e2415d866306661ee43fb82fd06820c1c30786a30d160d2c97b86a10c86170c837839b1a321f941b284db0e9f2b342db8ace8b870d2c1cc8f00860f0da4183435584a2085a183c8110f720aec3a7830706aa0ccc1b385c309964dcc530866305761a2c3f2857d10fe2fba2e1c80f0cc629a45ef93690afa474a1aac8110f720ccc1aa937306ca2b421aac30706ca2b62185c3bd07bd0c1e3a782bb0cc60e2440887470616203c3a687b910261f04278833306ce0c1c5ff82db261a4da43fb85cf0b8616042c1852306aa05cc0b8812b0e061b1c01c889710dd4c36530887f260f2fbc981c5b717ed2ffe1c482bb0cc60ccc3a7880f0d460d2c17e834117fe47b69b483991a312ffe278874f15a220443dc87470712198c15d832f060e1a0c211814d0a4a1e64380846102e204aa3a7c8110f721d3c8f68bff06664dcc5f451ed8e9e20443dc86a306960bf4199839923da43460e790d0a3db279c9b989f094e3073c8f6474fa6060d9c53883650e9e2b82981c17b02de11823f6d13d13d917063f787ed0d9a3db42e05079829a41e2185c049008e0c2a97cc5b7159905d63008174a51715f42fe868b0c4a092c3e752818cae1a72933c51d0ae9091e34582470bf21f3a7b9c4351ee542ce85986aca443152448e51eda0c247b2901c4a91779225e01b88970b2221fc4a351ff8806146a8fcc6230aba1ab28f7c6230abe1ab27a6cf4d1e6147b60c191c50aea059c0d251e7a38a05b42ba51d390fe30128e2c575264a15da8e1c2eb035545ee081938aa2933f1c0e047e78bba150a230c6250fcd08462308210a01b02bc221847487b3182480683d9006144ee1299202a26f19dc28a512982b604fa868c18321a10f661ec846e869f0d3c86742a984a60aa22e4c4c50b91446e31f8514a143446c34c47378e6e439278cc01f225114662be8518954f111c78c8fdc8b93152c85085c30b922a9c34b45ada712)) (q (ReplayFast.packedGroup 6 0x204c7e686a30c8a1a0c19582c3040a16ac19386c1124a3dfa4aac65d0faa449c1bf913910221ee44098fcd0c8a190c31f81391f2a1a0c19583270c4a0814161c37f075e3fa2145d327224e0dfc89c88110f72204c7e687d50cba195c32286430c7e0b0c60381391f2a1a0c1958625064e092c10283af05150b0e32b932712aa2564893837f227220443dc879710263f347fa865d0d0e02fc2be86450c7e130c9b987610fca407c2dc85bb0656049c1618625064e04a412582050e0e0a2c14f9032a26316dc60451278faa28b405f865722613fd605f865726052db65a98307162924d65998307170113f649a80bf0b6e13f249ac6f30fa91a961c1912489fb197449a84fd172a2f9c7fa931089fb02fc32e863f0b62437c88d8c1521ca200c3fe8f6d0d4a184c31184fd178e44f45fe49358cba02fc32b86430c7e30645fb8baf0fb62db45c6851d1812187431191270a2120b69018b968fab1f5405f85b70cae28223ead30d105a197405f864321be1f5498e854f0b6e0dd44d392170a3e4cc499e8fa712694cf63518645128e1b7c5255331a6622dba98ec0bf0cba4c724ccd33902f606344d647d5870a1f54416865d21be02fc98685b716de02fc32e882d0bf644942db87d5223602fc32e882d06ea16dc3ea90df126b24d449c899914dd1f563218fa70d460e7405f85fb261a20b432e85b7070a3b6c89288110a9e1f54998cb4326722d927d3c18d1f4e172a993c5b1017d4c3605f865706d24eaa3eac51f09861f52945c433251520b698683691362195c4f3865d017e20b498ed0e50ffa3db4988c6250d49481e12987d1007e246c4cc482d905a20bc87b89df0a9a26fc4cc861986ea25ca2e9d0170e5510c60b784310ba5140630c8500a2bb092c04e44ef898a0f342a484eea1e7190c31f851aa19f03e40a3915ca0471574811506b840a46c2833c3690e5534b632190dc9847190c0c94b078cce2c1a5c5c6170d552cae12289a585324bea497c0131fb924b6262854b240d244669690ac8fc3286421bc0f5097d0ffe2628436818318ac10a84a1093603041ff46f38c8641ba25dcf6d20390d3e1b48b58817f19641a787e116b202fc5f8880913c102fe1c2834f0cb2189432e86f317c61f845ac84bb122a244405f8ff1101e1b3434b854d172226641ba8a5c8de70d3c32c87e116b20d3c32c80bf0c8a0dd48338a5c897719641a780bf0bea2fb21a7c34f0ffa3db47d086f2869f02fc169834f0cb2190c31f892f20de12ec321892f125a02fc32c90dd05a62cfc1b78a4c8977271487a935709763e5c1f08023070e169a497c92d017e19644978c2316d60dbc535492f925a02fc37982d30cba0d3c32c864304b624bc2a590df21a6156c83586970bea26949938b8b173204e41c449a58cb246345e6492f817e19641b48b6a925b02fc37982d30cba196432289a504b63e4c833818120d624b44978ba1133318444cc49a58cb202fc1698c2306ea269453546f3869e1bcc501c01321b11bce32c8a030de602fc9a2837514f5280e37980bf0cb2280c1c78b2a9fa34e147c7cfd105a51bce32c86f314052cae1b48b7a8de71bcc32c8b7b0fc30da405f434f817e2cac32e8edb101e1b3416983750cb2190c3f08f8f20de0d3c1b48b6b167e434c8c68b4c869f28ec535834f14e93e3e3f08659017e0da44d947e1817e2cac32e8edb101e1b3416983750fc219644d28f8f20d6303c2d98c10a0d7434c4ea89c5231a25e27e7c54b219d3e3e32c80bf05a626943228a2d0dbe29ac611c54b20d52cae3f08659184616cc6134999870e26624d2c6450c86419c8798a4c869f0e2c32f85c9202e0d3c407494b8bca1af23f0c6a300261f824a3c6450c8606347d383608fc318fc32c894b134a251c31f86591296269412085b30fc1269659489fd0b9e0904395494b929630344fe494b981a251e2d989fe9263190c31f90f90d690d3e2a5834e8fc32ddc2e78b2a8fab18fc3cb87b909fe24c4341448b8c46157435242598ab64cc43ea424187261ae205fc6590cae2fbc05f8c29002628044048b79181a4cf205fc6590cae25344a48bef0c8a18fc32e89a5263a122c76d8bcf10221ee405f838f03020d848ed8b2d04b20ccc3fb93730a3a3e3c60240bf8cae19645f786a3134a4c7432e8edb101e404c40887b910261f1c7e6848b179e18940e78fcf18260de44a689490c8618fc5bc83990496251c5d58549086a4e14862816f180a04e43f0913d0a52149c28d81c10a3a30841f380b9017e1a0c2d0916f208602041958205052a29e40fb8240928f12d436085768917195c32c931d1f9e304c5f7855d0cba26941bc862321662eac262843923f2203c809853d02de4d6453c88170eba20443dc88130f023f344a3894b0c8a122c05d9311052e1b3c1c78b2d06661fdc1038521076d4c4632b865917de269498e83790c463f3c609855d0872131432e90b3175647e440790130a7a05bc9ac8a7906ce2de2245c48b094e4c4299ec5cf16594c4699e931116f14cf6125916f20860a5439e8a78a63b196432b8a00a62342ec1b08a790486410a4d2c6a3263a269432c865726222cb499e8b7906fe3cca99eca2d14014c461c18f32934b196432b8bef1f9e304c2a48bab098a269432e9311179e188c2ae84390d4a203c809853d02de44445bc837f1e694c4625a8577039e) (ReplayFast.packedGroup 6 0x37dc2408f509f670fc47a94f75896a12725bec8dd00a6013445f8f8d11be3dd4461849d0ad22df47b1854f118d2df60268053118612742b58569009e2df4467854d0ab637e47328ea723263f444634b7d80a6013c7c188c71196153c5be8e649eeb236445f806500d611ec25484bf1eea3ecc7ae4f759f0e233c026804f0ada3dd27d9c053009a3e9e6f884851e953e369a78f7f8e5616cc46c4f7d9eba3d542408dfa9eeb21744124f578cba197c46f934f0e55389631190009b13019c035852a889b10a4217849a8323112c0c8844c9b0b10a408d8509005a10126bccd791b1236141888239042d2a9e12290428feb19a41c1908286130764184474b809e014c28d44e9920a240c01844638c963eca184c3091706118c5a8855f136e41845b2446388c63a92184c4e91eae0e4c3518e2509d23d5c1c98f7d06122d948188f74861313a47ab839321b21cac1bc839516022a9c5a8820b0cda187c3e487c70e961fd41844f7d83063d5a184c3330fee13dc1844aa789d23d5c1c98b5b2336060c5534f57936e20fc41d90f69e0f063475244e98ffe13a2733c01313c938960098b5a9c2b13d427c8e669abb116c388c4830e2134b60a68704891f109c24984bf091e17ba616c1012231308e02992e0981706ec9474bd7a0ee187a5dbc67905dd2e1e14b8edc9697109c25f4b1186823c12541c181144b183c12991630d4126f62a690ac9333109c204461f8cd6187a33fc6910cfe15124aac6490d69251e26287e48be715f42f9489d815e11da25dc4bb0ff91efe16987bf22651f5611c917e8f8301e417c82f5047a440230fc61f1fc91cde2658f7c8caf024401845638d223c1a291c1810b950bbe7d685a8851719c431493331aba16a205fc5cf135101e605f828b00f21cdc14585630a4602fc32b85b70cb101e603c82ef0a450a2e05f80790a460a2c31f80130b6e436412087958b62281232ccb330b9e2e022b1c6590a460a2c00980bf00f2158c1c890d90e6f0da42d8872a8cc3012444e4659a64e01e42b183950a460a2c32b801321b2281a2b1c5230516004c31f86b900f1148e29180bf0ac618ae2db8b5a8ac70da47fa45238a4616dc05f452380f220244f244318d164432161c5b30e5507562fd892c80f302fc2db828b0ac607545d885b1185a2fe41618c0b227a01e45eb41d58cc234b405f85630bf61a142db828b0afa196431f8bf91836004c2a58523100a1ff43d181d523da16a42188f971f5a0aac39b41d58c562f5c21c81d522ba3e340b78b831f262a0a39bd3651dce163c75a4431817e158c2db828b17f234b460d85230ffa1e8c320843106d22e0a218cf9308623fe2379c237056104ce321863f0a5204cc28a4661817e16c414585b7185916ee33090c08b732e142e78b348ac7195c05f828b0b6e30ba26dc0e7144911060d78f5680f3190c32c80bf0bf6153c87288050ef2158c2538451079a0a2c009847b1e823e5c7eb83e307ca3d4c0148079212212042bd8df9039e0312177c629051618fc15ec0130d690a2e15e865709b60a2c177894713710bbe14584db057a197405f86570c860dfc17789d90c463fc486e88132516272a177c64303260af2145c3690cba02fc32182ef057a136c14585b90a9e14fc220844713790a2e26d82bd05de0a2c321855f21ba16ec2a78999138116ee32e80bf0b731f5487244db8de60af605f82ef057a136c5db42bd857a02fc2db89f68b232c441838b4a8587147c16145238a96439226dc54b15264392161c3cd05a61e5487742bd85860da415e43898c4a1cda161c28b017e195c5c3855b22622e1c161828b0aba195c05f85b717a90b0e16181390c8602fc32b83890b6216dc61542c3857a0c1c05f865705850af6177865d0d461a1c05f857d0cae0b6c322862512aa2edc2fd85b71db60e141ba88131022203c40b87370f821d1c3dc86cd0eba43949bb838f0b7216ec59283330fee4dcc28e852309b613843f28591057e0af401b81eb0e3e1c0409583090092227414f83b703921b042ba4bb7970e0a2c2ad855d017e16dc32c865717aa302489e9390970f02fc32b8e14952719743ea49558516195c5498b710aba156c5a9895516cd2a4e17780bf070a189439b85b716dd255605f85b1114744f439547378cba152c39b8ff089fb0e3488742ef8cba02fc32282ef1fea13f41b483750b6e3b6c40786cd21ca2f9c351854d137e2ce45238a2d0dbd1f5645187fc89fb308c27e8ff50c860da47d3906f136113f605f8ff505de0a2c32e84fd170e2edc76d854d0e6d0bbe05f865705de4c0a27ec55d0b6e2f9a177c3690faa02fa145c4fd05de02fc14583690fab0dd42db8b5b240e297a352c36916950bbe32187d509fa02fc14590dd0b6e0bbc32e90df164a28b41b48b6e85df02fc2db864309fa4374177828b0cba437c90b851f17f90bbe145865d017e17ec352895505de485c32c86430c7e147427084e30a223e5c712495992b215a42b58ea892b33d742b68ea292ab0a2c05f85fb0cba1964321863f07060ccc90b91250a3a1384549851085170a2c7fa92170a3a1a8c32c86570c8618fc4aa85111f2e1b047bf82ef218d255605f828b1fea485c28f85b70cae3022145c657051602fc161c5b716650a2e7fa80bf0cae0a2c4aa85b70586147c60442c38c7e195c893837f2272204432e87b90c4a))) (q (q (ReplayFast.packedGroup 6 0x73c2a28477196640c41b0920721ca272c69f853106d22cf2675c4f109f2213a66cc0ff0255286e026911c942704048014999809a4572427cd370daf161c2c489988caf096c131826119b23fd468143fb8b16162401d86568147028c68e884f198a47b41fd8cb301f6028c68e81510dae045c37e8725022a48fc66c85870b1648bc1558ceb04b645a2427c0a324663472390c08701b2029236bc0a305be34721fdc0a31a3a0b7c05181150bce193c2ec858b0b1219041fd8c430dae336417b927f04c6213c4268fc51a7a11dc50d8a170a92284a36bc3fb014604542f485850bb2162c91f86d704ea080a36bc0a30c9e045432082f487f70fec0cd8cc487f7028c1d88d1c819711ec1f940a39a82032c68186d7198a03740a78721014600d42b48d3b1a7a08c488c84e323fe0fec36e8c9b09e20eb407b815f027e0c4c69747ab810a029236bd2070145032e06586d70df216142c587ab188600ec048916719b20b8c0cd8cc5029e045c07b80f92006013c64d47ab81461b5c8328fbf0f56318c0428f5701491eae7df87ab01961b5c37c804d24e6025c8868cc5029e46cc08b825b01ee41fc801510d8c9e19040b48f9b20713efe3d580a301ea032c36b86f90c8e193402d80d7019e045c6628c6301ee03e40b481af012e326c062813d0ad612542884f5784b63d5a065d10d1f7e331436b90651966032c62191331a0603ec37c9195022d443636b90651966032c6219133221a340a8cac05b24c6096c5be513381b24654931510d9f7e331416d90a982d240e27dfccb30196310c05186d720ca499412d91951a063d5e11f930a819732cc0658fbe8e43012493c910d19d5032e0658d030e4203ec36b86f91ead1c860b480a301de00ec36b872102a6051c69d8c9b085e3e7c82d8ceb047a336412e926c8197028c01d80fb0dae1be411f80cb022e054c0a38d3b193610bc82d40cb8b1616148b380ca9f7f32cc07d86d70df233140a78f57822e1eae16d923101970b8c66c40a3822a1934327858b0b121eac6758fbf1a06028c66283ad1a5e0a04631804d01963d5c01d80e3011e00c489980c29eaf032c05187ab19d63efc68182250092496c01a8c43232a3d5a065cfbf1a061eac675803500921b5c3909261044a028c662814f1a72496c1d68d2f0502318c31786db0f0e06f485480ca81473efc68186d70e421eac67592610df241940518c43033632cc69e83cf2459028e051919524fa02aa8cac5850b16096c12f919519b13efe36b87210f5633ac93090651f7e318c9868c43010a029412d8ff524063362986c58b0b0a459c66c87ab19d61b5c39086f905c649b412d930d012232cc07d8117029e2df4662530d8bce17642378d0aa60700ec047900301ee4b8617181169f7f1eac67586d70e4249849398fbea4fb439469e5273809a08fc36b90650b0a162c01f923103fe459c16d825b188646cc931814719663d4464d4fbf8dae1c843d58ceb19b23efc621920384c649b27dfcfbf2405498669c85850b16038406a80db1a06318c6219167240633647dfc25b24d91eae11c87aa8daf1c0c36b927d22191b5e36b8c9b0e061f7c9438d3e8daf1b5c9708d028daf3efc69786d7019a036406e80d318863314631808f036a030a36bcceb044a3efc697927319d6012401a930324c21b5a981c5e9029e054c6628d3b036a4a3c1cb85cb06813efe0af927319d609fc7df8d02a5c308fc9398ceb009200d493092c7045234ec0a986d7019a0ac2939d273062634bc32385e10d7a0e1476852c981be072a939c2fd0e0649ca943c4f10b0e162427b84fb1a76415c69b527d862e0bf4939d273193549e6024804719d60c5c64d5261881e446420b90771a6d48fe327864105ea4982919c681245b34ec2b68d40a40f15bc6a052038bce1764237918ea3db0ed4681519d810a161c2c492ab259234e423d848525fe34da8c9c26322d145fe0bf9002a2c7034406e8c5e998732640808c7e8437161c2c58237043532fe65f8cc2a2bb00f42c58589012e040c0185133837e044a64bcc970b3e327265fd233197d16e62dc8bfaa26344c46a15127a24e331a898c59f19e1449e2cf8cbea24b11441f15119883a108c69d510d8b0e162c91650f79a6e163c66d50ef988631242728c32963f2d7c8f78b1ea07740ec6844ff58b0a162c7fa50e59886116c69c50dd84ba3302556c37306d22ab2863cfd72469430600989e894c7004c53150778b0e16242848408a0eb334c2c78ceaa0a3161c2c5922ea08710ac91a503f8b0e162c917919c9ff348fc65e489d8bce176444e4ee58b1616247fc4ed19da23b9281dcc7f09ca340a818c5d924f140160098bfaa003004c5f84ff99f8a40ea768c5b70b0a161c7684d138c5e344a67dccfb19860ebc6604ff5847607fa7f4d27d19813b962c28c270b0e3b927f2c01317f13f5e2f385850bb216242158f8d88ea0f8a7abccc5188632cc06b814f20e93d46084928696fb03c482948df885e41422d0d03f200a168243cc38505423b723a5c63f0c861d2a245c06700d614ac5be8053009e147446388791186122c46784cf0a3619dc7bf487996fa014c026849d0ad2236434d85b711a5122e7ab8f8d11be188c245855d10222e343dc88bf0d062a5c19a887896fb014c02688dd16fa3dd44618d892672231c4678f5721a63e3446f4df79eb2) (ReplayFast.packedGroup 6 0x1b9437b876d07e613d42b48cf28dcb41442c5858522ce334c02693028963028c1dd85870b3e4a9c395876f09620e2c66b44b1814600e42c2858703ae163c3638173181d07ae32786410c8e193433f809520a2015405180390bd216142c38cf519ce32ec6528d4903ae0eec2c7859f254e27f4607876f037e1b1c1b1817316e9006604a808f009a00ec801858b0b0a459c07b84b120a2016c02f80cd0146031c23d8495003233d467683bb09f604d609a812a803319343278127022603dc04a805b019a07ac91e812908b20bfc00c823f1a5213ec68f41eb80be017438487030e0e1c9c38787710dca26fc6a48cdb0a62075c0bc836706ca07aa4dfd2a701451b960518cbb258232d2258c0cd018e0dee093805b00be028c23d84950dca351c09583bb026b1c1c3b883f2812b037468680dd22c612c406f8d07012a013401d808f200603dc02d80a3026a139c63f91e5195e0dec23d84951a1e341429884fb205604aa1bdc4b122c60334928413581ba458c25880df1a0e025409380a30796191c32685d9026a467c0c99037092a277c8c789bf1a1e341428d854d24f613ec5ef4135824e013401d808f2006179c326864f0bb219041d38d01037a32bc08985451a1e14c409086a115960dcc5f44095809a00ec04790030c8e19343278641198632642298caf0cfe343c52c80950dee1c34686853113be05e409a81bf162e0dec6804a59809a00ec04790031986028c2738d0c9427104c819484f882e40ca07ec3b11a45028e051933501f91bc68d992d88ddb03ec36e46a58b0a161c2db85b3128114ee0278a1281fb028c82180fc8963037406b8c3e81fb4d1c07e449fa3361b0217bc0df2505047e2f085e709364cda07ec0a3096203f491a811f033e3f5a08fc0410bc2179c2c292351f2e10ac7eb849f0936467a07ec4b1023e03f40518c6d05ee213c62986470c9a15bc2b68c690de231ac7ba8c6f0a221bb463242f7a0860bda258c0a320864cd42b9411f81fa047c668449f8b161624026808f0062193432781b3035e044a08fc0a3093e17842f385852296047a24fd043014506d60e789ea823f31c40e7919f218d03f6051858701fa11ec7e192350856047a07ec0a30b0a03f40da8f97198d06d605190430369080e0be917e836b028c0da80b90bc2179c2f4864f0b0a161c378849f0d4a213c228819b016a40c465a83610962080c5e9872b06de2962258cbcf14ae0dbc5a64203884203542d7853b096106d62c28f971a8503f605180fd0406410c0da82f7833e1a920dad043082e0f9c64381b51a660bdc0b48b8901e22ed41448cf0976b01047cf821b085a0bf418b8d4b193e2ed49384b899a660a1468342f79a66179c1f385e10172127c69182f70752341a17bcd23190e193c2c285870c8248fc66f82f705c22b142d88ac2836b321c2f385e10172127c32785870b1619040da922f22622e24691923f19be0bdc1708ac49713161c4808c8700821f742168d4b176a2eea0dac0450172341c92f823117124cd46a58153176a285436e8c9f01ee06d49784bb589c635325c4d3351a461a046a54a15828e47fa3c1c53109f61c12101d043199103f607e8ccd01fa028c2f383e70bc202e4253849f0d4a179c2f4864f0b0a162c320819b2062067c1b08c8b109e435c8cb85850b16080c50a8ce481fb179c1f384a70826035402280a30bb21e0c07e86a50336067c63b884f201a435c5c49234942b0b8c54e8ac906de28525c4c0410b0a162c2c4806b00fe10b401881ff197203dc655815309c608b436e46a58bce16142ec85891f1903f665486a501aa30e4042845b01f91a962f385e10172129c24f80410bb2190435086a5120e0fec0be89d88d4b114c649819d18f2179c2f080b9094e127c06a858b0b122e247e286a50a9615348db86fb095d2e262f385e10172127c2c38051224e2402352c8ff260a1a92427c5850b120f8a3c1c5850b12449420980d5095e1e0c37792a88f9b344c6a846f18b0a3e5a376c4e317691b966ac8d4709f6328a32bc38b1da1047e08f8d4f0902352222ccd5508b213d427b8c9c88b3351427d8ca082bb05749664453809e04241fd411f890612146a140a38146320408f8cb308a6066466244539a7e047c65986ed18c6028c64080d1033a310c32b8085233a0d468d380a4823f047c3728d3d1a5e1bb46318d3f0a6219342f3816f0a8a02242f085d90b0e34e423784a12556120c8d786f113a62e245e2861d0e1e071422c845302f20de41a887cc8f1748440bb46ed9a7e213c69c86ed01be1e2a376c6ed19364a1c02680a319024574659904d0f1734bc66246ed909e34e402680a31902047c69e803d0202400c69f8083011e310c87280db014e1bb43c592b31a6e33ae2149076909f047c372c5691a81047e0518c81007a162c2c48d2f198a44343728c9b19d603740688d0318c6013404780310762047c09090391a391b960518c81221a00f402781012006023c6318d2f198a03443728cb31a76055c0e587150dde460c23d8ff51a7e4c04242884ea21b34bc37281a699d71b946598ff51a5e331469d8ceb20991b9669d8d2f198a055c0518c81133206746318c4301a2195c04286e49feb34bc2b94f579eae3efc4f3854d13bd3efe2a4854f13f13d5e4e589c30a9626fa697cd3d014632042f3864d0bd2193c2ec819f0332)) (q (ReplayFast.packedGroup 6 0xd8404a8c6b18a631b462d84e5065f0b8c4408a9f15962b44018836f0a9a02b40578a46812b193c02a805d023e075c0f686410b1616148b38f992062028c06a82f7012a32246718d530b1e0b8c91c42f78c9a179c2a280a3079617642378d4d03df073c7ab40958b1601542c29167014648ec36b8095191631ec92584e125dd025605183cb0b0a139404a8cdb21ee497204ac0f9012907b600c805b0146332c63c8c5909ca03e406a811919921bdc91d86d70e024a5466341d78b1616148b380a30796190400c864f0336332c63c8cbd05f213940d0c2e31ff22b3208fc05500760334326864f009a04ac0898203217d017600c805d1982332c63c80d301c203e462c8cc903d6331c04ac4f9023d017602a864d0c9e066c089812b012a068463584f900b9068627880d501a6341c68486d709f2341202ecc5f18ca017492f409580be02540698c5301f2047c635412b8076162c2c48a1a823f017c05184e50f41025605183cb1a1231fc81d808f81f21e8202ac05501b2033c06d801901460f2c2f385d90b0e023c08f80950ad61b5c6498cc1198e3334667905109f6117489384771735025606d80190129047e04a86470c9a15ac62c81eb0a350256664856d1aa1023e323864d0a2a015406c80a3012a023c09581a1023e116407e8ca28343028c2c38d0920a211646a9917d08ba2e6a095c0a30796179c2ec8476823f036400c805b00be028c2c28587023e33046639051077613e489383f7173630043b683cd0f32149208fc0a30ade116407e8d5e811f025402a80cf01b6006405183cb0bc2179c2ec84731992327c6348d4b039e353c24d808e81fb11742708b8e811f017c066808f216232da04ac055019e036c00c805f01460f2c2f385d90dae11cc6648c9f18d2352c6a784f7039e023c65b8999190e13945ee4055803230e402a8c4501fa311c06a8c31039e025207ec56b00b9025602a8c45003230e402f80950ada314204ac0a30796179c2ec81eb08e6313461a86470c9a312428a84f7011e30dc4cc90ef17b9023e27b80a30b0a03fc83c89ed079a270202ed23b0dad015661a8055189a13ec61980f901460eec00c8c39079604d423f8c470ad643bc8d44055986a023c05183bb186a015462380d51862266461b80ff189a11fc09a405580aa313461883e70c8e17842f3864d0b0a161c242851b094a2efc2d88bc080ab006461c83e70c8e19343278641133230dc626851b0cfe028c625856b0a6231242708bd88033017c05180d701a2025400c92591862414461e81eb188a0eec2cf8055186a017461b80ff01fa0fdc251923c81fb07ac622808f89f6313202ec0a303d631141dd89991866313427d92d70fbd015606b8019012a49640688c3120a230f40f58c450b3e01740268f5100a9017605185850b0e00fc02e893e80ab006406b809501a230c48288c3d24b207ac622859f009a028c323864d0bd2193c2c28587186e015401e815b06c21cac1a68c41037e4afc28888df047627f402ec58f187501560d0801981be0064051858b012a16148b38cdf0b1e037c2c580950b0a459c00c8cdf05ee4144678804d0076023c80180f700b617a432780551a660d6c02e871f0e4a1bf407e8c9f0a764b8464340fd80b60c0c8ea405d83ae017406685850c8207bc0f6825b06ee0dac05b932316f1015604a8055047e037c2c5858522ce006466f82f720a233c40eb804d0076023c80180f700b60174066864d0c9e1b948b292a5023e327c089825b1f5e07b46a784290e3e352c38084f70255015600c80df01f90066068801900aa025406691c918d61a04630405581a2006402a8c65014602542c5858522ce316c2c7803b019a161c217832f18aa086c62e859f1282413c81f8c6105fe2ca2197c42f06f6028c068801900aa31941dd80950b1616148b38c5b0b1e00ec066804f02c2413c0408c61046e31742cf832f0ed2185422884be865f075c02e872d0e4e083419781ee86f7006402a85e10bce129210dc0510436413c81f413580b6017c09a40558146025406880190b1616148b38c5b0b1e033436b842700aa31bc02980a30b0a31b47c1837b08a641dc62b8c6b0a6213845f1437b80760724323864d0b0a315428a904f207e318410d8c5d05fe268c0e0817d07f5006600c81eb892a015200cc5d9012a006432086a1014601348f2864d0bce14fc229803b011e400c07b90510b1616148b386470b0e146c0f5847b06f60f5463a8c8d18f631f4641858f0b3e13ec600437b86f6328a1eac05b00be028c2c284e702321bdc37e876d0ece12c45f18bef0a9a0f52258c0a3079643dc953907483d70254026803b011e400c0be903c8033023c0668019018d01562c3858925fd006604a808f00321254066805520a2191c2f085e90c9e161c6568c91196a1b942cf86bd06c632c432b872a80ab162c04a858522ce023c026803b200603dc00c847b092a07ac32786410c8e193433f9051019a12c4372805501851b960df80c28963028c2c28587192a325c2c79245181d01562c580950b0a459c047804d0076400c07b801908f612540f5864f0c82191c326867f20a2072402d85e10bd21af40e183631da214ec02a8c8319da336c25887250dfa4b82258c0a323964c6a02ac04d0076023c80180f7012a41442c5858522ce015402d805f01460eec2588c7d19ee) (ReplayFast.packedGroup 6 0xdc40f68888819716dc201811304360c1c1b2812b01962222229c65d007a00ec46a889107160ae4579880f0e9a3f7c0b781a88807086c22993a110e2086c4af85b706e2252444c80790805114e03680710561100e01f80410b310fee22d8ede86d7139c759421b86d6032c1ba821a86df00fc0208a4e8437086c1b783fb06e621321b7c36b06de032c201905f10a9100e10d8611007600fc02093a908ed0dbe1b5836f01960ddc43b436b88a60dac1b488a086d7100c1b5445384360dac1fd837510a2100e150821b06d617d430b803b0082407440987bb269218c21fdc06d007600fc038861104a60ac4139421b870a0dac10d840308a6244c40786cd019626f41fd890c88a7114c201c21b06e6100a229c45906d5086e1b5821b08a6229422ccaaf05a5114e229836b0c2e00f401d90e70a9e152c23988e48437114c01e803b11c2086c22c8473831a06a210dc36b0bea185c2a68f870436406488788a9115644f4459445986d6185c456890d0a9e439a229c36b08a60da484684fd1141114e1b48453211a0e141b588c505a61ff47b688050f7617d480c8ff30e56199c46482a10a5e44f44604453917a0db4201c0cb10f50fee036803d007601c40d482b1031a4e8450843f984a64d821b5c36b12310f563fe8f6d06f71974579436b952601b403882d311da0ac41ba8869204e0da446a435f8a3a1d62101c2b704050d367c7878e865f3b9c22b8d828617011c50a42f79dc23b9a12ec8890b6e224210dc4350a9a4312109c0470d91080e2be87e483db032c9aa41eb9d361d5c70341e1866a1d620ebc673231506861f88fd8831f234408988da825722c408988b8823f19ec03c82c70ac5044e32a859a819701e41638f6a818320c42af882a80b320ac2ae883680af01240228e3f1b52030402b8d6d00b2032c3048fad1c76136c722825f10d6219408f858f1cbe11a472c40cb808a36a48e780cb1cbe038e07481128197015c6b691cf023e23bc0d080571ada473c47784572346396202cc0571ada03048e7861100b2109c0d08e5f023e23ba02cc0c10c1618440228da9239e0c2c72c80591cbe03a406540598182184402b8d6d023e115c4774057818201146d491cf266e125472f80570c2209b43058e3b023e04ac4a14057a39e01146d49337092a397c071926908f603042ef80491c7e463c22880571c7206dc0d78e551c620d7c26d834d1c8a063c42b405780ae016438e41a1884e109472f84571cb1063e06080451b52012471f825b04ba098471d8d6d1f5a18248c7412b8b1e3964073c425061503060228da9018203a472f80e31ada039c7228077009238fc0958217046a078471d827304be047c435412b808a36a406080e51c72039c72280491c7e04ac18883b51c9d04ae0228da90182039471c80e71c8a0eb472a40c1808a36a40248e3f239e010c6538ca50256125424c84972532397c40081e10342075c20181eb042e047c0f6881d124e030404086670fd6235c1c79229031e05a40e141eda39e01146d48ca7009238fc09584951cbe047c652849910024a640f081eb042e31cc4b2411f823e18bc72241eba39e012471f81d7194e01146d4812b0806169465292990486126440084951cbe08dc10982391c8a393c3178927116e19bc0f58965253e06dc1d88e3883d70114024838d0c4a0a4c7e486ac83af473c0248e3f194e01146d4812b194a4a640f084991002125472f804b0432087c11b8c731c8a18bc4a885a112c9068603f83f9043104ae0638029004e026404d85a309ae101a08fc0491c7e01146d4823724a9044e21380cb892a12fa02fc0e9084e1254946840680bb19d47ee405b80b63cec2408f3880b712142418f3680ab0064051864d0c9e16142c5864100aa016c649819f0336328c63a811309ce04ac62a80d31932459c64a8f990b1e497202dc0550032028c1e585e70c9a16142ec858b0c8201740cf819d199a1a842a2805f22ce016c664846f01aa115462c812b0242032c7fc8baa81970dcc04acab50a962ac202dc01900aa01740cf805f033a32a4666809518b20224065801900b61b5c27891ab199d032e02a805d033e0064666819d1952017c04a8c590112016c6638783199d02562c5858522ce028c1e5819f1ff2193c0ce85e906c2176432086a10b0e414409581eb224e04843958ae506da308202fc05500ba067400c819f0c9e17a41b085d90c821a8466680a31982034c0708c59199204ac0f5812100be1384665856919a1017e2f485d900be09c465e90dd142e29841b68a3480bf191c32785850b0e494c17d8327197e449c58c405d80aa00ec00c805b00be028c02e819b18f2333407c84e702321bdc3b680951982034c0708c59199201340f58203198e333c8cf83bb09f6032a04ac01918f2015405183cb0c9e16142c5864122ce32f417c81a080bb017402a801901460f2c326864f0b0a162c089812b012a316406a80d31992330421791671ff2033402a803b0436006463c80a30b0a3334273891524e2413c65f40958c9a193c089805d00aa40c404a80d50ad60bda04ac64f0bd20d8432685e70a8a04ac2c2858b18a602548b38c5f0ad6497a04ac0a3025631b427390310076193c2c585890c823e641978c5a80bb015401d80a30bce19342f4864f0b0a162c2c4864100ba459c08f81d7022607b48188f990a8a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ec818889914f629dc1b28913143a2044163846d023e1ee42eb8a6526e60cac2d9811b176e29d2393c8670e5a0df451d44dd94ee1374515889914f60ccc1c186c11e0a1f6443c44dd913229ec515866907063fcc40887b9060e28ec3fb83330b6629d43a3880f0d0e219c52e937314ca19dc3938a1d06821fd415b8d19040a1f8c98f84dd1f2e3bf244cc8a10d462262450d0d914ea16cc53b489980262972448c4350a7922263978a3a90f70da453c8365143a2a5c526837f08da29dc2eb85dd0be2244c30b88131f9a1eec43bc2a1104e45bc29784a70172128452b47378e6e299439789788f5347dc3d448718c422d3a435c69d0d3e19148ab4869847e08f4137486580660364819486381fe05da42dc2c70235215e1cc81c290ab08ec08d40e781ce0f04429851090a3175c35a484d8d46210e00989b0907710d44de854d2411207635186bf0ff3004c4f347f186e626123f5c11506560bd2364c4d10d910d46965808506a11f7604980b68c0b3e4c12982c91f0a182c0fd86048faf1a2485047a1816a4ea486b43d988d602bc1ec479981de12fa3bfc8e90ae51dc611e833e85cb00dc01a832d056e0b923b7c10727151c961b98369153514ee93682e30e4a1bf408b4017802e14ea3b4c01711bd1d5e00b8ee48e7f005c6114191802e0642396c017136916b600b85ac87b3005c1ec42d1802e0b42393c0171e151c8600b93888e3b005c9cb44bd802e12f226ac01709a91c2600b905a8deb005c9844255802e0952372c01724451b5e00b904e8dab005c7e246c9802e47a2362c01722b119fe00b91228cc3005c8b8465b802e427a32bc0172139185600b90628c0f005c3ee45e9802e3da22e8c017203516be00b87f08b4b005c7cf4031802e00c2040c01701010fee2d283fb1dda115c77143fb88ba0fea2d2cd811afe11546be45a18afa28f22cdc6290431166600b842f208904a60a581288b1f180448843f380960fca2c5c689128d158e06b85d088c719442314545806e198215ec6a30579096633382588a2f178c2d444db8d46280a26bc0791f35045e0a3811689770b2408d403f885200fa1fec4d107f912c603c885a894701e487f449980f243aa244c07923d511de03c91f485f301e417c42f580f20bd2239c0790cb5015e023805688b306bc90e409d8d120272229d26f0145110e03c920088630ef48dd411781f2045a201c31721790fce06f8a1287a7051c07c84fb04ba493a1d4cfc106d20dd44b74377897642b21b7c4e701f2051c8ec432f8c7e190c28b42f38c0e11b2170c15702aa1a0a166ce5d0902397a156c053009a3a8c6da84811d3d0a1e4bd897107e225d213ec4b5215e127493591c684f70984390425f89f6413212ec6f50ee202f400683f284370eec20883d28403059c96941ed8efe121a0eec55f13d505d613186ea823701e4179411382263a5c1d48e9082270ed439f40cb83761fe2039c079059a0be2038c1ad243901be307826f04ea0774100406d802e12f486b4041802e013c83e403f8a12046c0168408807b00a422186c5201900ee2eb85e504ed006e3f786cd1379005e0f68113003601c410d8453002e09744af88f306de25242d7836512ae236c9de821726c6210a00bc03b0806005c065801311f100ee036803b008201c401e803f05620cba01fc403002e0a84481403d8806005c48182a100da01c4158840300da01cc22884bf1de1005e13d821b0226005c254837712bd005e036807100de0ab4039840308a212fc00b80c7043600ec01e829902ea097c13e8d66807b01b4038806f055a01cc2018451097e086c01e803f1c1a0b8c758427b80de044c434827b10e109f601e803b003600fc6b58d751afe0b8414282811af101be037883b0226257c229821b06da201c46a41758226257c30086850c4e01b4039840308a212fc2298017018e00ec01f804119ba3aec6dc8d7508ba20ec85688050ffa05d4218828711aa0e4c75b406f80da01cc2018451097e114c00b80c70226006c01f8071095209ec0378cdd19c236e4421827d1d6e4a6c75582b105023ac213ec5f7050a0a1c29786d50fad01be037806d007a01c415882a11c1901be10d806d00e20b8403782b105423b3a037c06f00e20d2213dc4a90bee01b4039840308a212fc10d803d007e0104342827b0d2e09f422e8ebb05c6388a13ec03d007600fc6b582e31ae909ee25485f70c4e10cc03680730806114425f8453002e031c10d801b00e220143fe87810f7618c413e848918ce0f9c36a933304f608646df427d895217dc01e801b007e01c4142827d05021b546778d31190a337410b831105c23482201c40308a7032c10d811306e625a2201c4530542100a229c403052a00ec01f829704de21a2201c21b022601bc0368071056209742018c73067e22e419683811d9a0e4c1b288da8807044c421825d86e6086e089803f0082226444885b706ea222429b884c831f360c1318eb48257082c30f405b80b637746ef847f1bb5044e06581130d7e004c48f41139ac241fc038806f25020d24089812b1112218c19a82971dad04ae940811304ba358483f807100de4a041a4812b066a21a41508ed6825700fc84440cb819604ac0f684528257032c03680710562100c01f900710d20dc40f68890819701b403882b10806044c10d803f0b6e032c0c7900710c6) (ReplayFast.packedGroup 6 0x9c42c39333258a00a4016802f07860f14327865305b20692138c13f13d9099e4a1813f93d62874347887f1faa099c09f86b104ca4cdc138413f943a4cdc09f42678c164ccc2d192d104ce165a138c927064615b430581a50ad22464351801313d61c4413881bb1f52011621080448647249c50e85850d1e1ac42b4856d12321a8c00989eb1b1207cc4b2821909aa113c2108045054f05848f14045808a222448c918111520a9c96d803511dd04fe4f5887f1faa182c35180130ada15a450e91cd05a2249c2f28fe3064609c48c0859b1112069409f92a311520a9c46883aa8a6f05b44da850f12921272132d32d04ca14dc3ceca030f391c46305853704e24ecc129871085a31a3c35e863f14560c7209fc09113d605f40e38161027e14ac2168fe305a2166c98a4a3d8d1e33ec08792a5094210242ee91c10ba24ef487082fa9477470425042d185a2071a515c85314064692327c2f505e2193c4b24a1d8d4628540b3852b2192286c081812510fe26fa50dc56d034d28562b681aa942735bc1d78d709363004c4f38369136122c602388b0940710b49c149eb80fe27aa4fec6b10c5a29b24f6c6a3137d250e35191cd137d00ce01c8033128527ae03d852a937f004c5f549b582da4e1c96349479432453c295471188961c42202d0c926664ef4202802f042d166e0ed859a923f251c75048ef876623ba48cc91f123126661d98918827f04f4499813e930b1774884497b8bae43a24bcc393038d25c695189330d9523e62db85b3174d168e86485a2915322a447c49278852102a2d1c68f277a4ccc49385a292d32ae42548ac4832f4adc95a819692cb09b4973493f9a6a16dc57249039daa39a46e291af1da50c8e74983b1074e3bfa168d1cd02c2013c36586751ece31cc19182d10bc61944848890283c7078c10f40499d4636cc2428e9c808b012c02480451b79236e46d893e9163012c45848f991f237f40a58e0292af255c0a481550c5e39024a1c9431af9001622e800491b7037446d493f91b6038406c8d728e2300a481643fb87f639fc6b78e850e2236ba204c49d0852102246ac8d5074a0e9c49f48d591aa3a224afc5b70b6627f24abc14902aa392a4a8c395038d252699b8c7324d5251e3178e82927f39ec46aca1126cd155e46a8556923f0ec41d98ece91ab3ec446a891e923339fc1d78e8a881318b4250849d088a1022486c047123123262428f0e8aaf24fc70242a78aae0a9c46445578aae243216cc35709aa0b641ca819692830c341a043ab87560ed41d68e8891a3072c38b86f9236e23bc1da83ad1c2122a60a788d08aaf18bc74e8e3711523812004c6ff0f62155a002c009000a25024a1c62f1b21250601c86db0dce1174958800d218500163738004927f18bc70048d5894e18bc46a49278786101248fce99061638da48cc04b009238f248ac0db019e37c2488c03524ad24367008e7704522352466c0df1199240e20583c891f305440a781471c6923ce1d88d7a8f5736643d58df0814b49dc05280851bc123be1d88e0a91db4ad405b48e99d0e0ec476b48e5909601740db48e18842105c7a548df847608fc17848db91b6035c06f8d7e91b735bc06d8e7e918b23146d780cf1add235e298855091ab39fc719842106150eae72083ab1c8523460aa81491bfd23360688df0919346148c08dc6909f10ac42748c581ae03446b248c183a2074c04048bd9dae3a1c1d58edc91733bac7078e4725723bea427c0ef109d1f763ee81a2916f0ecc1d78e90916703fc92148b1808a3692456c0d301b2358a455c025016d04b607c812c9153105c185484fa56a4bb2387c04b109d1b2e084813e8277122409d41798fbe1c0c365870f06da05e2452c08902ed228674783af1d0922661348d0a911308c411982291d79089676082251dad21ee18991128ed71dac10d473f82c21cfa231c2d708c50f4e24283d2836f06dc8af4879882611fc1e946dd82a21b723b2c4850ec921de43b88791b3a11546ca487988ae116c7a048779e7a366422e8f5a90cf3df4241847f1bd5063e6bb818e8feb132c85c905c8fc71684407479d8b0a182c2f747878bda17948904769809a1da23b2c0cf07a5000622a841901b612bc3c387850eca419400092b08f1b055c3ce473781f248f2393c55b0f1d17a6282832689bb1e349c244b98c2e199c85944b7897212dc04043778bba175c026805309490c16735862f1ce50a0e3348304832b17a451d88cd0bd228ec26e8379113229ec343819514d60ddc53c8727145619a452e84c525e60d0450e8333056e29dc141921314ea20443a387b91c26420c3fb93731a4a081453284e1263e3e5c68d472789ba17a451d838f12f10dde44c8a7b032a29ac2f48a3b09ba0de452e854b0e6e28ac8878a76832b17a451d88670e4e29744bc85e91476137444c8a7b071e06545158a4d0a9e0dda393c72d14f117a626e889914f629dc32e8edb10261eec7e686250fc60d9450e807906f22a5c3508a4d0bae17742f8887689bb1c9c53c88670fea28ec26e82cf0bd229ac52e8737913229ec2a587368bd306342f483628feb1c9c3f1c36914f11c9e3938a4d152e287426e83650fe91c9e26e889914f6297432e872714d61f8c44c8a7b06fe1fd651d902912f11f8e26e889914f63a342ad887b12f22224532472794ba137439388670e5a)) (q (ReplayFast.packedGroup 6 0x3caa22bc38106fa266a224d0db25a2146a21ecdf91ec6120c7ad4113822622f2001c0032479102672e859f1c7d1016044886287a73a9484d854286173d743178efa85ef0bdc7ac8d9b08ae3cfa182cb6b060e2c8217bc2f71b2611546cb42f788b6117479d426781be03446f7421f846a087c165811a812303a485f4033928e00cc0488167238a02440cf82670122059c1854267806602440b391c50122059c01993250332073c10b8267050315042a1864920e5085e34e869f0c7e21420a8c5571e8d034e5a98365159102460488161264a00cc2bb8091009e054401981cf220e3c448a1884b062600b4012813f00ba00cc86c8927233e07d44d78365131102460698033050242dc14080331fba18fc0a8821701da102486c8305012209b444c91d712bd0a060a8821709d60bda10bc0d30066085c85b81510812034c10b80331fba101486c830504da0f4c7b7926b05010f4e31f803321b20c744af42819fba18fc31690d90d1e4c5c140895e860b034c0d242178066054406990d90a3a249c17b8305094e11ac22882a1042e383a182c0330aed0bde019815101a6101417b842f097d0bde01980d30aed085e77c82f71dd60dbc72340d3928e034a0fac8671f4e3df2069c4090066034c86c830481a705ac2b581510812467c01990d9124e085c0fa80d307a6139c295842d0c5e3b9a1e9c21701a618bc45c40d391c237c47a58e611eba3bc406983d2886f03540708dca881300cc0e7894723ce0b62202c0ef0aed0c2e992843c82a306ac0a8816b0ad610f2182c62d0ad6102407280c30052112485542a7885e10da140c79d063908762db819482a305440d54219885e4a2425f4151928e05ac10e92890a5600cc86c856b0d1e1f340a8862d081211342ee880082a300cc2b590d9043a085c0b592890a5610b428789eb054e110406288e5060a009c88392c701f60864486888902a20a043178102854f00cc2b590d9043a05ac295842d0a1e06a4951859710ee219c40f4281854e085c470828101b7036406d8ef085030c2c36e8e50843b00cc94490d9128e073c2bb842f097e068c95d81bd264a30344f5821d08f6051496384050502072c38a86ef21464b2c1508d8284830e4c12086bb0c9645022cbc8e11cc236647158f4b1eba1d946f84405880a23120a8c8771e2e38ac7ad8f4b1e7a054494b4557890a37b229bc42f08f1136637282f888df034406b8d68889f4d3426c42819d0e36dc1408e78887b4b4c23c440f828e0544728440581ba22b21fdc61104e90f1e0a481551ca10d5675f859f1dd509ce1aa823504e50eae9408d6111560492191c14925b50c0e1d88f1e85b322dc47442a79b0618bc6cc4217842e383a133cf5703e9085e3178e2a83eb3d6c3178ef882073be470784e71dcd026e181873a80ab40d40bb404585424bea019c5692512011402a8167006618b4347850f093a126c2ee85e7100101562b4803300aa4a24022809b0ada42fc7148656813715a404d86bf008a1a8c4d8409b80aa4a244f5856d008a00cc04d8e2903e9026e31692150206030c3578029004e026c10b844d0222126a0fac62d0d1e12842ee85e70fb9040e35e86470d1e33fc2ef8800808b15a40fa8167008a040c0928079030600cc31686a304ce06f48e6850f0a56126c21685dd05b107d69448045006618b402a81f5142a06f49cd826c84cf01e4316849d0942102402983c70dea3e720fac04503021afc019856d18e618b402a86bd13d64a244da864b05660bd446a40458ad201540198a1b0c5a01148c7843d093607d415340458ada18f40e040339b1227ac944804502ce02048648271008a15b4019819d266e0704080826680674a24022816713d63624040842d21921a8c50d8103024a01e401991290bb60b62019c04502ce286c2b6928902fe27ac6c48081085a4324207850f00aa0acc2b489fd126626d4063803311b622c410e888906460fec31789988647255c96d4045864601142b692a303490c8e4f58d89251201140b08081085a15a402a8a15054e1b2c4b8826d0bb6404216cc593137d011694482a71482015402282d18d7e1a8c009897306ea279a022c055251227ac159856d0ad21a8c4a889b5080a08744938013008a2462153c56d034909c635180130b66278a136c091016d099e0e082a7038909962ec85e708dd015650e80b500a904fe37282f480ab28743478d890ad215b435f805502ce143c0ce813f0c5a126c2ee85e704ce11cc13286af128e1dbc08390e10ba1099635186bf1ef609944d84267943a01540b3819d0a56432421686bf0d460c7432290bb002616cc395836917e904fe02a81670a5643242168a1d0d4604fc4df4265838a070c4a481f3820244a209fc19d0d7e15b4351887f063a3f1c3229337038242ec4d8409386d22a7a02aca1d0ad2015429b862d0d46004c35f856d1b124a24049847312861abc4a38a3d0349024e31689eb1b124a2434785850c160b441328093123204fc250849d0812460450185af088a1cfc2ab81f3006223bc07b8fbc827f069494492a480ab1a8c00986bf0ada15a44f58d89143a1a3c09f847304ce1ac4357827102da26d47ea9177061a143c29588b5062224cc16d890d05f2103c7f1863904da069426a8ffb00aa33a49268fe9029e2442138c2670d5e1ac435f813f08e615b46c48a1d0d1e) (ReplayFast.packedGroup 6 0x4d0c1ba8a488287050c0858952942b0da459d44d38596134a13fc27f1db9282e4ce8a0a94272aa48f78a949423199c842855b09963f6a4fec679236127ce573836516ed1906320834093db0cd44b849e381aa120412e49db829a03e43ef84e32359273e27c84f71e25236e2ae8f348c07180430188db0c0a2ad24c6c55b131926fe4f789f70ab2275a4cec9ef0ab627da39fc6010bf62ea2051c3f1014507764f9873f13e607742ad89d081270dcc049499b964e173c5b8496580f24d4a4a9cc2d240a0bd24a2c9cf0ab2277248cc37306d22a1a1c6c6690c4a0e32472c3731569236e30085fb174122a67968f2309ca387a301c6030c02292a44ec36916b5134e0f8811a85c30b8496d422b86d208aa198c4d3084e4bfc8108a2885070cc411482828feb198c8a2478f8fea1e3a3f6c9d50fda257a3fac6d1102a2e2a3e2c0790592126433f84c111c90e361c690b285230a84148478d8b66228a2d1c2a10b451dce1998afc8edf2ce428f8b3a8eaf26b42e7899c812f025c98940bf937202fc4f3473f83ba274a36ec0d1082a1e32142c55d13b1005e00b82848d4b005c39f4661802e477a329c01712c9193600b876e861f005c187411f802e047a247c017091d126600b8498821f005c0874647802e4a62176c01705d9190600b92bc8bcf005c956450d802e1432221c017088511de00b8476820f005c08345e1802e194a1fbc3f713b21b442ae88da87ef279c5a089d887770eec1fb45d98c2e187461545d18c5a17422c4c6230d4d161e0098b1e8b0b27c42ad89f88aaf2c341838b428a7f306c592830716dd12ce0098bf689372c6c31e8b5a88cb1a8c7334453866a2462214c55b0db9106631287c484cb15a413244078d7e3f921a8c0cf06a1006630d801887eb197433043cb88ca22a2132c42f0aad028e2ac87f480330df47e940178d4a00643ab80172062114a00cc5d90c82276c350849f1abd005e00b80a3079609942b7856b1289005e2ec86410d4200644a983f501460f2c2f385d90b0e16244df9037133626fc2b4864701460f2c32689db09ce323c0b393250a36227400b43f592a600642b48d5e8033179c326853f0032028c1e5826508a500664a985870b1233346a6801907ea415c2148ceb080e13c4651847b0292072c0a480a30832006438d80030ee616fc25943f59ab2179c2f08d470936353423f80a3079609942c2858707ea23e45f583cd0b662f2a1fac0a3077616141fa85b1179926fe2f3864d0a7e114e2c28587117a276c229854f0a962e824a9c575093e276a4a2c0a31abe26fc4ed46a58d4a16142c389450b62254a4edc5850b0e2fac2c2858717e526fe2708d56936b11545ca911b175d26c62af855b11fd26be0e088308ea328443a8499f845e267a40fc81f14250d661508358845f26bc18389da844b08bc1124981866a0ccc4c143f588260fd486a84b28e231c445d9496d92de2604183896c93373e942034999939a26b4183899c92e7269c5058307136d25c632e916b0d0524be114870e8cc3198c330471996de15745a846db84fe3b7475f82891b95198632f8b308bb7144c02986608a0f0cd449745038bb623ba142c5070a05000e02387150e321c0400186da82a30a140a845db8bb615749c0428588fe120c6f34049850a01224aec6811d01255e98a8a3a92a34cb437981e4928f0e0c334906d0d4d250e0098ad28bdf49ec2f746598cb22fda190c2a1064124be1998a8a8bdf094c307897b130a17ba48cc333151923ce15588f2834319ac0d045018ca213041f8866b0f2e3fac28046dd89961b72488c3c50819228626588a09207240c767432986520c9492385a4921b2fe45d884dd184d1f161c28af31f921f12479c385170d23be19a8333151d23a612287d691cb05bc41d4621870218847f6461f87e2187a470d0e305563b7237ac6670ab61bd246dc8151c49235621c8435166d23467b18e2f09ce3d0a462d06920e122f622f93909173071c36581c4808b092c1be80448c3f187c144912a8a2f082c5eb4215842a145a45bc2b50e651406280861e914310e43d24851865a0adc1c0938c8cdf19bc15d87e488d72144450423188d63b72117c227045e3afa116c231045922c611e81fc8f5b1eb4456c3690fe122ae434826f05d60d22454c42b2705224604380891ad104462d28110911305340a981591bfd219e4ae8ef890c70b1c17a485187660ec476a484b87660e9c76e481f876623ca400c3b31df51016202921123051f7626588908fa70f941f1807f25251f3601581248f3b3d7c73284f91ea51d96265843924191d4e1c58fde8e7f01e48f940ef81de09b239dc5cf165d1c465a28307161d1bd630b8b8c8dbb185c7c8853c8d7b0ec41d38b090d051a26530836716b90e967e38a2687471a241d283a31cf51a2674483af1cf9193e21c87a523f10cde0688337230518f618385cf17f117f67aa859f1d9514de21685368bb70ccc19a8a888ba3174425045af936e0d944ca45ad97460f3460745a3852e294221fc475087e1f4a142c48308fe36c213fd09504fe0a146e1422d845a08cc44482fb1d5902be07f923c807b02bc01e421fa20a087a2cdc6890ea5118e167846289bb152426e45978d4624ba0eec55d03b90af633982bc825b051c09643fd888a0ff21ffc5fd07fd155e84384be89d719dc2d6446b8c5e))) (q (q (ReplayFast.packedGroup 6 0x2c8c1fa8be506021a0c26f9186814f0004723802d1dea00340b091c4811f142496280292371003e23d8ef9005a3bd477d853102de003474380011c8e372c0e280892092121438a8eeb0e1a1ca428489271b0a05dc2ce82fd063e0c4c0078ebf044a0832031c577001b073c0168ef50ad63bc477d80011c8e029c2848eeb08fe104c02585271df2013c00685311cd606640718e0f088200d46e58437011e12bc03187850442419495092eb1b0500360168ef50002391c053850909e200340668e6a81c701c424e40cd8ad63bc477d8eeb08fe104c0008e4702c215843da87b70ebe278c96783b91b963b9c0729321253a4eca006c02d1dea15ac7788efb0002391c05385091dd611fc209852709e2058477c816f02f64b944e987b504fa1d7c967800c814f00b477a8efb0ad63bc40008e4702c23be4027815d1cd614c40538e0f01f6033490581410056135406dc0011c8e043468b80db131e01e4187848881b70dc41b989771ac227e2066c1b31b9610dc04484830f1602f2053c001019a391a016c0011c8e00b47079267014e03360e78f08814f0004723802d1c1e499c28e815b09e20334292841b014d03360008e470332056c77c8e6b1df614c43cd87af0aa2067c6c1845d014f0334773402d8a3a15d406d8ef90a3a00047238efb0ae2108c01684f1252239ac08480cb035a100c76e8ebf051202446e5402d884603cc77c80011c8e057473583cf01f614c494886f709ea1c347758427005a06cc053402d82be482c0a0802d06320442047c45b011d036e3408ed6814f22946e5408384661c3a006c3b90019004606b80d11b06463c6e5400d87ba3b9a000c00d0106383c77c80011cd603fc0088ef11df614c4053819f1b05020e77c80011cd600447788efb01063bac23f84fb25ca45cc3ef40839df20004735808309c63bd477d853102d6045408192d108a2143c27887df0e061ebc0bc855481073be40a380011cd603fc08c86ff0f6200447788efb2352235c27d845108aa020a000c0010332383a000cef900223bc40008dcb026a051c07c80e2800304d40088ef1033611046c1847b0332036c707814701f2000477584131df2116c25786fb023100060cd8441092e00047738425002211c4968413588b206647078efb00223bc46e5843710f23bac0008ee70332383c77c84e31dea10b400883bd026a13c47d592c4826b06647078ef91b96004477887df0e064194975808e8003066470780111de204d40cd8d8300023be209ac47b0882372c2418efa81c7023c02ad15125d500462b58efb1dea3be40a684f700aa3b9c270841b116639ac83c80110f3e1174047c19b1b05015677d856b1dea13dc77c805513b6383a02ac055077a15ac77a8efb011e066496f8e6b02b6108c459408f9df615ac77a84f7029a3be46e581991cd614c443740559df615ac77a8ef91dd6105402a8e0f03323bec2b58ef51df2049c28984f71cd614c41e585430369015627b808e801b3a1c77d85750aee003402a8dcb01d24a94425405582923be406890490e2a1c5c377906500aa360c04292e925964ac4228848501073b9c9688eea80ab052482487150e0203440ce8e0f25861f7c08184fb261e3baa006ce6b01fe3a1c77c8efb0a6200346c18563010e0152006cef91cd63bec2988e87024e020c006921f096a289c4fb803303b900367438e6b1df23bec21785310f3211ec006825f080a3bac24a8dca801b03fc0a480d11b96038c77584fb0f06003409a40839df6052427880af25c61c143858dcb01061d542b0847b2625029e06d808708b64684053415b9df213c477a84e11dce03347238efb0aea15c42898199261e39ac6c18531010e34b2066cfc7250201e40ad8101009e345c2ba8571039e066487e819f08563edc16391fb0d4a19fc1d484690d91023e271808e813705b42178345019a035c0688a590b4a360c6e5823d1d7e06740dc81bd1d6a383c7238edd05c6026a1a2c4311c8e032c0dc8edd1b960d141448ebe886305b40be81250292383c77d92c30396040c38a87010e6e13c427d84311dd5296606f80d11de21da46e549158d4a3f1a3d5c1c90ae9029648a87ab122a0292464c8c91ba23c542408f12919323246e6847f1b9d232624188c8939f273c72642cd859a36a23e8ca57204e1f44779914f02491f460e982530fa244b48134a5785ae061485d47458e8a2a62527c6bf1f0123ce35186c111e529362a7890e94930a9410e47958f2a27fa2f4c6a5058e17a2520cdc305fe36aa4aac62d12aa064a51ed0a7147700cc2ba4a2b809e425a50ec37d1db1285685d8f791ef51fa60f981a28e5b1cb43f492f711e316dc5c847e9943a2704333872d070a3fcc40887b9142a4bdc47882cf0fd246fc2db923726e523c62db8b0a8fd3285497b872d043a23e433c87e900f20dc447847e98d1a1a842eb85df0fd20d840c285a7229a178250ed2f71382199c39683851fe620443dc85b704d62e42478c5b7156d1cb650a83851382199c478872d174a156c35488110f72287455d833526e62e5250ed2f30302272250aca15145628748df836714a128ae50a8a1d237e0bcc514c367043928761b28a1b957616dc97b8ab6942b27043338edb10221ee450a8a9b0ede3dc250ac2f3167e16dc5a149c192a62e7c5ce85b725ee2e624a9c9c1142a254c1b98ab292a7) (ReplayFast.packedGroup 6 0x4c56840638f5a073c0c181a7034a3a941d240618e4a2af201cce950336362a01bcc2d035100d60c0824080230a94007c2ab0001003621a84288017042487e4007801e0da4007800d001636dc003819f1b46066c0288dc3009e36ac1ba853b1b7600440fd8f93016a234c45f87bf118d00460078375001a002c6db80070336019403488590b960aa400082a110d9003e0058db7000e0034940819b00ca01a4007825b002223742e582a9214a0002008c367001f002c6db8007033e368c0278dab001a4a040288dc3004601ac29d88731b7607ec05a894d07be23d46f083cd123900360058db7000e066c0cf8da3001a374c0288dc3009e36ac033802100d2003c29d8dbb03fa389c6b08011006a1fcc46e40359ef642ec18687708023002c6db8007033e37e46d180511b86013c6d5800f0a7636ec034802103fa358405a8373113621f42a78880801f002c6db8007033e368c0068dd300ce0194010806900d6096c45888ed1b763ff417183751135001e0038f191ad2002c6db80071bf2003c6f0845d033236b4448800d1ba601446e182db05d605d46dd400f801636dc00381991b5a22446b4800d1ba601446e1802300d6003c16d82eb1b760f7413184510dd5003e78c80079ad200346e980531bd601446e1804f1b56019c6d180111b76003c0038e270d36167c3b88cd5111a0dcc4ad4007804601ac1f08da3009e36ac16d81170dfa01446e180111b7600346e982e7028e002c6db80531bd601a40038f850452105c4328ef70001003e6b4800b1b6e0194034800f05b600d412d826105660002007c04f1b5601446e180111b76003c713403580a637ac6f08411009e36ac6b481170dee1bf43b686e90ece02942b58df509f213941dd85b104350046131853a801f37840278dab028e03e40298deb0b1a00443b5811880170724005800f1e3206aa007c00b001e36ec034802103fa09a41d98000801f002c0278dab0292014c6f580511b86019c0348037044600d46f080391e32368c29d800f04b61bf442783f31be100e60288dc30016013c6d58d6904c614ec030403580a2370c111804f1b5605240298deb000e104401a8d6908de098c406845d1bf100d601a8da300163c6201ac0511b86013c6d580531bd6019c032806900d614ec12d88ed08a200e2005c0531bd601446e1804f1b56019c032806900d6002c6d1803508de0374466800100e236ec29d825b109e018c476407180a637ac0278dab00ce007403482691132213c031c4511bc200e61b78df8806b0b6c0278dab0016368c08b86fd006a05240298deb00a224bc6e1400b85b6013c6d58149001a374c0298deb00a2370c011806b05d636ec01c800b1ad2098c8c985450e4610443738de104f202aa005c03900a2370c0068dd305d636ec1118037009e36ac0a480531bd6008c00380631be24b74005406388264b6a005c00b1bc100e60068dd305d636ec16d80531bd601446e1804f1b56019c032806900d611bc06e819d000236b401c88ed04b645a438f8701015e13ec6fd403980ca01a48bc400d80a2013c6d58a4100c601c400680391b45003604780891ad2013c6d5814b00a637ac0cc8dad1bf200346fd408f833e02261d88db6810f0ebc000407180e20b7c6d1407185b63c62031c04f1b56014c6f584f91bea13c46c440619e32368a025c2b1000100e6867812c805b089c17f82128023139c6fc400f85c6045a006c0870f05002e025803908224b6a000c0011c8e002c0078ef502a6383c08081591dae055c743800d028a04948e881cf033e4a04174826f25e20d741d4400f801600047238d17001e3a1c0aa814f1dae383c08080110016003c74381551dae0004723814f1c1e040443d884a801f073c77c800d1cd63bec298856b1de2002c03081450002391c00784f102f61424775847f0ac2274c3da827d0ebe4b3c1dc93b31dcd003e0068ef91cd63bec298800b028a0004723813d028204342a080da801b00340078e86801b00340008e470212002c68b8155029e1eac76b8e0f0023142c28285e6801f002c77c80011c8e0664038819b1c1e372c6c181531dea15ac77d8d5d1de100360008e47001605140ae91c4801700047238d17005a3bd40b0800d1d0e003c7358efb0aee00446e580d120921c5438b86ef0df2018c0dd8edd01121b2c005847b090a3bac49392c50cf20f14352809b0225002e96580bd0512360c0058ebf033a0c5c70792751dad02260008e47001e39ac03181bb1dba0034743802d1dea3bec2bb80111b96412438a87b309e241ec7758485070a159a031c0011c8e00b477a800f1cd63bec0068e870aee00446e590490e3603440848161228e47742788eeb090a105c12e401183720242007c00d1d0e003c19b8dcb00223a1c0008e47037e212a008c02d1dea0004723816100c600347438efb001e0cdc6e58769044203a477c853102de345c04783d3096a125441988351dd6105c96d80111ac23d5a007cef9005a3bd40318efb0a6205bc0068e870002391c68b847b001e023c6e580892092121438a8eeb0e1a477407b8176811f0584074919f018a00947888fbb1f6e068c2828914801f11ec77c802d1dea018c77d8531085e05bc00680011c8e058468b8d151a22003c0df80e91dba023c053850b0a0a05ec09b8139143e044c19585a50bce0d5498f8ebf1c1e)) (q (ReplayFast.packedGroup 6 0x6341ce8053009a013c7988e531e4a375427d848510623e0c41540e3818a05bc010800301c620c4515851d0ad2035432e88471d4e170490740e38042096430b883e818b05bc0108053009e4df40c1818106f2031424588cf0a26232c12c861711b103160c1816f26fa0de4062836506ce221443091bf06d224ea062c0c50042013402780071d4e3d8c73280d10aba05240e5871508c24bf206ac06500b21a641bb8264818b00840018053009e15a4289804b00920d941b38883237e217a025c66715fd01261b4892a805b014c027802c80430124010804900961afc9a780131efe0da448e404b809e013402480030ade25e4009882e8093044410b804901c6258c1ba886c8093012c062806500d20ac4024800300ce01ac8138f93097e0ddc1a3909305b103160258049042e4d3c0348067067e019415880c501820dcc44a40c580a2258c45d889b065a03541508ebc8097012c10b80c5117623742e7891c8097012c1b488d8818b3034062412d8a9a152c471405980ce01ac02c4119922e16cc48d411180ce007c011806b12420444940869b1ac2227c09283e1129e389c43a81e910ea0194034896705660a94757836b1c1104464b581111242000c033806500a60134027806900d6001c42480dd038224f40b7854b1fa223dc25a89091ea612147b1411386ee12fa021c34900850446033806500d201ac0e78848821b014c027879c81c7019403482b3018103564ad820b11750316025883e809319d41c8804881830a8400040ab9e561204793400380060134029849d03ea038c2bb40598e9614aa024c2cf211d010e1f081e0803b211c41790d3106d000e00e86a3269e000c0098916805b273c7274003800615cc0e785b3107d000e00184f1009a014c24e801d005a01240558f49084237a406a80511d8e08a402c80430ada00cc74f881b0645000e0268053093a0074016804901563d242108de901aa0144763822900b20314515856d1d3e052400192c8809300740268053093a00b402c8051018212142418ec5045204340628a2b0ada01240688149209216d4001410d80a613c42ac84f702223d12060c01d009a014c24e802d00b2030423f810d09e2156427b8de5022300cc41f80dd12710436028804d00a6127400e802d018211fc6de8229084201640628a2b0ada012406f81490006072a062c5b3125103060298051009a36fc2cf8de280b3014c028804d009e102402c848508fe369a02cc053009a013c72d84831b4900b6351801311f5007600e80c1021a016421c805300a201340278111022628ac28e856d018a152c49088190aba197471282cd055a20444078267029241343dc90130d0614f4266931f122e16d4055802d1d8d044e029804d018a152c4854111803a030408680590042156421c804d009e2c1c7ff880f105e404c0e7921b0381043602c896b0aba2474262810d009a014c027855d059a10e42788a2b0ada0ab47128267209a1e92060c01d018224ec06e8846821b24ac48e806700a60134035852b0a3e37ca081c053009e133c104851b11ba173c33d88ba81830304080c90f01ba20ba060c01d00b2013402780c1106e073c0e0818106d2233a060c0dd0182008206ec04d009e073c42e40c180a60134062854f093a030406e40fb80a6013c5158209099e4ce4245851b060e19ec45340c181824ce441440dd80a60134062854f01ba03ec90f882881f70634074c36909150376029804d018a008c03585731be61384271805b1b420f841ee819f0c121d6a02cc04d00a61274033806b120e016447f80dd0a5615cc071c1cf10550376830882a80b30134029849d1212016447e80db960e23ea02cc65d0a5a01340278a2b0ada23ec86f8059038206041b488c281570144026859f1b821204764401d809a014c24e806700ca01a403586bf003a14742b6852b0e9643c4159802101ba188c06d82ad01560eb41da89708157014c02680ab1dd103760298051120a16cc98f890081b71d2c878804d00a61274027855d01b60704830818110c20d9c46740db80b208244108367104900860098920803b0134029849d00ce0194027806900d615cc28981cf003a0304424401d80a6013c289883101b60134029849d003e0074010802309d237cc28f891a81b70134029849d10560194029804d009e01a46f982cd09f23d2431782b11dd1012e03280690542012a066c66d10e103160a88df6815f069c8bd81aa815737242408eee814f43b418f85aa81370aac9b28000812300fc35f8216811f2a5c54f40898d6a18fc84340718d7e436201fc08f011218b48078071007e1a8c009889c811f00fc0388c730cb10226038803f18e618b435186590d0a2274009859709b61aec325864906f20da45808b650e560ccc13584c31a560dd49c687ef0b622dbc51f910b0f122ddc2a5873280e302241b4808f01121a8c04d81cf147a0d94048887f00e1026e04d80330d46004c7c0408f814e026c04740a78d46004c98340a58b662fd204dc62d057a16cc89e8bf481230d9c5304089807e0224161408f80663e02044c03f011201e463986a321b2004c2db828b16b1022601f86a30112073c51e801316b9022601f86a30b661cac86c801306e62a7a01fc62d055e0e4c63988070302073c0e181c503e6068c8c78393239a18b463990af0cfa00fc0c081c280e3) (ReplayFast.packedGroup 6 0x52c87886430d7e15742ad806f01ce2b5c5638f95231a2aec26e8ae681cf0d945b28f95070a18944f6406f8ab6052c262864320de1a1c31f834114260d9419a8b0116ee1c645b2857d231a04cc07388af024a0d7a02dd1bf25ee35842038151029604fc878864320de197434386bf00b614fc50984c506ca2c045bb83830fc61ef202dc0fb237e4bdc6b0840702a2052c09f90f10c8641bc35f81cf00de04e40dd813103723f1c77981110cba045428e85690a1e14ac21689f3093a0f343ed805b178d04560e78ef30ae624dc4548141023101be07d81511ac21afc20392f721e246fc09f806f0162067405a814b0c8641bc32e86450c7e073c08a8325065205b4923813307ca044403a81418a923a341d381ea822b052c321906f0cba191431f81cf06f244e440887b9022a3e54341832b064e1bcc23541158cba0444746807595be0d945b7406f827e03ec0be90f10c8a190c31f92f7237e073c34681ab0bce0494193807b00ea1bcc03740fb8c1e46fc97b8d61080e05440a5813f21e2190c837865d0d7e073c3469359034a069c08a8fc701f6050442b81c103860de489c8155102204440ab8e8d066a2b7a0a0c1cf144e069a07dc1cf0382070c99b83790296190c837865d0d1a0e640aa8111028203ec0abc7910f724dcc5fe84ef180505060a083350ab62b7a0aac0b90cba1914321863f1f2a43cc323862504863fc44b8881306563f34193820505250546541813fa37e04fc0ec85ae82972b3c0a2c36516b5050619a8ad6827f358420392f7027e26744fb855d13ae44f43ca413fa37e04fc3e885ae827f3584203865d13ca27dc69389c8826f0b1c03c8f090cc20c6417a4135867607dc42d412d8cf61a9208cc37906fe412c5b741118e5a2ec2086c2a1001d023e081810d0222023c08c91bf0b6e45d4566408f86ce023a08cca97142d044e0b780b522ea46640d381a90056074409241118b6e040c1b2917516b1043697b860d08da4be4306846d06e216dc3e8819482072e54478810125ee2e5a038c07102022e5a038cb9500e216cc5c94101972a0dcc2db83751562291c43f8b9081f7204457940f997ce03ec07c8be881f7038c1b48b5681c703ec08080e313bd04065f4837514b503ee5f380f9a5ee16dc5f140e9a1c62c42032c0650fa1038e129852303022b2c85d864506e643c45f440dd871e412a001c0030f89036e00185d081ab000c9b740cf800604fa062c00309b102f600188c0810b000c25b408180060f62036c00300d901ae001859880d3000c950406780060642032c00305890166001871c80a7000c25e405180060e1a027c00309a9013600182548087000c372403980061b5a018c0030da9008e00186c48043000c32d401f8006185200ec0030c0d00360018030800f0204001c01d001a000c00381cf1061001e026804f135d000e00f804d0006008c003801d001a014c02785130ad607040bd882f106e211c2a58e751d4e4b8c732401f8006007c01080238ad228aa00fc01d001a000c00f804d009e15bc4d7401f80d6019c295890b003e008c03492810d36049402188828043000c0428053009e1a6402c832e803b008401c804f001a013405e81c108f6199c001806500d612fc90f8051003902f601080390abe000c2b5856f00a6013c024cf611c2a3d5201cc00d00720034033801f017a012409281a500060ddc2b7869e817b000c25a80bd0042003406781cf0ad615bc06240cf809a013c0e08847105e2c1c41b40c59eae043205ec00d1d4a00e6415804d009e073c0e0402d90023aa2006c00d009200b401c408580ca01ac1bb860d097d0126001806500d62a5c089846c807300e40c18181110a0d944674039906e208c0c68365104900b60068039010a000c2b78053009e0124289816f0042019c03480bd096a0ddc396846d0a9210d41a4802d0ab6242a016c021018a10a4016833511290316029804f0a26013444183351e363a3c78986dd1ba102f6296800d010a000c2b7805180d2019c035800300ca12fc54b83490c1a012401086a300a6014400f8023009e1a8497b83e1024a18fc3228ef3064e16ac985811908d6140c3ac408580060194035869f1ffa044a024c56901a9003601c80210006129c0068085009224ac4838a2b0a3a247432e8103017a24ea024c0850092152c48580210006129c515851d11f6197405ec55d0d7a2562024c021009228ac080854f01f620dc0c080e88093248c0c68048810b000c25a8085025a02f42a7890b1f06243a05ec02111ce03ec4a94085925623d47c192211275003601c816f0042000c042818d018a12d405e893b12c6003447a40bd825a02f2062c08503020634278816f00421a8c0ee8847018a036c47f40c580423ffc409880f0f76404c0629219106d031600184a70b8a10e44138938810b00e404280dd108e03741b48824810b0084333816f0006019c032806900d6065c0e7937d06f2021425a80c50ab6132c354880f202614f421a88f506d222fa062c93b017b29344734085936202f41bf83691276021448340bd919e1d94461408591421992024c049119500e60018053009e03140e4819901c600e40d8856b0a2615bc08688308073014c026804f007238747988e531e4a375404280cf01f2051c27d848520aa02f2071c385004103160108385018a008435180e3106e)))) (q (q (q (ReplayFast.packedGroup 6 0xdcc596801906e206520f2c019032a0d9c57e818125e60dc454841df8726056c0edc3690585056e35191cd07264364009834e824707fc4b240e1859201e408d87d501c103ae349812d05920d847dc805b01c307940c480208197066426b823d05e902c611f8854815b0cec19e800680f738841718eb880e326041a08f1e80d34ce42238609206e12d423a83db24d63eaa02bd2851e0101261be89ba800b073c12980cb06c23e4c0388941000900364ac8f63136a3d0a002c0eb267e182c98a91c10196476c129836105ae0014056800d204e006416790fd1f26192c328939900ae1ad403d909100d227ac429804907fa140c7ab8f1e80f719443258515009206fc1b980b10e89015e075933f0c16032c129836105ae001400c82cf21fa3e4c325819f0ca24e642b6856f0a2a49ac4ab822d093e03e4283807b271e3c6c78a8e191cda015c444842301c21bb2075c0cb1f26094c1b09399059e0064813813301d63d5c091413f8a961534081412393023c7a075c25301960d8416782d702463e4c09991db000a02b4006902700321914325865101d615bc09f87d303f20f5c05e413f87920c742f18445244e426c24f850703d5048e065825306c200148ed82d7015a003400c80710d260f0c32981230d621b02099c1690ee1048e813800501d6094c06583610d26476c16b80ad001a0f0c32984930c8a3e4c1de801925aa0c742b889eb080207ea065c19b000901ee4a280f880e300140cd8f7a8093048c000400580920014251825300f6192c1b0807102b61b0406540fd837a2732002c0fd00e2094c0ad86c1000201ec325836106b601241fd913b04de0d2c16c83af0362361c79080050cf60a8406cc30914150016360800101b20ebc70d82d905f60894005840f1c363c7c00287d31e190016273841d0009048e1d78f2081fb01c4129815b0d82012403d864b06c2032e0cc82d880f725ec89d826f0d2601ec2d485a705f6076c03c8f930932043c1e2813280f701ec038815b227609bc06581e91f2607c424c81230332062401086c12389032e0ad913b06e622f203dc26f227625ec02484a305f616a40ad81fa8093094c89d826f03be0d6c434807102b625ec36080490416094c0ef835b10d216a4188807a809301c4129815b0d8244ec13781df06c20d6c065886907f626144bd8693041604fc880816903620c441a4845900f207c4176810f041a06340c485db001a0f041e284a503ba3d8c6cf8f611e86012407e420d84de07c4038825302b61b041fd898512f644ec2b584a1031a062401083c10a1e077443b85fd06162eb209fc13f0355082e18a807ba58e44042ba407184a6056c89d88b500e2192c338836100f6082c43491008417066425181fb917a0dcc0f4c93f248101ee038897b03d222d4357807b10d24b1c2ba407b80e225ec0f486af05b101c64bd81e9072609bc12983fb02b644ec35a807b06c206340b786a30d2611cc2f08013098201c4071883b0ff107ce434834683d7232445e81eb179a16c45e841ed801630b40d5407b86ae0b5c16491b500f604940d441eb86e624fa0f4d39d21d907860b293b683970bc417c82c7258d06fe2c28a0c837b27042ad89c2828719340d14137826e050a0dcc54f01f106d614e82a3206506b61f881ed0255065e5838100832301741cb41798d1619ba0bbc67b0bd105d609389ce82db0e0c141415f869623120aec69500c5056e34985ee82b317d439f4157a6a21f420aac54907fd054632485008283156430f413f82ca22aa09eca411ba504ce0c4800c826338b416f8f1e82333c143408f2e822b3c2408a8c2c8023096c0084115825a3f1a00fc23b003d044e11b801e801706b400540fb8032026a047c0fb25e6060404789e481f7023c567801906e2297a047c01901f6023a088c0110329023e2db808f25ee06541b88acc811f16dc07c92f7032a2fc4047843502222f6c15292f506f2244c4098beb0f7644f42978bb8822310a40b792f281f71afc08640b1931a263a053c25108cd00668df801880b70c4442d401982220064512818125ee016c4af801921e2191436f8a25030218fc97b80fb015a02c41298a570226401c17d89fd00321f4452b825301f602c405690f10c7e191451281810dbe044c803819b014e491c11e8fd5097e15ca053d2f700321f4452b825301f602c405690f10c7e191451281810dbe044c80382fb0336190c19381150232249405341198ae62d2c2884115827a4a8c3bf4113a29e25447f186f3207248ac1938721027903ee00c8a570d1a17bc8a781251432094c30782770476001c07881aa81cf3e8c0d340198032039c30780fb02231afc6b040fb96be004c34f40e78032358435f8365128501d60e780ae80df2cfc1b28ab680330064878865500de190c83789b306ca2642037c5b700b5006602d85b700324bdc5ac83651599006602d92f700de0e1400c836500b616cc39590f10b6e190c31f84c525ee197430b8ff113da203c28e851f20262d8489e8b4d0aba10e45c6853d167e05bc05a81a91f8e145200cc05b21e216dc31f84c525ee197430b8aa5060e0dfc5488ff11026203c7e687bb202624fc00c820513fa16a456185e50aba10e4804853d02262ada037c5b716d60d9456d405ba37e054409f90f10c8641bc03a805b027e03ec0be816f237e4bdc6b0840702a2) (ReplayFast.packedGroup 6 0x1eec58980df0b7a16dc1b881d9031602740c9d2f50a460e7a04ec25b0556076497b8fcd0bf20a941a0817513223b4c67c8245134a06040478549013a151c734418b86660e0c90988170eba0edc2df92f70b6e185c2ef846d011e221c4458521021505fe0bb85b725ee07920bbc36702fe05dc32e83711db610645548813040a062c1798b770b6227f4395418b8c4a09143438b5105e62a5c5bb8519168505fe0bb817f031619741b8841915da081433c85a90bca3f844ca418b84b6197497b846d25ea175c2f8860d031615f47d0881300b62eb431282450fae076460a405b8cf216a4177805a8317307c20c8679274905fe0bb865d0c3a05fc97b846d25ea17c430683791fe2204c0ec857f0b622ea44748c1082ff4bdc1b88d3482ef4bdc2db8177031601e40bf836726462cfa0bfc38506ce197448988130b661eec3958b7f0cf210648358b4c82ef062c03c92f502fe4c8c1bc89130b6e204c40887bb0f7205dc0ec808f26e627145bf87ec82ef185c0c592f506f2244c40987bb1626129c152825b055601e4991817f25e60b1c346832b05ea216c7d683b103b206640ce895d123e207c0bb845b037a3a120c5c18b0b6e0dc40c3418ba05216dc1b88990830f0d9c552418588da060c3f3417f871e4bd20bad2f702b60dc444b415b843a29ba08dc385203103964fc8285141902964db85cf13c9028e33580a2813f00fc3604077886a170c7e84057823e002a01dd12d007500de0f68036808724d4617400ba0c2002c0218209205e25ca005c0570ade15a47c1844b0016039202bd06100ae01dc01f81d9073501de82082090735015e0528057135647bc10489ba80af029402b80431fce05ec225809f033201dc4d383830c7a0ccc1848f02814b00fc50f4077a2020d0411e80c480af015c1958077067215dc1c290c080ef15cc28e80431f060ce42bb89d72182188c4b840578ae64ce47f3817b0aee177403b8209030e013c02b938b033a029c1d440579406027c19c844b019e02944c08056814b26044cc92851dfe115477e40778086101c4d38043060e0c2428e921680874ce4267906104123f9c0c985dd00ee010c2bb803f0d8211b41a0839b014a26049428efe8087002c7f385dd089605ec0c582090332046c2b6869f00c6010c3e0411b83ae046c3a786c080ef3f9c2f685dd00164ce4348807703a615ac247851280ef3f9c83084910016133c0c985e30bba112c104933901ca149c2b482a70f3212fc807800100ee4a141d0829904fe09cc4b6411b88963e0c26791370a264bfc2b8410b87060ccc4b840e5899e44dc28992ff0ae502964cc84a9133d002e83093391f0605ec005928f0efe3fda04cc03f1fc902062db887f03c9017e05a83411c2e07ca01fc6a300be00fc4218099007f00fc351801300be1afc04080a506d212ca052c369014902061618b5a807f1afc351801300be473401f8b5d16b6046c1b985b7153e21fc0ef403f807e1a8c35f805f002618a433891cd06f2020434783690cb22c74150861b0666198c15d824b06ca050c3a48ad101ca305c10281cf0216110c275403f8d7e1a8c009808100be00fc0a1c68906d2046e1ba8a34807f00fc08d90cd2665046e08d865916ba16dc1b28bef21f62b4208dc36901262d6c87d85b702b5042e0bf93b081cb0b2c31c81f1023608e44b240e3826a036e70b8611016a014c05380d481330da440e408181321a8c04086bf06d21fe2064c7f11371026602f884d0103020402f86a30026227404086bf0d4612ca040c08102de073c1ca841f1266184c35f91cd007e017c351801303b602640198573094e2fd407c8bbd01922f7a04cc933072a1ddc09c80970132474c5ae882d05422872064c43907e215643d492188133252404b91c68103073c1ca81c51292069a02fc05f26c6020202fc08103021afc0718081007e017c0e281c3266e20249da405f839e038c02f80990186260204cd1111301017e07180992222017c04c8a45018706641054099948a07e402f80e3013243f48b0800b021619cc4a583628133017c1a081f901c615b42b786a301b602647bd81fe8133039406480c30c5a026467f40db88b206648e687ff031206140cd922501b605d47e184790eb203e408182f7028625120bac51302ea23244e841f9839e017a0a1c6730bb5017e02f81810103038c8e6808080bf017c07181c5239a1afc7bd827103f5017e07191cd00be0206138846480bf038c0fc91530d7e00fc0e193370fd21afc01f9337010207e407191cd0ce60abc2f283630c8a19440a1857300be14420a1c6730d1e050a0fcc1f901c6060498c820e82eb05d47268e4f09ea3922106c181134d07e60408a450681020610680810d46004c07190e300f21afc7dc85df0b2a07ec2db89e08103038c0fc90e31f72177c2f28257242a020417582ab041f0e8c1d38e888103061416484a303564e7c11e826d223e0204091420d830207e688880e387260b4407183931f2607e2105c2c90f8107fe1558359120507ee1078a0881c7466c1c980e30d7e1a8c30c87f881c706340b783930d5e1ac435f86a302ae07e424c84c100261814071810310764abc25941f98d46004c35f87f906e6262a02cc48900b101261c2804883d74e9c96841e9a6861f420f2c1e903ca2cb44d1836906ea2bf49a1819483cb07944d141e99522)) (q (ReplayFast.packedGroup 6 0x32643181a9016a044a052ca190061007e0e78019003e00fc820856b214e06dc0648a0906d20292064c01f007e15ac85381b7201e179486c86a32286269c064819f04160d04199819b06c247840f1813d1e3e3c5c73791af1e41032601f900f0062030615580f10075007e00c81cf003e00fc82085270ad6403c2f181d3017a00c4155801d0076435c0cf88df03de04c44cb401f807e15ac80785e3003e435c037c2ab0061007e00c803f0a4e15ac80785e50bae01bc1cb83690542000400e801f10b60322037d04121b2429c339868f22860304605819903360d5c22487c100de21dc1a088e50a9604c47ad85b312d103061b086450ca20b24231864126f62fac06088e511de153c78f40c193020442059c0191411029600c8b5b17022dbc5a8854b0879028e1988570813b00fc7c0406b8aea01ac2bb40318062279401f80c0806300fc0008031054200fc86c8a0513de028c14f829b013a0d62051c03f2081027600c803f214e275c50f8a0913ee131404e85fb13fe028c1c88369136d028e00c803f14121a1480589a70c0a21444ca409d80321314504854b0cbe15fc3428839107a0da434b89b7100a200c1c887c70b361ee43f289a7019a092412682bf0fee0fac1f68aea8063006401f8001077e147c278803f00024364051817708961e1c140915b12aa10340188931014a28142d889ff23220272052c03f21b2000401982a50aea3d3c0cd8275050d028e01f8001054200fc86c851f014627dc052803f02ea275a052c03f12a9028e01f90d9140a15fc28f84c30d0a028c4eb805d134e029413588af0fde26541ac80b31f9d05de2a582a113ed05d62788f5f0066249c7d98a0482cf1d5c5ca4161807e0634140415b82b6027e00c809e82b70434517414b8032052c1a08f0526ce0ccc48c414b82860aac0a580008287056c50c814282b700041d78f0522da050e205887f0285052e00c90a5021a05161ba8369147d050e00c8ec31e4e22f42cf9066824f00640a1411380321d4207dc0190e761caa077c1892175038600c8a0c81b305840e340d1898204b205bc4c302f1023e314803f201d004600c8010811314740854011813e004202dc3850ba500a681489fa8033016c00c85d70d3d006602d8019016e00a402d900f149e0244044821880df0d040818507024d00660378019055501be02d8ffd00de00a402d8001250229a406c80d1159e023c0a240d181a200a453f805b250200645348321066a038414b819481c30f3407085490131038678f8f41248e492499740d980b600a400080d110ee29fc940801906420cd45b18f1f1e2e116c6c340d18032168a05bc019015f0aac04ec359000101be02d80d08053006406c809d25ee016c7fe869f0d3a175c31f80290e5a01bc29380af016e29441b88aba816f0a8405b8000815f01bc04e80fb015d02de08985a911f101be02d806f0ae100a602d92f7013a1a7431f869f0bba175c7fe801900de00a443b81eb10a60f943e985a70af601fc77b818f000206542d88a4914f900a607080ef00b64bdc34f85dd0bae3ff400c80d900de463c07d81d3016e00a41f184a1029615744eb85b713a9052e7b18f5d08aa3d0a088cf211cde14c478f40fb80de027402d857b01f6492407682d881f7016c7fe801902b6195a077c05b00de073c2bb40d980b603ea037c05b01c214b4037808f00323ff406c886b01de4bdc088854902ce0aac43341118032027497b8a1b06e206542db8a5080df006404e805b25ee03847fe8937029601bc2a481111e8101be0378b4306ca2aea088c14b079a04444f9406f8b6e01ba0a5c14b145216dc5ac4167832a16dc4be40e18032038402d928102e9056e0b383aa824f361c78f845d1e19038602d871281b3016c0c0886a81a30064086409d80b64a0204cc2ab0522000202dc05b0132016c04e803f06ca250c2db82f32001027604e805b002600fc5af409d80b6004c0c3405b8032034497b809d007e036451f80e1144211b497a85d70bbe23ac02d819281c3197404e80d101b23b6c40887b9070a189497b8195066a27b447580e1024e299c9b98a5e824f28fc397897c81c314743a383850cba1a1c51782030fea130409384f3226e299a06cc09d01a20dfc4be8365144201e49918a5100f21a842f892f7032a15f432e862504963fc440987d7030a056a068c01925ee087404ec17f013a0d9c0bb825b007e4bdc068807908da4bcc99185d70bbe062c070818125ea4bcc1bc816f01b244e44079013139227bc0ec87dd13ed038633b849905de03820c5c18b02fe0344979809d0b620604502418b82fe034497a837925e605bc03c932325ee027460f8ba9202e203c80981d918224e145f640d182fe02740bb80d106f20e0c1068f8a81a302740bb837104b6197454a88930642223c1998edb0c4a10644098811102e042c1038fcd0f721d7455383b701a2108c170418783b2023a0bfc09d06ce05fc1b88aa882ff0d9c0bb809d16020e0c0bf85ff0afa197401f80792646155c0c383091ee62dba0c3c55716020e0c32e913910221ee40c38b6f1d1a126a0c3cb0100162d941358b5a82ff0d9c04e92f716ed02761b38177007e185c0bf833324260dc42db881310221eec3dc92f7162602740c38a9716b22cfc9b984a916c21e345a6409d86660e0c1529213102e1d741db86171026) (ReplayFast.packedGroup 6 0x10d47c390c5153a1e345504073822602d40398aad115a00fc03a8f8080e7044c11585f506d20dcc085918d153a1574496809280e315f405b406f803200fc0c8403b8a3e4dcc26187eb09d900d63ba87eb26e500c631b86350f9500962a780db1381007614180f8803300fc50f80190d7230340b381cf0aea15dc00e80d91171007604b9313038600949944019803a00c400c89f68063000c00e803f208e287c0b3868f016628144eb89ef136e189c21c855906da0fc44ca80310efa1f0c2468487028204ac25380ab134e244433a86a4806315643fd89e4803b00fc50f80331f0200740188034803b00d40cd801c806300fc8aa81d304c609c401f8a1f006600c41588135047e115c08c401d807e411c50f8167006a000c0e9827104c6007435b821f08ae050a01ac03f143e28ea00ec03b12f5006601f86b90d76192487c4003807e43640018071003200fc7ee803500de00cc039806506e60a840008a190fc215ec05e801d047612ec2d9899280e700fc01a80ae80df00fc01a8a0500de006401f8fdd006a275c0b089f7000627bc2ac807100ca27248a190810a2e269a001c071003200fc01a8161201e18a401882ab00ca0dcc03989f71392000c4ca40738b6627d44e38003132501c601f8035016601c480786290b66081a038c03f006a02cc01f80350472063c1c8822500323f741148161043a10e42ac8071040e01cc0db832d0066084c1a08a0e80e718a400c81610d1e01e424c844f0b52041c11a807280e3189c09581ad0f9212a436981890c4201940bb40198c9619cc08d803f031e1acc1c980710aea00cc0b080b313ee006426590bb02ae05bc41d89c880e3063c0cb8459072619d43399161007e046c061819b068226046c380711ca23c846e98d5d09ee3c5c2b58f1c832f063c1c9803f0c9642ec057418f807e440a0bfc0c32221058e1c9904b02bb027c007411b8ce619c408d815d072625d44f785b30b6e080c60083730c0a2b520aec11b0cea19cc0ae816312ea00fc33a867321c60d042298f0482cf00fc95d41638702268208dc11b02bb060401f8240823719cc1ba823882170574551400b9686040c0b18b4702fe042c4e08b07167a059c0bf8163168e042c4e08b07167a002c57b8b37135a019c83781830c92046c2a182150e55046e4e08163168e3ffc40887970abe1dbc0d0410b82fe046c2a5810a823705fc0b18b470bea063c59b913d02361caa0c7c17f02c62d1c89a87fd0f462d04085cb3d20c226b2005c10305fa058c5a3817f1686042c0058b3d0a9613f2085c9c102c62d1c0bf810b02ce065c59e4167a22a26b2085c163168e2cdc311810b02c62d1c33482fd02fe040c3b7800b21a62cf20b1c9ad1686058c019809c82c7023c1614125947228d44058a328247076c014836916e500a6014812315c60b2436f8a7306ea076a091c37303b5005e00b81f4820b074c0cf8199024a15b41408033020a08042b58479039e27ac091887702c60036019856d039226fc006416380ba059a091c07923b6172c1648f932286177c2c98122824b0414100856d0ad606640e7847910ee2704081816303120dd41b48b07024a26b20b1c1e506ea0da452a8f93168d04969cc8f93149504160cc856b0ada058c0e7818f020a04920a3c2cf06b9041610081050a5609c44f5802b08f2295c1b081fd0bca17b4154844d04ae00cc0a3425788f200040ee8f5d0c5e051a0c7c7cd009d051e1378877031e2942007c257001d015679a8e551bae15b42b781471e623d3402a8f2885270da42b24291809e46f40f891c105f233f42a141fb89c6049a00cc01903f5010e00c804281cb00640724061803201820dfc019037d0a2e00c9098801b006400641ef803207ba144c0190cb1018e00c8062850f0064479428580322db2141c019133502fe00c80be84ff00641fb42798032176213bc0190e2109d600c900482bf00640af4273803216e2138c0190f5909b600c939284d700649b540d38032034a133c0191ead099600c845e84c700641d4425f80323efa12ec019077d096600c936684af0064852425580322f22128c0191089093600c884084930064614424380322c0a11cc01913e108ce00c8b52845b00645e1422980322762113c0191591089600c89a8844700645b3422180322aaa10ec01913f1086e00c8b7084330064578421780322fea109c01913cd083e00c8b14841b006459a420b803226e2103c019140d080e00c8c0683ff00645c241f9803230220f9c019166507b600c8c2483d700645ea41e580322eca0f1c019185d077e00c8b8083b7006460e41d7803230620e8c0191855071e00c8af4836f00644cb41a780322b620cec01915c1065600c8a2283270064577418b80322eba0c4c0191395061e00c8b0e830b006455e417f80322d120bcc01914a505de00c897e82eb0064540413d8032304a098c0191401045600c8bce822300645d540f380322ba2066c0191809032e00c8bee819300645fb40c180322fd2052c01915a1028e00c8a60814300645ae40598cf2218c784839d1f69007e02c81cf003e00fc86c90a70ce6450c0e880a280b3073c05281cf007e0e5c33990a721b2007c2b88bff06260c6c07981b7201e178c2f285d70d1e1c2425f80a10192016426881148143066c06580c112f6044a02cc0c9033e3f1c05080590db1))) (q (q (ReplayFast.packedGroup 6 0x160e781d3001a014c2b6856b02d6001401c823f0a4e10b40829039039607c4134804f08f221dc07e88d1020500160e7800504e2007c0e781d3000a0034029856d0ad605ac0248f3500aa169431c823100a2013c50540559e6a01fc29382910462282a028c1d30ada15ac2938057015a015200fc1cf000a00341ce400580a600140788a190071003600c801f020a1a3c029856d001a08fc11e93150d6a18fc325864905f21902006c019003e0414029856d039e02f4216924722da072c02e867503e21ad40278051001901560e7801902fe4a141188f3309360a242a5853e80a72df42b68001039e0d62025c37d070a07fa01ec06106ca002a01dc00701c100de00d8176806b0fc42dd8212802f0a2c02b80e4800f00fc00c80b30d1e000c105806f00520e5c12e8365000206dc8a78a191f9601e416380b1000e02f407a857b002e00ca014c01b045100960598617017e082c28e838b0b6e25c4098832b04e20b1c85a826280474b4433d8513085a1122010c3950031006e04f80350036008404c401b80360dd4010805b14c6006c010805b0135006e32e8edb0036008c0b7880f1f9e060401086188047006c010802320520152011c3750042056c351801b013e008c89781cf0c4a02242ba4023870600841b98375144200f4887402180520dcc012865d0046008400d8065006a00dc01d90bb1ef60ad41bc85c91516443c567403b86e60094011802900360194129818100a6017c4c34023804200a400d8065006a0dcc0128a8f11ca008c560862300da1a9a011c029006a0dcc01080250d46006c44b8a5704a61a4c305803b00462b7c2d98adc80770b5436f40258036008429c8028804300a4351801b00ca00d41b99029059e0e14077804b0c0601cc07c8021004a077489c880f0d9a099c34b402184a61a4c09680eb03e20082012c605059e40a452b8065026a0dec408880f0f221e5c3dc86cd0d2e0b4c0128ba1037a16ec01d85b107ce18ec2d64073806a006c032804b00520e1405b88e480db203c366809280bf18047c3854d227e40644c68993227a2622025c04b003600a43519029142a05bc0328373130e3f444c5404b803600a43519029142a05bc1c280650d26181409f804b00be27141c4810080bf3f4441d80d113b900a600d805f116a01948148a1502de01b401a80290d2627347e8883b0982132c0968be080db00d400d802906e62afc7e88ad280bf006c1b9805b00be004c3a2934313d1017e01a801b00b600a4032805f1f26181409f816f0186056434b88030f7215d428e890d0fee020202fc3730e89016e001801a80ab027c057405386f20e0c8fe8982807b152c50b4037827e06e404a403583b2006e03a803500b6006c0398369006e029c01e805300be002c300809300da201440187fd0ef21e443dc87a31eda015409185910b122bea02ac00b11aa01545a48af9098a4e14117816f039e084202ac55d0b0e2c144dd87f7039e499a029c36900e6006c02d803500ea00dc053803d00aa014c03b800a80a704d425880b500a6470c3d0407781261ff47b688030f2220143bc837b024601dc5af406d8c0244fc091834d16bd01560e7839d013e3cca01ec079012e013430880b51c2e017c01e886901c601b407b81210bd63bcc0d481cf2116043c08483150cf607746c680551c3d02ae0268611016a014c21f8a190e79029e1b4805b231a002c01a8097006e0cac03a801b00e61a1404988030ffa1e443dc8f6d014e02ac09184c526e62da489e872b0b621d0c45b8b7a81570da401a807500b6463406a40a786f62d7a03bc601098a01da01bc037039e029c1b48075006a016c03980ab01b201343158b5881b303e400580970c022a147c3901916aa228c5a440ab813e02aa06ac00b016f0f5404940ab806e073c0538073091200d402d8369016e025c2a5804d01c62dbc2db8304814f00d400d836902462d7c009854b016d00de04f803500b601cc1b480a7006e02ac04b80b786063a9a055c04d0c2202d401e80e6814f01d400d8001075e0e74782403786d2006c04f807300ea00d402d8037012e3fba01bc489009a184405a8051231a036c071803d014e00dc0fb8237073603548f885a90ad6176c0a54097801604fc0dc409385a626f407c4075874e00d400d836900ea073c1c2812316be004c2a58ea680eb006c0244035806a0de400d90d1009100d602d801b00e60da401a8b8316b60c2489c880f0d9a0b4c0058611016a029c027403580b601cc1b480350b6e21fc5ac40358bea027c1b4801b00e601d434b88030ffa1e443dc8f6d1226015c5388f3316d200d41cd4075813e0da400d805b00e6153c0058a71009a02d487a839d1c2e014c43481350b6e1dcc782405b803601cc1ba83691486049c02d8057146e25bc88a89611466445c518405b86d20dd451f81270036290c2fa8293024a152c583869723121ff47b6913d00b500d61638034803701d40398369003200fc0498097001602ac0e7839521b215d410f851d0c72013c5808b6f00361fda055c36900ea26da04bc093007e01d40398369009a184405a8051231a029c807804f16a22ddc5b28b6f0ab201d41b481d516b5024e0a2807586d200fc86c82c280e70dcc1b4810b045601cc005854d00ea2ab42c7800b09522a74048806e80eb08ac1b4861b06e6042c039800b0a9a) (ReplayFast.packedGroup 6 0x14612d80b50152027c6274049902600ec34380370be604c40b788110f9e091c2fb817703120134021c213006a00ec32e81b70572162c7c4821c806f189401d40358076189401b82390076197400882fd04a20934021802905163ffc40988111f9a1e043dd87970f7200d4103821309861d842dd9373003203fc1f383e9203e04a466a8707040a06d404180bb0956171c1464035807608e402180291ffe20443cb828b0069010e0219025006d010e1098043031200ec32e8007043a06fc5c64039813e00e2021c05300d208e4109851f0986163422880370076197400882fd0d0e001c10e81bf210a284440883e70f221e5c3dc84ff26e603fc09484170e0618ec37c8763040e1cd41f783d109da0b7408b4037806e010c40887b904720044003826b009206dc109937306560162024c043006e082c407874d00760ae43a9403784d600ec0038037037e3c1c145403780221a4c02188110f7208e402484b1026e014401b860500a704c42db801880a3004401d8679059e19743678205064e0cac9b982128093010c4079013047206dc1b8803703b21f4410e87dd0311010e01d865d0086082c988803b04723ffc01480071e0e06fa021c03b0cba432a008c019042608940218131007619a41c18ff3101e1a1c00881b70b420adc408857d017e162c261821d041208e2008c0bf000e0e7c871801102ed010e112803b070619a4128824d008605dc00c86171fe60a941b88813102e06dc3dd875d1626108404f83330b7e00041db8f650fb2037c09d83c725b5010e00c80bf044a18143e88189007619a41c18ff3102e1d740db82b7065a185c4a38251049a010412e83b6808317dc33483831fe620443a388130f76185c1d981490c621084256816d25b500f600d8258805f15743274017839e005a016c03f04e9008e00d80d2802b131426484c70029006600d809f005e008c00c872f016500660ef803d03c60dfc00c865d005a008c02081d7001e032425881351d1a02ac0c5403d804630340594039942a003a016c219004600bc059872f06ca077a011c02303e600f4021801906663c849cf916d068244bc0618575007200b201ec02f007a008c02481e2807b02cc01181e303d6188c02181f300320e0c19980891e6a3c842ba81b106823e4c007402380060a2200cc04103ae008c0f5855d03c602cc00c8393072a0a22011c02f007a078c059809f004601260f981cf227a15d413c8088804702cc017913d03a21cbc0ef8139013e003c1b2918d0432008c2d890fb03d901060599061005f0104017805103ad00be024802f03f2156c0294049805e0124029c03d03c50126020816f0092077c1bf81f900a6075c1b38175005e44e44079013243210d48c6818a80a70104028c183016501260598181008100be020816f03f207ac02481e30abe00bc3b281d6805f00bc0c680408093000c017c1eb008205bc0fc81df016601240eb8559087248643d386d1102a01440f1802f06ca0862017c02f03e60e540fc847702a247340e840518cce188c1bf86ac8093060c020c02f03e601040f18019072a02ca020c04103f201242ad81d7222a02ca024c0411d4a01040fc8667005e07cc0eb804901660e3c0ef9311101e404c028818b0e4e0322028d18d00a101261c2809f1e6901060f5804903be188c0fc855f0cce0e141b282190082014431c80b3009e4d640eb818b21660322028c36702e90126059802f03e60e3c9b08253050e05d2020c205016607e42af8667005e07cc367817500820fe40ef404183f2157c33386cf02ea188c0fc855f0cce1ab41b28219102602cc43f81ed25164d640c5403d812202ca017c02f016600f40b181e2807b07e401e81d70ab600bc0ae806503160e34064403d83b200be17e8288803f03ec060401783060712004c1c7014a067425c8184800b005c0028e9707623c1411f800902ca01aa004ce21002e001474b83b11e0a08fc79981ab01da002401c80411e5e395c4ed84f71e69002600b80051d2e0ec4782823f00fa01aa002c005002e00f40cc88df1c42066c79982db003602f40f78f3308a214dc797815309c6002408e4005809e066400f8e211e6600f40178027019e031400281f103f63cba01ec049033200f2024ce9707623c140f0803d9c42005c01e82df1e0a42a400b801f022600f403d8269035500f600f80630226006c0ce8049016a3ccc01e85490149012600f811304b638846c780491d2e053c06b86f08093072474b81cf04e1007e71080170036489400f80491e0a0ec416f8e970336014499d825880a3005c00d932b26ba0652024c017003e489400d823f009207f403d819526ba03b4829404986564cec074401f852a238200bc0010092363c130801f10963a5c0b4801b00a2006479a805300aa03943ff8063002e00ea02ac08510d205da029c01f10963a5c002857080a300040248d8f04c2007c4258e97000a3cbc0b481cd1e6a01440d981af1cae39c427b814d04f6416466c40519bb20d4424184850db63cac79384270b49012602882db10963a5c00f801b000a3cbc0cf8e210336054c7998e710dc2138c37f87b100923cd2028c01f10963a5c0028f2f003601440cf8f331c42138c0524051803e212c74b80051e5e006c1b2819f00f638840cd81331e66051c27180a0809314c42a9401f810e3c12006d1490345)) (q (ReplayFast.packedGroup 5 0xb41b28222805b44f42d983650e55009e01382db006e006c00a83650485009e16d8617054200dc012801b242619a41c1832d056e204440b894706ca1d043ae804705ca0edc020800b03d2005c10d918d26b2131401380228057005c09e402984364214111401f80220052001c003003d009600d8025014a0dc4051801506ca0282012c011024e006c2db887f019500469a1801080431cbc025400f8c36003c00f8272801f007c005801703b6003c0b781ff06fa18cc10b400f803e001c0ff800b06fa00842be8249001e0d940e3400f805a21fc00740218542092c00b81db086a073c34585f706861f5c39c87310f261dec14783650172071c1638217038a07041898011216a0554124401f804200fc86c801f0585002e00d802503ca000c014800a804b006c018802500160d940c2802b003100c60bc802506ce002a012c025030e001c51680dd030a0dc40bc40258d460bf413b802502b900ae00d85b710fe0442014c0310031009e0b7802e802f00a400b9061000d005e00b8035009e009c015931310ba001a015c04f004e005c01a8573000e060c01d81c0802f00e40038035009e009c2b9802b002e00ee94480c68073001c01a8067004e4c4c00b802b800e06ec033802b10f606947e384d3006f004400c4035a22a001a019c87f04c900c600f802180660274003401f800e023c001802106d216cc00f4029839e001a012c0152686001a00ac019004a0dcc1298015007a00a430b80072096073c1bc809f24ce25c2014c253002a000c10681e7042d009600d8253002a000c3e886df0b6e16cc07981930c16191432582cf202900567f080068023027c0864007803600ec32e8edb003200ec1c280110416204c3dd8fcd006e00d401d865d0d0e001c012817704da09142fc8b2b002a18c40148483095211f40c4803126720874017816f00710096008820b102e1d7440887b9006a00ec32e826b013e0a842db8001026218140db83351ee20edc28e913d03921f443f08578802b00d489e826a8023004400a880f00760dfc01d834b004a08748098213007619749c284c5031200bc01484b5013e15c2008c011006a047c1b281b6802b00640218213101e00ec32e8251049a01240458353049e0052021c21302de2044407803509e200ec32e801105fa094412685cd011a01440c4804300f2047c163821d26d205c421c843b0a6a14cc16080290d8e1c0c097827d1cc6356c2864051806a10cc21a80291eee0872024c21302de00d401d80490afe081c0288053043a097c89e827e80a705ec01a405182de00d40c48f890312160c2c08251049a08740b981710d861b8c028836702ed) (ReplayFast.packedGroup 4 0x32001c01b8003004a006c0008013001200440ff800f26b205f4071815f07320012004c0030002006c01b81c7002a0d940ff4001806e007c01080370006009400d8001001608840d3801706fe130c333819d0ab600248c68023006200ba005c001006e009400d801d001621fc2db802a8017073c1bf800d231a002c37a89131026204440787790f22404c9c2816f10fe0554066400d801a005c30b8255045a1aac3c78811001601349ac811502fa01c4071820e803b185c11180170986086c014855b0dea203c005901326b246340b785d5046500060108037004a006c00b80010442086c1c2800d004e08ca006c4390aba131401a4001803600940108017006e0dfc0e78001033a131400e82270aba10e4811878f1026203c0058fcd202602d429e816f001a02e4022401da27a16cc0c94001805a0dfc00d8017006e000c04f8001003a4d1446d8284800300dc7c08529054200040e7813500d500b601b801b004f44f40194021802e00dc01380dd003600841b2821a80430d9400d802d004a009c01b80dd0042088c11986f50872002c0188428804300b401284c5006e009c06e800300360d94119855d0872008401ad0230f1e203c00590130a7a00c60b79358805b009401b802701ba006c8c6800b0dea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29128 : (runProg 6 (evenMask 217) (s29128,get4 s29128 0) p29128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h23 h30 h32 h52 h58 h60 h64 h78 h87 h96 h106 h110 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29128 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z914,(R Z5045 u15 15),Z914,Z914⟩,⟨Z1805,Z5802,Z1805,Z1805⟩,⟨(R u53 Z2761 53),Z7070,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4276 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u23 Z1135 23),(R Z5188 u120 120),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z1984,Z6138,Z1984,Z1984⟩,⟨(R u60 (R u52 Z3072 52) 60),Z7429,(R u60 (R u52 Z3072 52) 60),(R u60 (R u52 Z3072 52) 60)⟩⟩,⟨⟨(R u65 Z415 65),Z4536,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1352,(R Z5427 u120 120),Z1352,Z1352⟩,⟨Z2215,Z6458,Z2215,Z2215⟩,⟨Z3422,(R Z7701 u110 110),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z628 78),(R Z4920 u15 15),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 (R u23 Z1558 23) 32),(R Z5582 u120 120),(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6825 u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4052 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,(R Z5084 u120 120),Z970,Z970⟩,⟨(R u52 (R u4 Z1837 4) 52),Z5855,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z7144 u64 64),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨Z225,Z4314,Z225,Z225⟩,⟨(R u32 (R u23 Z1191 23) 32),Z5331,(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨(R Z2027 u111 111),Z6214,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7475 u110 110),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4588 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1387,Z5482,Z1387,Z1387⟩,⟨(R u60 Z2256 60),Z6509,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3489,(R (R Z7731 u64 64) u111 111),Z3489,Z3489⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4957 u15 15),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1605 u87 87),Z5681,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2639,(R Z6898 u111 111),Z2639,Z2639⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4113 u15 15),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1018 u116 116),Z5113,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u117 Z1905 117),Z5994,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2932 121),Z7227,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z322,Z4378,Z322,Z322⟩,⟨(R u57 Z1253 57),Z5365,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2083,Z6302,Z2083,Z2083⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7587 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z544,Z4676,Z544,Z544⟩,⟨(R (R Z1442 u96 96) u124 124),Z5527,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6626 u64 64),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3566,(R (R Z7814 u64 64) u110 110),Z3566,Z3566⟩⟩,⟨⟨(R Z753 u111 111),(R Z4993 u15 15),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u65 Z1694 65),Z5720,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2721 53),(R Z6968 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4160,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u30 Z1090 30),(R Z5155 u106 106),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1948,Z6058,Z1948,Z1948⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z7282 u64 64),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4474 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1302,Z5395,Z1302,Z1302⟩,⟨Z2147,Z6379,Z2147,Z2147⟩,⟨Z3359,Z7662,Z3359,Z3359⟩⟩,⟨⟨(R u68 Z581 68),(R Z4715 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1498 u94 94),Z5553,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2423 u15 15) u48 48),(R (R Z6705 u64 64) u111 111),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3632,(R (R Z7847 u64 64) u111 111),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5015 u15 15) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u106 106),(R Z5760 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2742 117),(R Z7015 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3879,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u23 Z928 23),(R (R Z5052 u15 15) u120 120),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨Z1815,(R Z5812 u120 120),Z1815,Z1815⟩,⟨(R u117 Z2785 117),Z7083,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4290,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u23 Z1146 23),Z5316,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2000,Z6150,Z2000,Z2000⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7435,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4552,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1366,Z5446,Z1366,Z1366⟩,⟨Z2224,Z6474,Z2224,Z2224⟩,⟨Z3428,(R Z7708 u110 110),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z633 78),(R Z4941 u15 15),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1566,Z5655,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6850,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4076 u15 15),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 (R u4 Z980 4) 52),Z5094,(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u68 Z1853 68),Z5862,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2843 117),(R Z7160 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z253 u14 14),Z4326,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5336 u120 120),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2033,Z6234,Z2033,Z2033⟩,⟨(R Z3234 u64 64),(R (R Z7487 u64 64) u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4608 u120 120),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1393,Z5494,Z1393,Z1393⟩,⟨(R u112 Z2275 112),(R Z6522 u111 111),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3498,(R Z7784 u111 111),Z3498,Z3498⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z4964 u15 15),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u32 Z1611 32),(R Z5694 u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2661 u116 116),(R Z6914 u111 111),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4118 u15 15),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 (R u23 Z1036 23) 53),Z5129,(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨(R u117 Z1913 117),Z6010,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2937 121),Z7241,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z332 u87 87),Z4386,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u121 Z1268 121),Z5371,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2093 57),Z6326,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3323,(R Z7620 u111 111),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z551 4),Z4686,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5532 u106 106),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2353,(R Z6642 u111 111),Z2353,Z2353⟩,⟨Z3577,(R Z7820 u111 111),Z3577,Z3577⟩⟩,⟨⟨Z758,(R (R Z4998 u15 15) u120 120),Z758,Z758⟩,⟨Z1706,Z5730,Z1706,Z1706⟩,⟨(R u53 Z2726 53),(R Z6979 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4174 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,Z5163,Z1114,Z1114⟩,⟨Z1962,Z6078,Z1962,Z1962⟩,⟨(R u57 Z3012 57),Z7332,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4494,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1317,Z5406,Z1317,Z1317⟩,⟨(R Z2157 u58 58),Z6402,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3376,(R Z7670 u111 111),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z589 68),Z4730,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5558,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u112 Z2497 112),(R Z6730 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3639⟩,⟨⟨Z882,(R (R Z5020 u15 15) u106 106),Z882,Z882⟩,⟨Z1770,(R Z5766 u106 106),Z1770,Z1770⟩,⟨(R u117 Z2748 117),(R Z7019 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z947,Z5074,Z947,Z947⟩,⟨(R u4 Z1822 4),(R Z5824 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2789 117),Z7119,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4298 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u23 Z1154 23),Z5321,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2007,Z6170,Z2007,Z2007⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7443 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4566 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,Z5456,Z1372,Z1372⟩,⟨(R Z2236 u111 111),(R Z6489 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3445,Z7713,Z3445,Z3445⟩⟩,⟨⟨Z638,(R Z4946 u15 15),Z638,Z638⟩,⟨Z1592,(R Z5666 u106 106),Z1592,Z1592⟩,⟨(R Z2585 u58 58),Z6857,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4088 u15 15),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u52 (R u4 Z989 4) 52),Z5103,(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨Z1871,Z5954,Z1871,Z1871⟩,⟨(R Z2883 u64 64),(R Z7185 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z268 78),Z4346,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5353 u106 106),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2053,Z6258,Z2053,Z2053⟩,⟨Z3246,Z7506,Z3246,Z3246⟩⟩,⟨⟨Z525,Z4632,Z525,Z525⟩,⟨(R u32 Z1399 32),Z5502,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2299,Z6577,Z2299,Z2299⟩,⟨Z3538,(R (R Z7791 u110 110) u111 111),Z3538,Z3538⟩⟩,⟨⟨Z734,(R (R Z4969 u15 15) u106 106),Z734,Z734⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z5704 u120 120),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨(R u60 (R u52 Z2668 52) 60),Z6939,(R u60 (R u52 Z2668 52) 60),(R u60 (R u52 Z2668 52) 60)⟩,Z3749⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4130,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5134 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,(R Z6026 u64 64),Z1924,Z1924⟩,⟨(R u121 Z2944 121),(R Z7247 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4398,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1276 121),(R Z5380 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),(R Z6346 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3337,Z7638,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z560 4),(R Z4695 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u30 Z1455 30),(R Z5538 u120 120),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z6670 u64 64),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3594,(R (R Z7827 u110 110) u111 111),Z3594,Z3594⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z5003 u15 15),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1735,(R Z5743 u120 120),Z1735,Z1735⟩,⟨(R u53 Z2734 53),(R Z6989 u111 111),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4182,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1124 u94 94),Z5170,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1972 u110 110),(R Z6098 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z3036 121),(R Z7369 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4500 u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1335 u94 94),(R Z5413 u120 120),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2189,Z6426,Z2189,Z2189⟩,⟨Z3384,(R Z7677 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z618,(R Z4910 u15 15),Z618,Z618⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5564,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u112 (R (R Z2501 u110 110) u111 111) 112),Z6782,(R u112 (R (R Z2501 u110 110) u111 111) 112),(R u112 (R (R Z2501 u110 110) u111 111) 112)⟩,Z3645⟩,⟨⟨Z895,(R Z5027 u15 15),Z895,Z895⟩,⟨Z1782,(R Z5778 u106 106),Z1782,Z1782⟩,⟨Z2753,(R Z7026 u64 64),Z2753,Z2753⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3934 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u87 87),Z5079,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1831 4),(R Z5833 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2809 53),(R Z7125 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4306,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u23 Z1186 23),Z5326,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2022,Z6186,Z2022,Z2022⟩,⟨(R Z3205 u110 110),Z7462,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4574 u106 106) u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1377,(R Z5468 u106 106),Z1377,Z1377⟩,⟨(R Z2240 u111 111),Z6497,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3471,(R Z7723 u110 110),Z3471,Z3471⟩⟩,⟨⟨(R u78 Z679 78),(R Z4951 u15 15),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5674,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R Z2610 u116 116),(R Z6873 u64 64),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4105 u15 15) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),Z5107,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1885 53),Z5970,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2927 57),(R Z7199 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z281,Z4362,Z281,Z281⟩,⟨(R u57 Z1242 57),Z5358,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2065 112),Z6274,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3260 u111 111),(R Z7538 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z538,(R Z4636 u120 120),Z538,Z538⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z5522 u106 106),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨Z2318,Z6606,Z2318,Z2318⟩,⟨Z3557,(R Z7800 u111 111),Z3557,Z3557⟩⟩,⟨⟨Z742,(R Z4977 u15 15),Z742,Z742⟩,⟨Z1659,(R Z5711 u106 106),Z1659,Z1659⟩,⟨(R u60 (R u52 Z2680 52) 60),Z6953,(R u60 (R u52 Z2680 52) 60),(R u60 (R u52 Z2680 52) 60)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4136,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1069 117),Z5143,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1938,Z6042,Z1938,Z1938⟩,⟨(R u121 Z2981 121),(R Z7269 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4408 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1282,Z5388,Z1282,Z1282⟩,⟨(R Z2131 u106 106),Z6370,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3352,Z7654,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z566 4),Z4703,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1487,(R Z5545 u106 106),Z1487,Z1487⟩,⟨Z2412,(R (R Z6690 u110 110) u111 111),Z2412,Z2412⟩,⟨Z3616,(R (R Z7837 u110 110) u111 111),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z825 1),(R Z5010 u15 15),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1744,(R Z5753 u106 106),Z1744,Z1744⟩,⟨(R u117 Z2738 117),(R Z7008 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4260,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1128 u94 94),Z5181,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1976 u110 110),Z6110,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z3040 121),(R Z7422 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4514 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1339 u94 94),Z5420,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2198,Z6449,Z2198,Z2198⟩,⟨Z3413,(R (R Z7684 u64 64) u110 110),Z3413,Z3413⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4915 u15 15),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1553,Z5575,Z1553,Z1553⟩,⟨(R u112 (R Z2505 u111 111) 112),Z6812,(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,Z3675⟩,⟨⟨Z903,(R Z5034 u15 15),Z903,Z903⟩,⟨Z1797,(R (R Z5785 u106 106) u120 120),Z1797,Z1797⟩,⟨(R u53 Z2757 53),(R (R Z7033 u64 64) u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z915,(R Z5046 u15 15),Z915,Z915⟩,⟨Z1808,(R Z5803 u120 120),Z1808,Z1808⟩,⟨(R u53 Z2762 53),Z7071,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z175,Z4280,Z175,Z175⟩,⟨(R u23 Z1136 23),(R Z5189 u120 120),(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨Z1986,Z6142,Z1986,Z1986⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),(R Z7430 u110 110),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4538 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z5429,Z1358,Z1358⟩,⟨Z2217,Z6462,Z2217,Z2217⟩,⟨Z3424,(R Z7702 u111 111),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z629 78),(R Z4937 u15 15),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 Z1560 32),(R Z5583 u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6828 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4060 u15 15),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z973 4),Z5086,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u52 (R u4 Z1838 4) 52),Z5856,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u53 Z2820 53),Z7146,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z228,Z4316,Z228,Z228⟩,⟨(R u23 Z1192 23),Z5332,(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨(R Z2028 u111 111),(R Z6218 u110 110),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3211,(R Z7476 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z478 78),Z4592,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1389,Z5483,Z1389,Z1389⟩,⟨(R u60 Z2258 60),Z6510,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3491,(R Z7773 u111 111),Z3491,Z3491⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4960 u15 15),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5682,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2658,(R Z6900 u64 64),Z2658,Z2658⟩,Z3733⟩⟩,⟨⟨⟨Z88,(R Z4114 u15 15),Z88,Z88⟩,⟨Z1023,Z5114,Z1023,Z1023⟩,⟨(R u117 Z1907 117),Z5998,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2933 121),Z7229,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z328 u87 87),Z4380,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u57 Z1254 57),Z5367,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2086 57),Z6306,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3317,(R Z7604 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z545,(R Z4679 u120 120),Z545,Z545⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5528 u120 120),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6630,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3572,(R (R Z7816 u64 64) u111 111),Z3572,Z3572⟩⟩,⟨⟨(R Z754 u111 111),(R Z4994 u15 15),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1698 65),Z5723,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2722 53),(R Z6970 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4166,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u30 Z1093 30),(R Z5156 u106 106),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1949,Z6070,Z1949,Z1949⟩,⟨(R u60 (R u57 Z3003 57) 60),(R (R Z7287 u110 110) u111 111),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4476 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u30 Z1305 30),Z5396,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2149,Z6382,Z2149,Z2149⟩,⟨Z3372,(R Z7663 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z583 68),(R Z4716 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1499,Z5554,Z1499,Z1499⟩,⟨(R (R Z2424 u15 15) u48 48),Z6716,(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,⟨Z3633,(R (R (R Z7850 u64 64) u110 110) u111 111),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5016 u15 15) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1763 u106 106),(R Z5762 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2744 117),Z7016,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u23 Z935 23),(R (R Z5053 u15 15) u120 120),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1816,(R Z5813 u120 120),Z1816,Z1816⟩,⟨(R u117 Z2786 117),Z7107,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z192 1),Z4291,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u23 Z1151 23),(R Z5317 u106 106),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2001,(R Z6154 u110 110),Z2001,Z2001⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7438,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4556 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1367,Z5448,Z1367,Z1367⟩,⟨Z2225,(R Z6477 u110 110),Z2225,Z2225⟩,⟨Z3430,(R Z7709 u111 111),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4942 u15 15) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u23 Z1568 23),Z5657,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6852 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4080 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),Z5096,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),(R Z5864 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2844 117),(R Z7162 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4334,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),Z5338,(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨Z2040,Z6238,Z2040,Z2040⟩,⟨(R Z3235 u64 64),Z7495,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),Z4616,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1394,(R Z5495 u120 120),Z1394,Z1394⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6529 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3501,(R Z7786 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z4965 u15 15),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u32 Z1612 32),Z5696,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2663 u116 116),(R Z6916 u64 64),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4120 u15 15),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z5130,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u117 Z1914 117),(R Z6014 u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2938 121),Z7242,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z333 u87 87),Z4388,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u121 Z1270 121),(R Z5374 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),Z6330,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,(R (R Z7631 u64 64) u111 111),Z3325,Z3325⟩⟩,⟨⟨(R u4 Z554 4),Z4687,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,Z5534,Z1447,Z1447⟩,⟨Z2354,Z6654,Z2354,Z2354⟩,⟨Z3579,(R Z7822 u64 64),Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5000 u15 15),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1712,Z5738,Z1712,Z1712⟩,⟨(R u53 Z2728 53),(R Z6981 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4175 u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1118,Z5166,Z1118,Z1118⟩,⟨Z1963,Z6082,Z1963,Z1963⟩,⟨(R u57 Z3013 57),(R Z7342 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4496,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1328,Z5407,Z1328,Z1328⟩,⟨(R Z2159 u58 58),Z6418,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3378,(R Z7672 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u68 Z590 68),Z4732,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u30 Z1505 30),Z5560,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u112 Z2498 112),Z6742,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3641⟩,⟨⟨Z885,(R Z5021 u15 15),Z885,Z885⟩,⟨Z1771,(R Z5774 u106 106),Z1771,Z1771⟩,⟨(R u117 Z2749 117),(R Z7021 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z952,Z5076,Z952,Z952⟩,⟨(R u4 Z1825 4),Z5826,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2806,Z7120,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z207 65),(R Z4299 u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u23 Z1155 23),Z5322,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2009,Z6174,Z2009,Z2009⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7455,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z436,(R Z4567 u106 106),Z436,Z436⟩,⟨Z1373,Z5458,Z1373,Z1373⟩,⟨(R Z2237 u111 111),(R Z6490 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3446,(R Z7715 u111 111),Z3446,Z3446⟩⟩,⟨⟨Z640,(R Z4947 u15 15),Z640,Z640⟩,⟨Z1595,(R Z5667 u106 106),Z1595,Z1595⟩,⟨(R Z2607 u116 116),(R Z6860 u111 111),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4089 u15 15),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u52 (R u4 Z990 4) 52),Z5104,(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u53 Z1874 53),Z5958,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2920 57),Z7190,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z270,Z4350,Z270,Z270⟩,⟨(R (R Z1234 u96 96) u120 120),Z5354,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2055 u48 48),Z6262,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3255,(R Z7508 u110 110),Z3255,Z3255⟩⟩,⟨⟨Z526,(R Z4633 u120 120),Z526,Z526⟩,⟨(R u60 (R u32 Z1401 32) 60),(R Z5504 u120 120),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨Z2304,Z6578,Z2304,Z2304⟩,⟨Z3539,(R (R Z7793 u64 64) u110 110),Z3539,Z3539⟩⟩,⟨⟨Z736,(R Z4973 u15 15),Z736,Z736⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5707,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u60 (R u52 Z2671 52) 60),Z6940,(R u60 (R u52 Z2671 52) 60),(R u60 (R u52 Z2671 52) 60)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4132,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),Z5136,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1926,Z6030,Z1926,Z1926⟩,⟨(R u121 Z2945 121),(R Z7261 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4400,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1277 121),(R Z5381 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),Z6350,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3339,(R Z7639 u110 110),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z561 4),(R Z4696 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1464,Z5540,Z1464,Z1464⟩,⟨(R (R Z2371 u14 14) u48 48),(R Z6674 u110 110),(R (R Z2371 u14 14) u48 48),(R (R Z2371 u14 14) u48 48)⟩,⟨Z3596,(R (R Z7829 u64 64) u110 110),Z3596,Z3596⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z5004 u15 15),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1736,Z5745,Z1736,Z1736⟩,⟨(R u53 Z2735 53),(R Z6991 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4184,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1125,Z5171,Z1125,Z1125⟩,⟨Z1973,(R Z6100 u64 64),Z1973,Z1973⟩,⟨(R u121 Z3037 121),(R Z7387 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4506,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1336 u94 94),(R Z5414 u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2193,Z6430,Z2193,Z2193⟩,⟨Z3385,(R Z7679 u111 111),Z3385,Z3385⟩⟩,⟨⟨Z619,(R (R Z4911 u15 15) u106 106),Z619,Z619⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5565,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u112 (R (R Z2502 u110 110) u111 111) 112),Z6787,(R u112 (R (R Z2502 u110 110) u111 111) 112),(R u112 (R (R Z2502 u110 110) u111 111) 112)⟩,Z3647⟩,⟨⟨Z897,(R Z5028 u15 15),Z897,Z897⟩,⟨Z1787,(R (R Z5779 u106 106) u120 120),Z1787,Z1787⟩,⟨(R u53 Z2754 53),(R Z7028 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3958 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z967,Z5080,Z967,Z967⟩,⟨(R u4 Z1833 4),(R Z5834 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z7127 u64 64),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4308,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 (R u23 Z1187 23) 32),Z5328,(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨(R Z2024 u111 111),Z6202,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z3206 u94 94),(R Z7464 u110 110),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z464,(R (R Z4576 u106 106) u120 120),Z464,Z464⟩,⟨Z1379,(R (R Z5469 u106 106) u120 120),Z1379,Z1379⟩,⟨(R Z2241 u111 111),Z6501,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3472,(R Z7724 u111 111),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z680 78),(R Z4952 u15 15),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1602 u96 96),Z5675,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2611,(R (R Z6878 u110 110) u111 111),Z2611,Z2611⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4106 u15 15) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),Z5109,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1888 53),Z5974,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2928 57),(R Z7212 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u23 Z291 23),Z4364,(R u23 Z291 23),(R u23 Z291 23)⟩,⟨(R u57 Z1248 57),(R Z5359 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2067 112),(R Z6282 u111 111),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3261 u111 111),Z7540,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z540,Z4644,Z540,Z540⟩,⟨Z1422,Z5523,Z1422,Z1422⟩,⟨Z2320,Z6610,Z2320,Z2320⟩,⟨Z3559,(R Z7805 u111 111),Z3559,Z3559⟩⟩,⟨⟨Z743,(R Z4978 u15 15),Z743,Z743⟩,⟨(R u1 Z1663 1),(R Z5712 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u60 (R u52 Z2681 52) 60),(R Z6958 u64 64),(R u60 (R u52 Z2681 52) 60),(R u60 (R u52 Z2681 52) 60)⟩,Z3757⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4142,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1076,(R Z5149 u106 106),Z1076,Z1076⟩,⟨Z1939,Z6046,Z1939,Z1939⟩,⟨(R (R Z2998 u106 106) u124 124),Z7272,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u4 Z347 4),Z4414,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1288,Z5391,Z1288,Z1288⟩,⟨Z2137,Z6374,Z2137,Z2137⟩,⟨Z3353,Z7655,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z574 68),Z4704,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1495 u94 94),(R (R Z5547 u106 106) u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2413,(R (R Z6692 u110 110) u111 111),Z2413,Z2413⟩,⟨Z3617,(R (R Z7839 u64 64) u110 110),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z840 65),(R Z5011 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1750,(R Z5755 u106 106),Z1750,Z1750⟩,⟨(R u117 Z2739 117),Z7009,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4266,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u23 Z1130 23),Z5182,(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z1977,Z6114,Z1977,Z1977⟩,⟨(R u121 Z3041 121),Z7423,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4516 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1340 u94 94),Z5423,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2207,Z6450,Z2207,Z2207⟩,⟨Z3415,(R (R Z7686 u64 64) u111 111),Z3415,Z3415⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4916 u15 15),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1554 32),Z5576,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 (R Z2506 u110 110) 112),Z6818,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,Z3677⟩,⟨⟨Z908,(R Z5035 u15 15),Z908,Z908⟩,⟨Z1799,(R Z5788 u106 106),Z1799,Z1799⟩,⟨(R u53 Z2758 53),(R (R Z7035 u64 64) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3877,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,(R (R Z5047 u15 15) u120 120),Z917,Z917⟩,⟨Z1813,Z5805,Z1813,Z1813⟩,⟨(R u53 Z2763 53),Z7076,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4284,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u23 Z1137 23),Z5192,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z1995,Z6145,Z1995,Z1995⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7431 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4540 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1363,Z5430,Z1363,Z1363⟩,⟨Z2219,Z6466,Z2219,Z2219⟩,⟨Z3425,(R Z7704 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z631 78),(R Z4938 u15 15),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 (R u23 Z1562 23) 32),Z5586,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6833,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4068 u15 15),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),Z5088,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R Z5858 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z7149 u111 111),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4322,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1197 32),Z5334,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2029 u111 111),(R Z6222 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3232 u64 64),(R Z7479 u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),Z4599,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1390,(R Z5484 u120 120),Z1390,Z1390⟩,⟨(R Z2264 u48 48),(R Z6517 u110 110),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3493,(R Z7778 u110 110),Z3493,Z3493⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R Z4961 u15 15),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5683 u120 120),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2659,Z6910,Z2659,Z2659⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4115 u15 15),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 (R u23 Z1027 23) 53),Z5127,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R u117 Z1909 117),Z6002,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2934 121),(R Z7235 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z329,(R Z4382 u106 106),Z329,Z329⟩,⟨Z1256,Z5368,Z1256,Z1256⟩,⟨(R u57 Z2089 57),Z6318,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3318,Z7612,Z3318,Z3318⟩⟩,⟨⟨Z546,(R Z4680 u120 120),Z546,Z546⟩,⟨(R Z1444 u124 124),Z5530,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2346 u110 110),Z6634,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3574,Z7818,Z3574,Z3574⟩⟩,⟨⟨(R Z755 u111 111),(R Z4996 u15 15),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u65 Z1700 65),Z5727,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2724 53),Z6971,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4167,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1105,Z5159,Z1105,Z1105⟩,⟨Z1951,Z6074,Z1951,Z1951⟩,⟨(R u57 Z3010 57),(R (R Z7289 u64 64) u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4482,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1312 u58 58),Z5403,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2151,(R Z6386 u110 110),Z2151,Z2151⟩,⟨Z3373,(R Z7664 u111 111),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z586 68),(R Z4719 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5555 u120 120),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R (R Z2425 u15 15) u48 48),Z6719,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3635⟩,⟨⟨Z859,(R (R (R Z5017 u15 15) u106 106) u120 120),Z859,Z859⟩,⟨(R Z1764 u106 106),(R Z5763 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2745 117),Z7017,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z941,(R Z5056 u15 15),Z941,Z941⟩,⟨Z1817,Z5816,Z1817,Z1817⟩,⟨(R u117 Z2787 117),Z7112,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z193 1),Z4296,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u23 Z1152 23),Z5318,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2003,(R Z6158 u111 111),Z2003,Z2003⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7439,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4558 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1368,(R Z5450 u120 120),Z1368,Z1368⟩,⟨Z2230,(R Z6478 u110 110),Z2230,Z2230⟩,⟨Z3441,(R Z7711 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z635 78),(R Z4943 u15 15),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u23 Z1571 23),Z5658,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2560,(R Z6853 u111 111),Z2560,Z2560⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4082 u15 15) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 (R u4 Z986 4) 52),Z5097,(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u68 Z1859 68),(R Z5865 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2846 117),(R (R Z7169 u64 64) u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4338,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R (R Z1231 u87 87) u120 120),Z5339,(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2046,Z6242,Z2046,Z2046⟩,⟨Z3237,Z7501,Z3237,Z3237⟩⟩,⟨⟨Z517,Z4626,Z517,Z517⟩,⟨(R u32 Z1395 32),Z5497,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2295,(R Z6531 u64 64),Z2295,Z2295⟩,⟨Z3505,(R Z7788 u111 111),Z3505,Z3505⟩⟩,⟨⟨Z732,(R Z4967 u15 15),Z732,Z732⟩,⟨(R u32 Z1614 32),(R Z5698 u120 120),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2665,(R Z6931 u64 64),Z2665,Z2665⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4126,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 (R u23 Z1039 23) 53),Z5132,(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨(R u117 Z1917 117),(R Z6018 u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2942 121),Z7243,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z334,Z4390,Z334,Z334⟩,⟨(R u121 Z1271 121),(R Z5376 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2102 57),(R Z6334 u110 110),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3331,Z7634,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z555 4),Z4688,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u30 Z1450 30),Z5536,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2356,(R Z6658 u110 110),Z2356,Z2356⟩,⟨Z3591,(R Z7824 u111 111),Z3591,Z3591⟩⟩,⟨⟨(R u78 Z786 78),(R Z5001 u15 15),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1729,(R Z5739 u120 120),Z1729,Z1729⟩,⟨(R u53 Z2731 53),Z6985,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4176 u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1121,Z5167,Z1121,Z1121⟩,⟨Z1966,(R Z6086 u110 110),Z1966,Z1966⟩,⟨(R u57 Z3014 57),(R Z7350 u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4498 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1329,(R Z5408 u120 120),Z1329,Z1329⟩,⟨(R Z2160 u58 58),Z6422,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3380,(R Z7674 u110 110),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z592 68),(R Z4906 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u30 Z1507 30),Z5561,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u112 Z2499 112),(R Z6761 u111 111),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3642⟩,⟨⟨Z887,(R Z5023 u15 15),Z887,Z887⟩,⟨Z1777,(R (R Z5775 u106 106) u120 120),Z1777,Z1777⟩,⟨(R u117 Z2751 117),(R Z7023 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,Z5077,Z958,Z958⟩,⟨(R u4 Z1827 4),(R Z5828 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2807 53),Z7123,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4300 u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1182,(R Z5323 u120 120),Z1182,Z1182⟩,⟨Z2010,Z6178,Z2010,Z2010⟩,⟨Z3158,(R Z7457 u110 110),Z3158,Z3158⟩⟩,⟨⟨Z440,(R Z4568 u106 106),Z440,Z440⟩,⟨Z1374,Z5462,Z1374,Z1374⟩,⟨(R Z2238 u111 111),(R Z6491 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3469,(R Z7720 u111 111),Z3469,Z3469⟩⟩,⟨⟨Z641,(R (R Z4948 u15 15) u120 120),Z641,Z641⟩,⟨Z1598,(R (R Z5668 u106 106) u120 120),Z1598,Z1598⟩,⟨(R Z2608 u116 116),(R Z6862 u64 64),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4091 u15 15),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R Z5105 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),Z5962,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2921 57),Z7191,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z274 78),Z4352,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1235,Z5355,Z1235,Z1235⟩,⟨(R u112 Z2058 112),Z6266,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3258 u111 111),(R Z7511 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z531,(R Z4634 u120 120),Z531,Z531⟩,⟨(R u60 (R u32 Z1407 32) 60),Z5508,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2310,(R Z6585 u110 110),Z2310,Z2310⟩,⟨Z3540,(R (R Z7795 u64 64) u111 111),Z3540,Z3540⟩⟩,⟨⟨Z737,(R Z4974 u15 15),Z737,Z737⟩,⟨(R u32 Z1623 32),(R Z5708 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u60 (R u52 Z2674 52) 60),(R Z6943 u111 111),(R u60 (R u52 Z2674 52) 60),(R u60 (R u52 Z2674 52) 60)⟩,Z3753⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4134,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),Z5137,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1935,Z6034,Z1935,Z1935⟩,⟨(R u121 Z2977 121),(R Z7262 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4406 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),Z5385,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z6357,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3341,(R Z7640 u111 111),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z563 4),Z4701,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1473,(R Z5542 u106 106),Z1473,Z1473⟩,⟨(R (R Z2372 u14 14) u48 48),(R Z6678 u111 111),(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3613,(R (R Z7831 u64 64) u111 111),Z3613,Z3613⟩⟩,⟨⟨Z811,(R Z5006 u15 15),Z811,Z811⟩,⟨Z1738,(R Z5748 u120 120),Z1738,Z1738⟩,⟨(R u53 Z2736 53),(R Z7005 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4188,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1126 u94 94),Z5178,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1974 u110 110),Z6102,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z3038 121),(R (R Z7394 u64 64) u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4508,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1337 u94 94),Z5417,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2194,(R Z6438 u111 111),Z2194,Z2194⟩,⟨Z3386,(R Z7681 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4912 u15 15),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z5572,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),Z6800,(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,Z3651⟩,⟨⟨Z899,(R Z5031 u15 15),Z899,Z899⟩,⟨Z1788,(R Z5781 u106 106),Z1788,Z1788⟩,⟨(R u53 Z2755 53),(R Z7030 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3959 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z968 u87 87),Z5082,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u52 (R u4 Z1834 4) 52),Z5837,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u53 Z2817 53),(R Z7141 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4310,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u23 Z1189 23),Z5329,(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨(R Z2025 u111 111),Z6206,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R Z3207 u94 94) u110 110),Z7468,(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4584 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1381,(R Z5471 u106 106),Z1381,Z1381⟩,⟨Z2242,Z6502,Z2242,Z2242⟩,⟨Z3475,(R Z7726 u64 64),Z3475,Z3475⟩⟩,⟨⟨(R u78 Z683 78),(R Z4954 u15 15),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5676 u120 120),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2613,(R (R Z6880 u64 64) u110 110),Z2613,Z2613⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4107 u15 15) u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),Z5110,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),Z5978,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u57 Z2929 57) u58 58),Z7220,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R Z303 u15 15),Z4374,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1250 57),Z5361,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u112 Z2071 112),Z6294,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3263 u111 111),Z7567,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z541,Z4648,Z541,Z541⟩,⟨Z1423,Z5524,Z1423,Z1423⟩,⟨Z2321,(R Z6614 u110 110),Z2321,Z2321⟩,⟨Z3560,(R Z7807 u64 64),Z3560,Z3560⟩⟩,⟨⟨Z745,(R Z4991 u15 15),Z745,Z745⟩,⟨(R u65 Z1689 65),(R Z5715 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u60 (R u52 Z2683 52) 60),Z6964,(R u60 (R u52 Z2683 52) 60),(R u60 (R u52 Z2683 52) 60)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4144,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u30 Z1087 30),(R Z5151 u106 106),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1942,Z6050,Z1942,Z1942⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z7275 u111 111),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u4 Z351 4),Z4416,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1291,Z5392,Z1291,Z1291⟩,⟨Z2138,Z6377,Z2138,Z2138⟩,⟨Z3355,(R Z7659 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z577 68),(R Z4713 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1496 u94 94),(R Z5549 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2415,(R (R Z6697 u64 64) u110 110),Z2415,Z2415⟩,⟨Z3619,(R (R Z7841 u64 64) u111 111),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5012 u15 15) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u106 106),(R Z5756 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2740 117),Z7010,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4268,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u23 Z1132 23),(R Z5183 u120 120),(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨Z1981,Z6118,Z1981,Z1981⟩,⟨(R u60 (R u52 Z3060 52) 60),Z7425,(R u60 (R u52 Z3060 52) 60),(R u60 (R u52 Z3060 52) 60)⟩⟩,⟨⟨(R u1 Z395 1),Z4520,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1341,Z5425,Z1341,Z1341⟩,⟨Z2210,Z6451,Z2210,Z2210⟩,⟨Z3417,Z7697,Z3417,Z3417⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4917 u15 15) u120 120),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u32 (R u23 Z1555 23) 32),(R Z5577 u120 120),(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6821,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3682⟩,⟨⟨Z911,(R Z5042 u15 15),Z911,Z911⟩,⟨Z1802,(R Z5792 u120 120),Z1802,Z1802⟩,⟨(R u53 Z2759 53),Z7038,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u23 Z922 23),(R Z5049 u15 15),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨Z1814,Z5809,Z1814,Z1814⟩,⟨(R u117 Z2784 117),(R Z7078 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4289,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u23 Z1143 23),Z5313,(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨Z1998,Z6146,Z1998,Z1998⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7433 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4548,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1364,Z5443,Z1364,Z1364⟩,⟨Z2223,Z6470,Z2223,Z2223⟩,⟨Z3427,Z7707,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z632 78),(R Z4940 u15 15),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u23 Z1564 23),(R Z5653 u106 106),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6838 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4073 u15 15),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),Z5090,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),(R Z5859 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z7155 u111 111),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4324,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1202 32),Z5335,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2030,(R Z6224 u111 111),Z2030,Z2030⟩,⟨(R Z3233 u64 64),(R (R Z7485 u64 64) u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z493,(R Z4607 u120 120),Z493,Z493⟩,⟨Z1391,Z5486,Z1391,Z1391⟩,⟨(R u112 Z2273 112),(R Z6519 u110 110),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3495,(R Z7781 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R (R Z4962 u15 15) u120 120),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5693,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R Z2660 u116 116),Z6911,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4116 u15 15),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5128 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1911 117),Z6006,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2936 121),(R Z7237 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4384 u106 106),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u121 Z1265 121),(R Z5369 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2091 57),Z6322,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3319,(R Z7615 u111 111),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z548 4),Z4685,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5531,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2347 u111 111),(R Z6638 u110 110),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3575,(R Z7819 u110 110),Z3575,Z3575⟩⟩,⟨⟨(R Z756 u111 111),(R Z4997 u15 15),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u65 Z1703 65),(R Z5728 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2725 53),Z6976,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4168,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1108,(R Z5161 u120 120),Z1108,Z1108⟩,⟨Z1954,Z6077,Z1954,Z1954⟩,⟨(R u57 Z3011 57),(R (R Z7291 u64 64) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4484,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1316,(R Z5404 u120 120),Z1316,Z1316⟩,⟨Z2154,(R Z6390 u111 111),Z2154,Z2154⟩,⟨Z3375,(R Z7666 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z587 68),(R Z4720 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5557,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6725,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3637⟩,⟨⟨Z864,(R (R Z5019 u15 15) u106 106),Z864,Z864⟩,⟨Z1765,(R (R Z5764 u106 106) u120 120),Z1765,Z1765⟩,⟨(R u117 Z2747 117),(R Z7018 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z945,Z5073,Z945,Z945⟩,⟨Z1818,Z5823,Z1818,Z1818⟩,⟨(R u117 Z2788 117),(R Z7117 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4297 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u23 Z1153 23),Z5319,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2004,(R Z6166 u64 64),Z2004,Z2004⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7441 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4560 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1370,Z5452,Z1370,Z1370⟩,⟨Z2235,(R Z6482 u111 111),Z2235,Z2235⟩,⟨Z3443,Z7712,Z3443,Z3443⟩⟩,⟨⟨Z637,(R Z4944 u15 15),Z637,Z637⟩,⟨Z1591,(R Z5663 u106 106),Z1591,Z1591⟩,⟨(R u52 Z2576 52),(R Z6855 u64 64),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4084 u15 15) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R Z5098 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),(R Z5871 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u52 Z2878 52),(R (R Z7171 u64 64) u111 111),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u78 Z263 78),Z4340,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),Z5352,(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨(R Z2052 u48 48),Z6246,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3244,Z7504,Z3244,Z3244⟩⟩,⟨⟨(R Z519 u15 15),Z4628,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u60 Z1398 60),Z5501,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2297,Z6570,Z2297,Z2297⟩,⟨Z3536,(R Z7790 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z733,(R Z4968 u15 15),Z733,Z733⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5703 u120 120),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R u52 Z2667 52),Z6934,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3743⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4128,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1041 53),Z5133,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1919,(R Z6025 u64 64),Z1919,Z1919⟩,⟨(R u121 Z2943 121),(R Z7245 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4392,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1274 121),(R (R Z5378 u106 106) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2121 121),(R Z6338 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3335,Z7637,Z3335,Z3335⟩⟩,⟨⟨(R u4 Z557 4),Z4692,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u30 Z1453 30),Z5537,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2365,(R Z6662 u111 111),Z2365,Z2365⟩,⟨Z3593,(R Z7826 u64 64),Z3593,Z3593⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R (R Z5002 u15 15) u106 106),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1734,Z5741,Z1734,Z1734⟩,⟨(R u53 Z2732 53),Z6986,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4181,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1123 u94 94),(R Z5168 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1971 u110 110),(R Z6090 u111 111),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3015 57),(R Z7352 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4499 u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1330,Z5410,Z1330,Z1330⟩,⟨(R Z2161 u58 58),Z6425,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3382,(R Z7675 u111 111),Z3382,Z3382⟩⟩,⟨⟨Z599,(R Z4907 u15 15),Z599,Z599⟩,⟨(R u30 Z1509 30),(R Z5562 u120 120),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u112 Z2500 112),Z6781,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3644⟩,⟨⟨Z888,(R (R Z5025 u15 15) u120 120),Z888,Z888⟩,⟨Z1779,(R Z5777 u106 106),Z1779,Z1779⟩,⟨(R u117 Z2752 117),(R Z7024 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u87 87),(R Z5078 u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u52 (R u4 Z1828 4) 52),Z5830,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u53 Z2808 53),(R Z7124 u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4305,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 (R u23 Z1184 23) 32),Z5325,(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z2016,Z6182,Z2016,Z2016⟩,⟨(R (R Z3179 u58 58) u64 64),(R Z7460 u64 64),(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4572 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1375,(R Z5465 u106 106),Z1375,Z1375⟩,⟨Z2239,(R Z6492 u64 64),Z2239,Z2239⟩,⟨Z3470,(R Z7722 u64 64),Z3470,Z3470⟩⟩,⟨⟨Z651,(R Z4950 u15 15),Z651,Z651⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5670 u106 106),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R Z2609 u116 116),(R Z6871 u111 111),(R Z2609 u116 116),(R Z2609 u116 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4092 u15 15),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),Z5106,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1881 53),Z5966,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u57 Z2926 57),Z7196,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z277,(R Z4355 u120 120),Z277,Z277⟩,⟨(R u57 Z1239 57),Z5357,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2061 112),Z6270,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3259,Z7533,Z3259,Z3259⟩⟩,⟨⟨Z532,(R Z4635 u120 120),Z532,Z532⟩,⟨(R u60 (R u32 Z1412 32) 60),Z5521,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨Z2316,Z6602,Z2316,Z2316⟩,⟨Z3543,Z7797,Z3543,Z3543⟩⟩,⟨⟨Z739,(R (R Z4975 u15 15) u120 120),Z739,Z739⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5709 u106 106),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u60 (R u52 Z2677 52) 60),(R Z6945 u64 64),(R u60 (R u52 Z2677 52) 60),(R u60 (R u52 Z2677 52) 60)⟩,Z3754⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4135,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1067 117),Z5142,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z6038,Z1937,Z1937⟩,⟨(R u121 Z2979 121),(R Z7264 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4407 u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R Z5386 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z6366,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,(R Z7642 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z564 4),Z4702,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1485,(R Z5543 u106 106),Z1485,Z1485⟩,⟨(R (R Z2374 u14 14) u48 48),(R Z6686 u64 64),(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3615,(R Z7834 u111 111),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5008 u15 15) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,(R Z5749 u120 120),Z1741,Z1741⟩,⟨(R u117 Z2737 117),(R Z7006 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4258,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1127 u94 94),(R Z5179 u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1975 u110 110),Z6106,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3039 121),Z7411,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z387,Z4512,Z387,Z387⟩,⟨Z1338,Z5419,Z1338,Z1338⟩,⟨Z2196,(R Z6446 u64 64),Z2196,Z2196⟩,⟨Z3412,(R (R Z7682 u110 110) u111 111),Z3412,Z3412⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4913 u15 15),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u30 Z1518 30),(R Z5573 u120 120),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u112 (R (R Z2504 u110 110) u111 111) 112),(R Z6805 u64 64),(R u112 (R (R Z2504 u110 110) u111 111) 112),(R u112 (R (R Z2504 u110 110) u111 111) 112)⟩,Z3671⟩,⟨⟨Z901,(R (R Z5032 u15 15) u120 120),Z901,Z901⟩,⟨Z1789,(R (R Z5784 u106 106) u120 120),Z1789,Z1789⟩,⟨(R u53 Z2756 53),(R (R Z7031 u110 110) u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4049 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z969 u87 87),Z5083,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u4 Z1836 4),(R Z5853 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2818 53),(R Z7142 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4312,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R Z5330 u106 106),(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨Z2026,Z6210,Z2026,Z2026⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7471 u111 111),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4586 u106 106),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1384,(R Z5472 u106 106),Z1384,Z1384⟩,⟨(R u60 Z2245 60),Z6506,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3488,(R (R Z7729 u64 64) u110 110),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z689 78),(R Z4955 u15 15),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1604 u87 87) u96 96),Z5678,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u52 Z2623 52),(R (R Z6882 u64 64) u111 111),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4108 u15 15) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5111 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),Z5982,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2930 121),(R Z7224 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z316,Z4376,Z316,Z316⟩,⟨(R u57 Z1251 57),Z5362,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2079 u120 120),Z6298,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u112 Z3293 112),(R Z7577 u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z543,Z4674,Z543,Z543⟩,⟨(R Z1441 u96 96),Z5526,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6618 u111 111),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3563,(R (R Z7812 u110 110) u111 111),Z3563,Z3563⟩⟩,⟨⟨Z748,(R (R Z4992 u15 15) u106 106),Z748,Z748⟩,⟨(R u65 Z1692 65),Z5719,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u60 (R u52 Z2684 52) 60),Z6965,(R u60 (R u52 Z2684 52) 60),(R u60 (R u52 Z2684 52) 60)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4156,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1088,(R (R Z5153 u106 106) u120 120),Z1088,Z1088⟩,⟨Z1945,Z6054,Z1945,Z1945⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z7280 u111 111),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u4 Z352 4),Z4420,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u30 Z1300 30),(R Z5393 u120 120),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2143,Z6378,Z2143,Z2143⟩,⟨Z3357,Z7661,Z3357,Z3357⟩⟩,⟨⟨(R u68 Z580 68),(R Z4714 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1497 u94 94),(R Z5550 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2418,(R (R Z6698 u64 64) u110 110),Z2418,Z2418⟩,⟨Z3620,(R (R Z7845 u64 64) u110 110),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5013 u15 15) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,(R Z5759 u106 106),Z1761,Z1761⟩,⟨(R u117 Z2741 117),(R Z7013 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4275 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u23 Z1134 23),Z5185,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z1982,Z6122,Z1982,Z1982⟩,⟨(R u60 (R u52 Z3061 52) 60),Z7428,(R u60 (R u52 Z3061 52) 60),(R u60 (R u52 Z3061 52) 60)⟩⟩,⟨⟨(R u1 Z398 1),Z4524,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1349,Z5426,Z1349,Z1349⟩,⟨Z2212,Z6457,Z2212,Z2212⟩,⟨Z3420,Z7699,Z3420,Z3420⟩⟩,⟨⟨(R u78 Z627 78),(R Z4919 u15 15),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1557 32),Z5579,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6823,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3683⟩,⟨⟨Z913,(R (R Z5043 u15 15) u120 120),Z913,Z913⟩,⟨Z1803,Z5794,Z1803,Z1803⟩,⟨(R u53 Z2760 53),Z7042,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29128 ok29128)
