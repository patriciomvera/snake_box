import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s27802 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 113258623778862) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174686377) (lf 1008919572671741998) (lf 16174686377) (lf 16174686377)) (node (lf 712787) (lf 124805308432416) (lf 712787) (lf 712787)) (node (lf 2007251) (lf 990883187553255446) (lf 2007251) (lf 2007251))) (node (node (lf 5167521805) (lf 1144026464464650316) (lf 5167521805) (lf 5167521805)) (node (lf 12684976283) (lf 8486511179185817124916) (lf 12684976283) (lf 12684976283)) (node (lf 1117012018962432152) (lf 6493920523659648335884) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 208915598835820) (lf 999903581618815008) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 117657945956486) (lf 1080987064797626464) (lf 117657945956486) (lf 117657945956486)) (node (lf 118211393167559) (lf 9371972923417646891086) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003074083391570215076) (lf 693636815516778510) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473719) (lf 7674728336952530599984) (lf 3473719) (lf 3473719))) (node (node (lf 1026919682161262724) (lf 1008918473160097836) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8117504253868195217548) (lf 9372026976508780085344) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859755) (lf 936833394821169172) (lf 1859755) (lf 1859755)) (lf 3506539))) (node (node (node (lf 106501) (lf 138547391594542) (lf 106501) (lf 106501)) (node (lf 33538661720085) (lf 1144031961552699438) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106488855) (lf 1044959918857977888) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 990910675344359446) (lf 8389566517) (lf 8389566517))) (node (node (lf 1140973581) (lf 1144027563506122757) (lf 1140973581) (lf 1140973581)) (node (lf 16980091061) (lf 9372026952319524274228) (lf 16980091061) (lf 16980091061)) (node (lf 140202833862863) (lf 120956614967308) (lf 140202833862863) (lf 140202833862863)) (node (lf 210015244632126) (lf 96768029491236) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 14563877015) (lf 1144039658604183652) (lf 14563877015) (lf 14563877015)) (node (lf 7047028805) (lf 1026943867054456916) (lf 7047028805) (lf 7047028805)) (node (lf 9076870067985174806694) (lf 999887087736193038) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490125) (lf 104466221613116) (lf 3490125) (lf 3490125))) (node (node (lf 7046766631) (lf 131948912214060) (lf 7046766631) (lf 7046766631)) (node (lf 122609573945487) (lf 9372063008604333998182) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175177933) (lf 6936723450620822208532) (lf 16175177933) (lf 16175177933)) (lf 3424633))) (node (node (node (lf 139269) (lf 1035926879268028468) (lf 139269) (lf 139269)) (node (lf 9002857885867424759956) (lf 1144046255204073518) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631447) (lf 1044959919931719728) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800679) (lf 122056797798436) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 126450682986503) (lf 14026940557) (lf 14026940557)) (node (lf 12416589985) (lf 8412679180088710447180) (lf 12416589985) (lf 12416589985)) (node (lf 123710025212065) (lf 7674593209172499939340) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260681) (lf 7010555472807673069606) (lf 3260681) (lf 3260681))) (node (node (lf 156134677839884) (lf 1144046255808168048) (lf 156134677839884) (lf 156134677839884)) (node (lf 630859) (lf 1135039055815114836) (lf 630859) (lf 630859)) (node (lf 136904835915977) (lf 96766553096206) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490135) (lf 122060556189758) (lf 3490135) (lf 3490135))) (node (node (lf 15637881001) (lf 1035953265466703916) (lf 15637881001) (lf 15637881001)) (node (lf 53331750412305) (lf 1022435872064864268) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114734831) (lf 990896381558767636) (lf 17114734831) (lf 17114734831)) (lf 3473791))) (node (node (node (lf 1384601) (lf 112155823800327) (lf 1384601) (lf 1384601)) (node (lf 1515577) (lf 9150512901047276126260) (lf 1515577) (lf 1515577)) (node (lf 66526426865689) (lf 15235334214) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872496543863466164312) (lf 1802394) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1220629) (lf 1026938369496236037) (lf 1220629) (lf 1220629)) (node (lf 55531042054213) (lf 9298276018015710412876) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892579) (lf 8560172032700990390284) (lf 1892579) (lf 1892579)) (node (lf 3440941) (lf 999907980068044838) (lf 3440941) (lf 3440941))) (node (node (lf 2617548835) (lf 136347495284780) (lf 2617548835) (lf 2617548835)) (node (lf 100344827885064449117683724) (lf 9150621006130030886998) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893027) (lf 114358739402766) (lf 893027) (lf 893027)) (node (lf 3375461) (lf 14765572166) (lf 3375461) (lf 3375461))) (node (node (lf 90673421238059478307602444) (lf 1008905279020367918) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 132505178579145) (lf 1022420479438716948) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057660081) (lf 14765162516) (lf 132507057660081) (lf 132507057660081)) (lf 123154362794028)))) (node (node (node (node (lf 1597573) (lf 117656670355502) (lf 1597573) (lf 1597573)) (node (lf 434227) (lf 117653516222510) (lf 434227) (lf 434227)) (node (lf 117661905731730) (lf 124807858569286) (lf 117661905731730) (lf 117661905731730)) (node (lf 2023603) (lf 96767089967126) (lf 2023603) (lf 2023603))) (node (node (lf 918813498284261508) (lf 113255335444487) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 104466222563482) (lf 9371954894725486215220) (lf 104466222563482) (lf 104466222563482)) (node (lf 2834514) (lf 990873291277369356) (lf 2834514) (lf 2834514)) (node (lf 1711436585663037500) (lf 122060555943968) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 2214797335) (lf 1035953267547095140) (lf 2214797335) (lf 2214797335)) (node (lf 127008023109831) (lf 9150666037728258162766) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 999881590177972238) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3350935) (lf 14765391920) (lf 3350935) (lf 3350935))) (node (node (lf 56628003282983) (lf 1117004865827602476) (lf 56628003282983) (lf 56628003282983)) (node (lf 8707854109071898083468) (lf 9298194966416557129828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194661) (lf 10335977492) (lf 7584194661) (lf 7584194661)) (lf 3408241))) (node (node (node (lf 1155205) (lf 918833288956182580) (lf 1155205) (lf 1155205)) (node (lf 93091568007182266614972436) (lf 1135030259721961518) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104419557713690646) (lf 1022421580024102948) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980582645) (lf 14899396630) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214731789) (lf 117653516222469) (lf 2214731789) (lf 2214731789)) (node (lf 1040447) (lf 7896134317226884448332) (lf 1040447) (lf 1040447)) (node (lf 139653010940118) (lf 990879888347234316) (lf 139653010940118) (lf 139653010940118)) (node (lf 140204243271870) (lf 7010609514903689986084) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12416458905) (lf 1117019160351539302) (lf 12416458905) (lf 12416458905)) (node (lf 13490512069) (lf 1135030259721961556) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642343) (lf 999889286759481358) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211601) (lf 108864268189756) (lf 3211601) (lf 3211601))) (node (node (lf 3825606697) (lf 1008923970718318636) (lf 3825606697) (lf 3825606697)) (node (lf 122609439662223) (lf 9372081028500401651824) (lf 122609439662223) (lf 122609439662223)) (node (lf 1957999) (lf 7674638249566820237332) (lf 1957999) (lf 1957999)) (lf 3219847))) (node (node (node (lf 1106053) (lf 1116991671687872517) (lf 1106053) (lf 1106053)) (node (lf 4228325427) (lf 7600977391653600460852) (lf 4228325427) (lf 4228325427)) (node (lf 9076798002144061571270) (lf 1022435875017654328) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974951) (lf 120958628347960) (lf 974951) (lf 974951))) (node (node (lf 7674638256168252850316) (lf 131948912214023) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 104466222547104) (lf 9298122895628379537484) (lf 104466222547104) (lf 104466222547104)) (node (lf 123709890961617) (lf 7674638245168773726220) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162383) (lf 7231952430489609371686) (lf 3162383) (lf 3162383))) (node (node (lf 4228128783) (lf 1144050653720461432) (lf 4228128783) (lf 4228128783)) (node (lf 614467) (lf 1144052852273938516) (lf 614467) (lf 614467)) (node (lf 132506789388457) (lf 990895281644470286) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359067) (lf 7674737355146901635140) (lf 3359067) (lf 3359067))) (node (node (lf 1400995) (lf 1144039658134208556) (lf 1400995) (lf 1400995)) (node (lf 62128917192721) (lf 15234859020) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718415) (lf 990899680093700116) (lf 17114718415) (lf 17114718415)) (lf 138547525812229))) (node (node (node (lf 1006739467) (lf 1026932874152804428) (lf 1006739467) (lf 1006739467)) (node (lf 66524279119897) (lf 1008905279020630068) (lf 66524279119897) (lf 66524279119897)) (node (lf 103972048137830297584074776) (lf 124809469689944) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905775456473) (lf 999889287967440928) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 810731505810817156) (lf 1035945571099918422) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 125907840344261) (lf 1008919572671791182) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139018789) (lf 122060555780108) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408175) (lf 14899527718) (lf 3408175) (lf 3408175))) (node (node (lf 12013838499) (lf 927840484519739436) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301387) (lf 9298239994716249522262) (lf 121510062301387) (lf 121510062301387)) (node (lf 909387) (lf 14765113358) (lf 909387) (lf 909387)) (node (lf 3506533) (lf 999917878491414608) (lf 3506533) (lf 3506533))) (node (node (lf 26941189316623) (lf 1135006070465789998) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353681) (lf 120956211978260) (lf 132506252353681) (lf 132506252353681)) (node (lf 8892402629997261095088) (lf 747682210605482006) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 131950321729580)))) (node (node (node (node (lf 1597575) (lf 126450682675205) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 136347495596078) (lf 1466531) (lf 1466531)) (node (lf 12544308436063486623812) (lf 127558583795816) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1108019663920054450) (lf 103364159832086) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5301985295) (lf 1026933971449659397) (lf 5301985295) (lf 5301985295)) (node (lf 1548349) (lf 9298185932829023305780) (lf 1548349) (lf 1548349)) (node (lf 138553499295948) (lf 6936651388628737638412) (lf 138553499295948) (lf 138553499295948)) (node (lf 139104597409980) (lf 6789149506826970382372) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 3825410069) (lf 1080989262411497479) (lf 3825410069) (lf 3825410069)) (node (lf 8486466157489772093574) (lf 9372062995410194464846) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805324288199) (lf 120956614983694) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342661) (lf 990896383974686776) (lf 3342661) (lf 3342661))) (node (node (lf 1035920284480454790) (lf 1026933971449659436) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12322920481182758551622) (lf 9372026978707803340900) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389501029) (lf 990879888884105236) (lf 8389501029) (lf 8389501029)) (lf 3359091))) (node (node (node (lf 122887) (lf 98964972666932) (lf 122887) (lf 122887)) (node (lf 103915996995749) (lf 1117018059967332398) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748119) (lf 1022420480646676518) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549813) (lf 846764701211131936) (lf 16980549813) (lf 16980549813))) (node (node (lf 5436088337) (lf 123154228576340) (lf 5436088337) (lf 5436088337)) (node (lf 12819341489) (lf 1008918473160163404) (lf 12819341489) (lf 12819341489)) (node (lf 1843297) (lf 6789140486433576091660) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 104464611000356) (lf 3162371) (lf 3162371))) (node (node (lf 10403070090) (lf 1144040758115811430) (lf 10403070090) (lf 10403070090)) (node (lf 14027399365) (lf 1117018059967332436) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738601) (lf 7010510423617259749390) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391829) (lf 122060556173372) (lf 3391829) (lf 3391829))) (node (node (lf 11879653543) (lf 1117010363385823276) (lf 11879653543) (lf 11879653543)) (node (lf 8781587041621250719886) (lf 1022399588180606988) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584210991) (lf 101165002326036) (lf 7584210991) (lf 7584210991)) (lf 3441021))) (node (node (node (lf 1646727) (lf 1135006071070359604) (lf 1646727) (lf 1646727)) (node (lf 4228325399) (lf 8412634130898297126964) (lf 4228325399) (lf 4228325399)) (node (lf 9076798002144061472918) (lf 120958896332860) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130775) (lf 122058408411196) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 138546787287045) (lf 12013707411) (lf 12013707411)) (node (lf 5570601027) (lf 8486529206778466173004) (lf 5570601027) (lf 5570601027)) (node (lf 1013431976714764496) (lf 990893082486964236) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522845) (lf 7010609516003201613862) (lf 3522845) (lf 3522845))) (node (node (lf 157234323701774) (lf 98959536537644) (lf 157234323701774) (lf 157234323701774)) (node (lf 13758980235) (lf 9298167937122211463254) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803241) (lf 990896381156114446) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490139) (lf 999913479639531588) (lf 3490139) (lf 3490139))) (node (node (lf 26941055082509) (lf 1117024657037197356) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573325) (lf 936826794463068174) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510992464) (lf 990900779605344276) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 112155286667269))) (node (node (node (lf 13624254603) (lf 1080976068271767557) (lf 13624254603) (lf 13624254603)) (node (lf 16711622837) (lf 1116991671688134708) (lf 16711622837) (lf 16711622837)) (node (lf 123709622509721) (lf 127558584352872) (lf 123709622509721) (lf 123709622509721)) (node (lf 136904835801273) (lf 96767761055776) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 98966248267908) (lf 1117010363385823237) (lf 98966248267908) (lf 98966248267908)) (node (lf 1026932878448541828) (lf 1135020364117213262) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076771388835266596) (lf 5903624714399380570126) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522863) (lf 101166881374256) (lf 3522863) (lf 3522863))) (node (node (lf 55528894341157) (lf 1026919677798285356) (lf 55528894341157) (lf 55528894341157)) (node (lf 121510062301381) (lf 9372081014206750490710) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958125) (lf 6124994653782087483412) (lf 1958125) (lf 1958125)) (node (lf 3424615) (lf 122060556402776) (lf 3424615) (lf 3424615))) (node (node (lf 91277957943850287122169870) (lf 963882476215304238) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8855446076609906966672) (lf 15234924564) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974965) (lf 7969714098252183502870) (lf 974965) (lf 974965)) (lf 138547391594540)))) (node (node (node (node (lf 1335443) (lf 131948911902727) (lf 1335443) (lf 1335443)) (node (lf 29140480991253) (lf 1035945568885194798) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308434414017740820) (lf 1022420480244023328) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131093) (lf 990900779739562006) (lf 8121131093) (lf 8121131093))) (node (node (lf 927820697673220230) (lf 1080977169192976462) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8389107757) (lf 9298194940028278063156) (lf 8389107757) (lf 8389107757)) (node (lf 16913244364) (lf 828747003227209740) (lf 16913244364) (lf 16913244364)) (node (lf 2089087) (lf 91270471270436) (lf 2089087) (lf 2089087))) (node (node (lf 5973155865) (lf 1117018059967332359) (lf 5973155865) (lf 5973155865)) (node (lf 5973286983) (lf 1080981565829988436) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394310) (lf 6936696425724523053070) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342663) (lf 14765457464) (lf 3342663) (lf 3342663))) (node (node (lf 1384489) (lf 1144027563506122796) (lf 1384489) (lf 1384489)) (node (lf 12322920480632667160590) (lf 9150666050922397696102) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389500973) (lf 7231862348601457147924) (lf 8389500973) (lf 8389500973)) (lf 3506547))) (node (node (node (lf 1171591) (lf 1026919677798285317) (lf 1171591) (lf 1171591)) (node (lf 134702591025317) (lf 1117019159478976558) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 1044959919260631078) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523817079) (lf 120957017735200) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456911) (lf 125353251864660) (lf 11879456911) (lf 11879456911)) (node (lf 12819243169) (lf 1117004865827668044) (lf 12819243169) (lf 12819243169)) (node (lf 193520556769312) (lf 999889286625263628) (lf 193520556769312) (lf 193520556769312)) (node (lf 3547567) (lf 14765293604) (lf 3547567) (lf 3547567))) (node (node (lf 4093812749) (lf 1135039056419192944) (lf 4093812749) (lf 4093812749)) (node (lf 15638077641) (lf 1117019159478976596) (lf 15638077641) (lf 15638077641)) (node (lf 136904835916005) (lf 91268994875406) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539285) (lf 114361960628286) (lf 3539285) (lf 3539285))) (node (node (lf 12416524453) (lf 1080987063388209196) (lf 12416524453) (lf 12416524453)) (node (lf 1712209) (lf 1022418279878557708) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 999902481301864468) (lf 8523735119) (lf 8523735119)) (lf 3359103))) (node (node (node (lf 1646725) (lf 927853682350473292) (lf 1646725) (lf 1646725)) (node (lf 4228177943) (lf 9371864822732938641460) (lf 4228177943) (lf 4228177943)) (node (lf 66526426882133) (lf 15235268670) (lf 66526426882133) (lf 66526426882133)) (node (lf 1144050661371723990) (lf 122059750588496) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14161207443) (lf 139646903238740) (lf 14161207443) (lf 14161207443)) (node (lf 13624729795) (lf 8855473095452583051340) (lf 13624729795) (lf 13624729795)) (node (lf 1013430876934635680) (lf 103363488743436) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3227941) (lf 7231979452087373643814) (lf 3227941) (lf 3227941))) (node (node (lf 794657) (lf 117653515911212) (lf 794657) (lf 794657)) (node (lf 44535388872717) (lf 9150611998930776129622) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150634525732254580904) (lf 7674728318260832927758) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408225) (lf 8560226107782356140102) (lf 3408225) (lf 3408225))) (node (node (lf 90673421238059478307651620) (lf 1144050653250650156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132505178595529) (lf 1022405086275698708) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074417) (lf 999913476418306068) (lf 132507192074417) (lf 132507192074417)) (lf 113258623778860))) (node (node (node (lf 11476885643) (lf 1135019264605519877) (lf 11476885643) (lf 11476885643)) (node (lf 1116994424494424216) (lf 9150548929844295155764) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930329) (lf 5903597691702104670220) (lf 136904298930329) (lf 136904298930329)) (node (lf 9187586568371679461560) (lf 990895282852429856) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 712727) (lf 1135024762768031830) (lf 712727) (lf 712727)) (node (lf 56630151012419) (lf 9150548944137946316878) (lf 56630151012419) (lf 56630151012419)) (node (lf 9003074085041039229124) (lf 990873291411587086) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473717) (lf 103365904662576) (lf 3473717) (lf 3473717))) (node (node (lf 125906229469349) (lf 1144013269854748716) (lf 125906229469349) (lf 125906229469349)) (node (lf 121509793800333) (lf 8855473106447699329120) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958115) (lf 720660612706992148) (lf 1958115) (lf 1958115)) (node (lf 3359083) (lf 15571058792) (lf 3359083) (lf 3359083))) (node (node (lf 62125695688721) (lf 1080976068271767598) (lf 62125695688721) (lf 62125695688721)) (node (lf 5839167571) (lf 1022425977131155478) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 6125057705276382412822) (lf 679987) (lf 679987)) (lf 139647037456428))))) (node (node (node (node (node (lf 1138821) (lf 5637521413) (lf 1138821) (lf 1138821)) (node (lf 16174686353) (lf 1080977167783411758) (lf 16174686353) (lf 16174686353)) (node (lf 680003) (lf 124805576867876) (lf 680003) (lf 680003)) (node (lf 2007219) (lf 8560036930209727168534) (lf 2007219) (lf 2007219))) (node (node (lf 5167751181) (lf 1144026464598868044) (lf 5167751181) (lf 5167751181)) (node (lf 12819259547) (lf 8855446060660679245876) (lf 12819259547) (lf 12819259547)) (node (lf 9150593986187843141784) (lf 7010429357724455305228) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1711436585663037500) (lf 104464342564896) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 117657878806662) (lf 1117015861816655968) (lf 117657878806662) (lf 117657878806662)) (node (lf 127008023060679) (lf 9150621001731984375886) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 6124994650483552600078) (lf 1892455) (lf 1892455)) (node (lf 3211577) (lf 990899681972748336) (lf 3211577) (lf 3211577))) (node (node (lf 1026919682362613892) (lf 1026932871938015276) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8707800064226900869260) (lf 9298276029010826690656) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1663147) (lf 972862191840198676) (lf 1663147) (lf 1663147)) (lf 3539307))) (node (node (node (lf 172037) (lf 139646432821253) (lf 172037) (lf 172037)) (node (lf 64324987297813) (lf 1026943867054456878) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104419557713788998) (lf 15235022880) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7852564565) (lf 118757322850326) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214731791) (lf 1144027563976278094) (lf 2214731791) (lf 2214731791)) (node (lf 1564735) (lf 9372062981116543303732) (lf 1564735) (lf 1564735)) (node (lf 140202699579599) (lf 10335911948) (lf 140202699579599) (lf 140202699579599)) (node (lf 1720444884563640382) (lf 6936804524210208047140) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805780629) (lf 1144039658738401380) (lf 10805780629) (lf 10805780629)) (node (lf 5973352521) (lf 1035951066443415636) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 87970459942926) (lf 1908841) (lf 1908841)) (node (lf 3408207) (lf 999906882032795708) (lf 3408207) (lf 3408207))) (node (node (lf 3288670245) (lf 136347495596076) (lf 3288670245) (lf 3288670245)) (node (lf 131405666967695) (lf 9372081023002843512934) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484325) (lf 7010510426915794632724) (lf 16980484325) (lf 16980484325)) (lf 3449251))) (node (node (node (lf 204805) (lf 1080962874132037637) (lf 204805) (lf 204805)) (node (lf 9002839869819446395028) (lf 1135043453861691438) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068487) (lf 15235153968) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800663) (lf 846767999746015270) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879587985) (lf 126452897726548) (lf 11879587985) (lf 11879587985)) (node (lf 855787295642878112) (lf 8486466156383682871372) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123710025179345) (lf 990883186882166796) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293449) (lf 990888686185218086) (lf 3293449) (lf 3293449))) (node (node (lf 1279055281669701644) (lf 1135043453861691397) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 5302214723) (lf 1144046255204073556) (lf 5302214723) (lf 5302214723)) (node (lf 136904835915945) (lf 7010591488410552565774) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178841) (lf 14765506622) (lf 3178841) (lf 3178841))) (node (node (lf 1400875) (lf 1080989262411497516) (lf 1400875) (lf 1400875)) (node (lf 62127843434513) (lf 124809334849548) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194319) (lf 999903580813508628) (lf 16175194319) (lf 16175194319)) (lf 3506559))) (node (node (node (lf 1646745) (lf 963882479369502796) (lf 1646745) (lf 1646745)) (node (lf 3825639465) (lf 9298086853637220974644) (lf 3825639465) (lf 3825639465)) (node (lf 66526963769417) (lf 1022435876628267088) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543863466164280) (lf 1818778) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5704458261) (lf 1026938371710943318) (lf 5704458261) (lf 5704458261)) (node (lf 55531042086981) (lf 9372062994310682837068) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859779) (lf 107761535320076) (lf 1859779) (lf 1859779)) (node (lf 3457325) (lf 122060555993126) (lf 3457325) (lf 3457325))) (node (node (lf 2885984291) (lf 138546786975788) (lf 2885984291) (lf 2885984291)) (node (lf 12249124497688531386380) (lf 9298194958719975735382) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 893003) (lf 999917874062229518) (lf 893003) (lf 893003)) (node (lf 3391845) (lf 14899789894) (lf 3391845) (lf 3391845))) (node (node (lf 26941189349415) (lf 1026919677798285358) (lf 26941189349415) (lf 26941189349415)) (node (lf 132506252353741) (lf 1022425976996937748) (lf 132506252353741) (lf 132506252353741)) (node (lf 132506789224625) (lf 14899380244) (lf 132506789224625) (lf 132506789224625)) (lf 125353251864620)))) (node (node (node (node (lf 1138823) (lf 123154362794030) (lf 1138823) (lf 1138823)) (node (lf 417827) (lf 123151745450030) (lf 417827) (lf 417827)) (node (lf 48933972369477) (lf 124808529657936) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859795) (lf 990893083158052886) (lf 1859795) (lf 1859795))) (node (node (lf 112159649513604) (lf 963883579015348302) (lf 112159649513604) (lf 112159649513604)) (node (lf 104466222497946) (lf 8486529193584326639668) (lf 104466222497946) (lf 104466222497946)) (node (lf 2834506) (lf 999880490532110348) (lf 2834506) (lf 2834506)) (node (lf 139104664527069) (lf 14765260832) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3825410071) (lf 1035953267681312868) (lf 3825410071) (lf 3825410071)) (node (lf 7896134315035445444742) (lf 9298239990318203011150) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214755541699262988326) (lf 82472901722126) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3547567) (lf 14899609648) (lf 3547567) (lf 3547567))) (node (node (lf 3154436131) (lf 1144026463994478636) (lf 3154436131) (lf 3154436131)) (node (lf 1695823) (lf 9371981942711529554020) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 6125039689778361270292) (lf 8389533805) (lf 8389533805)) (lf 3441009))) (node (node (node (lf 1220741) (lf 927840484519739397) (lf 1220741) (lf 1220741)) (node (lf 93091568025196665124454420) (lf 1144037459110920238) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104419007622332438) (lf 1044959919126413348) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114405) (lf 127553416003606) (lf 16712114405) (lf 16712114405))) (node (node (lf 3288473613) (lf 117656670355540) (lf 3288473613) (lf 3288473613)) (node (lf 8523341871) (lf 8855365009061525962828) (lf 8523341871) (lf 8523341871)) (node (lf 139653010940110) (lf 999887087601975308) (lf 139653010940110) (lf 139653010940110)) (node (lf 140204243140798) (lf 999902482375606308) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14563942553) (lf 1135033558256893957) (lf 14563942553) (lf 14563942553)) (node (lf 14027399367) (lf 1144037459110920276) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755017) (lf 8560027918612425900046) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244369) (lf 990906279847919676) (lf 3244369) (lf 3244369))) (node (node (lf 7046832169) (lf 1026938369496236076) (lf 7046832169) (lf 7046832169)) (node (lf 131406606491791) (lf 9372081032898448162936) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584211047) (lf 990888684977258516) (lf 7584211047) (lf 7584211047)) (lf 3375485))) (node (node (node (lf 1187975) (lf 1116991672560844852) (lf 1187975) (lf 1187975)) (node (lf 3825623079) (lf 918833285667848244) (lf 3825623079) (lf 3825623079)) (node (lf 8191327264458147414166) (lf 120958627897400) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974935) (lf 122058139975736) (lf 974935) (lf 974935))) (node (node (lf 1204243) (lf 136347495596037) (lf 1204243) (lf 1204243)) (node (lf 104465954111648) (lf 9371909871923351961676) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709890961569) (lf 96766418878476) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375389) (lf 990893084231794726) (lf 3375389) (lf 3375389))) (node (node (lf 4228046863) (lf 1144052852273938437) (lf 4228046863) (lf 4228046863)) (node (lf 614411) (lf 8486511197877514797142) (lf 614411) (lf 614411)) (node (lf 136904835899593) (lf 999902480899211278) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391835) (lf 990900782826569796) (lf 3391835) (lf 3391835))) (node (node (lf 1400971) (lf 1080990361923141676) (lf 1400971) (lf 1400971)) (node (lf 101553310987325458780586000) (lf 1022398488803180558) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974385) (lf 999906879348441108) (lf 1974385) (lf 1974385)) (lf 139647037456389))) (node (node (node (lf 9597722763) (lf 1035940071326973957) (lf 9597722763) (lf 9597722763)) (node (lf 11511308765289616048152) (lf 1026919677798547508) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048137830297449857048) (lf 1044959922616074328) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136905641238745) (lf 90170691190816) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 83572884127876) (lf 1080981565829988357) (lf 83572884127876) (lf 83572884127876)) (node (lf 918844288368394372) (lf 1026933971449708622) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280644) (lf 14765096972) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440943) (lf 127554489745446) (lf 3440943) (lf 3440943))) (node (node (lf 11476983971) (lf 98961684070444) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082829) (lf 9372026971011221946454) (lf 114912724082829) (lf 114912724082829)) (node (lf 811083) (lf 14899331086) (lf 811083) (lf 811083)) (node (lf 3539301) (lf 14765654096) (lf 3539301) (lf 3539301))) (node (node (lf 34637904994319) (lf 1144013269854748718) (lf 34637904994319) (lf 34637904994319)) (node (lf 8855446076609906966728) (lf 124809334915092) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367919390896) (lf 855768601662570518) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 136347495268357)))) (node (node (node (node (lf 1204363) (lf 126452763508782) (lf 1204363) (lf 1204363)) (node (lf 1466515) (lf 138546787287086) (lf 1466515) (lf 1466515)) (node (lf 12544182333624451366932) (lf 1859738) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007157) (lf 990896381692985366) (lf 2007157) (lf 2007157))) (node (node (lf 81605370723237347941498886) (lf 1026933973664432206) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4094074925) (lf 9371972909123995729972) (lf 4094074925) (lf 4094074925)) (node (lf 15034196172) (lf 990874390789013516) (lf 15034196172) (lf 15034196172)) (node (lf 139104597278908) (lf 6936723459416915230756) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 5972893717) (lf 1080989263955099748) (lf 5972893717) (lf 5972893717)) (node (lf 8486466157489704943750) (lf 9372081009808703979598) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608413863) (lf 122056126611470) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162439) (lf 999903583229427768) (lf 3162439) (lf 3162439))) (node (node (lf 1035920284480454790) (lf 1080977167783411756) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364581849158054887438) (lf 9298276031209849946212) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315693645) (lf 999887088138846228) (lf 7315693645) (lf 7315693645)) (lf 3391859))) (node (node (node (lf 188423) (lf 963869282075574277) (lf 188423) (lf 188423)) (node (lf 103916265447589) (lf 1135032458745249838) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 1022424878693253158) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443547829) (lf 855771900465889312) (lf 16443547829) (lf 16443547829))) (node (node (lf 5436219409) (lf 123151745449991) (lf 5436219409) (lf 5436219409)) (node (lf 12819341473) (lf 1026932871938080844) (lf 12819341473) (lf 12819341473)) (node (lf 53332287299617) (lf 6936714439023520940044) (lf 53332287299617) (lf 53332287299617)) (node (lf 3416479) (lf 114360215797796) (lf 3416479) (lf 3416479))) (node (node (lf 2214764557) (lf 1144040757645852679) (lf 2214764557) (lf 2214764557)) (node (lf 14564270277) (lf 1135032458745249876) (lf 14564270277) (lf 14564270277)) (node (lf 108807751456828358694338600) (lf 7674593210272011567118) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424597) (lf 14765490236) (lf 3424597) (lf 3424597))) (node (node (lf 12416524455) (lf 1135024762163740716) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092566125297806) (lf 124804905664524) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735143) (lf 7010609506107596963860) (lf 8523735143) (lf 8523735143)) (lf 3473789))) (node (node (node (lf 1187973) (lf 1144013270325116980) (lf 1187973) (lf 1187973)) (node (lf 3825524759) (lf 8855355988668131672116) (lf 3825524759) (lf 3825524759)) (node (lf 9076798001593970114710) (lf 1044959920737026108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 12617728060) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161191059) (lf 138547391594580) (lf 14161191059) (lf 14161191059)) (node (lf 13356277955) (lf 8855464088253328293964) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714764448) (lf 7010609501709550452748) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490079) (lf 7231970444888118886438) (lf 3490079) (lf 3490079))) (node (node (lf 1318945) (lf 112155286683692) (lf 1318945) (lf 1318945)) (node (lf 927853687049044106) (lf 9371954913417183887446) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9150666052579048063176) (lf 999903580410855438) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3539291) (lf 118760409858116) (lf 3539291) (lf 3539291))) (node (node (lf 33538393350157) (lf 1135039055815114796) (lf 33538393350157) (lf 33538393350157)) (node (lf 132505178595533) (lf 1022431474152505358) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510992432) (lf 999907978860085268) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 112159112134700))) (node (node (node (lf 10403045515) (lf 1080976069681348684) (lf 10403045515) (lf 10403045515)) (node (lf 136901614280873) (lf 1135006070466052148) (lf 136901614280873) (lf 136901614280873)) (node (lf 136903762043081) (lf 1859806) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531563521933528) (lf 101165807632416) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1237015) (lf 1117010364258517078) (lf 1237015) (lf 1237015)) (node (lf 1026932878649892996) (lf 1144027563506171982) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130307766132933) (lf 6124985643284297842702) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309873) (lf 7010609521500759752752) (lf 3309873) (lf 3309873))) (node (node (lf 88253503491431971867082756) (lf 1080962874132037676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130306960662733) (lf 8486529217773582450784) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941731) (lf 7969669061156398088212) (lf 1941731) (lf 1941731)) (node (lf 3457383) (lf 14765719640) (lf 3457383) (lf 3457383))) (node (node (lf 91277957943849737030778894) (lf 1008918473160097838) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8855446076609906933904) (lf 124804905746454) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958547) (lf 990879889018322966) (lf 958547) (lf 958547)) (lf 139646432804869)))) (node (node (node (node (lf 1597587) (lf 136347495284741) (lf 1597587) (lf 1597587)) (node (lf 33538930286629) (lf 1080981565829988398) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308436063486509076) (lf 1022431475360464928) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121131061) (lf 999907978994302998) (lf 8121131061) (lf 8121131061))) (node (node (lf 113259362508934) (lf 1117005966212005966) (lf 113259362508934) (lf 113259362508934)) (node (lf 1548469) (lf 9371981916323250487348) (lf 1548469) (lf 1548469)) (node (lf 138553499295948) (lf 846761401736724492) (lf 138553499295948) (lf 138553499295948)) (node (lf 210015244697710) (lf 6789194542823244169252) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10268893333) (lf 1135032458745249797) (lf 10268893333) (lf 10268893333)) (node (lf 7047028807) (lf 1117010363385823316) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 7010483402019495477262) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375437) (lf 14899675192) (lf 3375437) (lf 3375437))) (node (node (lf 2751782949) (lf 117653516222508) (lf 2751782949) (lf 2751782949)) (node (lf 122609573945543) (lf 9298240003512342544486) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315497005) (lf 990882087907393556) (lf 7315497005) (lf 7315497005)) (lf 3252619))) (node (node (node (lf 1237127) (lf 1026919680013271092) (lf 1237127) (lf 1237127)) (node (lf 134702591025301) (lf 1144040757645852718) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 15235072038) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 122056529362976) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940559) (lf 125351037140999) (lf 14026940559) (lf 14026940559)) (node (lf 12685090993) (lf 1135019264605585484) (lf 12685090993) (lf 12685090993)) (node (lf 193520556703776) (lf 90169349013516) (lf 193520556703776) (lf 193520556703776)) (node (lf 3383707) (lf 14899511332) (lf 3383707) (lf 3383707))) (node (node (lf 156132798791692) (lf 1144046255204073477) (lf 156132798791692) (lf 156132798791692)) (node (lf 15638143177) (lf 1135033558256894036) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803303) (lf 7674638246268285353998) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408215) (lf 990910678028714046) (lf 3408215) (lf 3408215))) (node (node (lf 15637749925) (lf 1117015860944044076) (lf 15637749925) (lf 15637749925)) (node (lf 53331750412365) (lf 1022420478901846028) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735087) (lf 103364025614356) (lf 8523735087) (lf 8523735087)) (lf 3383707))) (node (node (node (lf 1253521) (lf 927853682484691020) (lf 1253521) (lf 1253521)) (node (lf 11437512784544570687526) (lf 927840484922605620) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 66526963769431) (lf 15235317828) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 13959905360) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 139646433132551) (lf 12013756563) (lf 12013756563)) (node (lf 14161600707) (lf 9371981929517390020684) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 990896381021896716) (lf 827491) (lf 827491)) (node (lf 3309861) (lf 990896382766727206) (lf 3309861) (lf 3309861))) (node (node (lf 15100813465) (lf 123151745138732) (lf 15100813465) (lf 15100813465)) (node (lf 59928551661581) (lf 9298185951520720978006) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579047833768) (lf 999906878945787918) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3473761) (lf 114362497499206) (lf 3473761) (lf 3473761))) (node (node (lf 90673421184014633310388236) (lf 1144052852273938476) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 132506252353743) (lf 1022413882368851988) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507191877809) (lf 114359142055956) (lf 132507191877809) (lf 132507191877809)) (lf 5637505029))) (node (node (node (lf 13624369291) (lf 1135019265209892940) (lf 13624369291) (lf 13624369291)) (node (lf 12819341491) (lf 9298122882434240004148) (lf 12819341491) (lf 12819341491)) (node (lf 1117015867454570696) (lf 6124958620587021942796) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121531562716496056) (lf 999902482107170848) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 118207768879251) (lf 1144031962022789206) (lf 118207768879251) (lf 118207768879251)) (node (lf 56630687948871) (lf 9298122896727891165262) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229092) (lf 999880490666328078) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522869) (lf 990896383437815856) (lf 3522869) (lf 3522869))) (node (node (lf 810740302977712260) (lf 927853678659469356) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 130305886822541) (lf 9298194964217533874272) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958091) (lf 747682210471264276) (lf 1958091) (lf 1958091)) (node (lf 3391851) (lf 15571075176) (lf 3391851) (lf 3391851))) (node (node (lf 11215841098488869093392) (lf 1117004865827602478) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 696403) (lf 124809469149206) (lf 696403) (lf 696403)) (node (lf 13651122103079349665842) (lf 6936714444521079078934) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 98964972404782))))) (node (node (node (node (node (lf 1204357) (lf 8926167086) (lf 1204357) (lf 1204357)) (node (lf 131953274978448) (lf 1117005965339246638) (lf 131953274978448) (lf 131953274978448)) (node (lf 14430134467) (lf 124806919045176) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 91269531746326) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 113255335444485) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819194011) (lf 9150593965840568942644) (lf 12819194011) (lf 12819194011)) (node (lf 1117015867454455960) (lf 7231790286609372577804) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 208915598835772) (lf 107762877497376) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 1253401) (lf 1144037459580928096) (lf 1253401) (lf 1253401)) (node (lf 118211393151171) (lf 9298194954321929224270) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273252903) (lf 7305586271203111387150) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277113) (lf 114361021104176) (lf 3277113) (lf 3277113))) (node (node (lf 1368103) (lf 1035940071326973996) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 9372063005305799114848) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1071986468854513834) (lf 120956615032852) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3285391))) (node (node (node (lf 303109) (lf 139646903238702) (lf 303109) (lf 303109)) (node (lf 93091568025198314593337380) (lf 1080987063388209198) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419557713788950) (lf 1022408385884373028) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7852564533) (lf 122060555862038) (lf 7852564533) (lf 7852564533))) (node (node (lf 3288473615) (lf 1144027563506122759) (lf 3288473615) (lf 3288473615)) (node (lf 516143) (lf 9372080995515052818484) (lf 516143) (lf 516143)) (node (lf 1144037465621446862) (lf 7010483400919983849484) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 140203773386943) (lf 7231952429390097743908) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12416393365) (lf 1080990363332509798) (lf 12416393365) (lf 12416393365)) (node (lf 7047094345) (lf 1080987063388209236) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243941) (lf 6125057700878335901710) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457359) (lf 8560172059089269456956) (lf 3457359) (lf 3457359))) (node (node (lf 3825541157) (lf 138546787287084) (lf 3825541157) (lf 3825541157)) (node (lf 122609439695047) (lf 9298276037806919712880) (lf 122609439695047) (lf 122609439695047)) (node (lf 15906676941) (lf 7231871355800711905300) (lf 15906676941) (lf 15906676941)) (lf 3473785))) (node (node (node (lf 598021) (lf 1080962875541815348) (lf 598021) (lf 598021)) (node (lf 9002857884217955877012) (lf 1144050653250650158) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976533143) (lf 846777891659677752) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040503) (lf 855775199000772646) (lf 1040503) (lf 1040503))) (node (node (lf 14027071633) (lf 131948912214021) (lf 14027071633) (lf 14027071633)) (node (lf 104466222612656) (lf 8855401037858544992332) (lf 104466222612656) (lf 104466222612656)) (node (lf 123710025179297) (lf 6789194529629104635916) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326217) (lf 96768163708966) (lf 3326217) (lf 3326217))) (node (node (lf 2214780943) (lf 1135043454465704056) (lf 2214780943) (lf 2214780943)) (node (lf 647243) (lf 1135043453861691476) (lf 647243) (lf 647243)) (node (lf 136905372803301) (lf 8560117990604973473806) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227993) (lf 14899724350) (lf 3227993) (lf 3227993))) (node (node (lf 3154485291) (lf 1117018059967332396) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192781) (lf 124809469067276) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 104463537258516) (lf 17114718439) (lf 17114718439)) (lf 3539327))) (node (node (node (lf 1646761) (lf 963882479503720524) (lf 1646761) (lf 1646761)) (node (lf 3825639449) (lf 9371873829932193398836) (lf 3825639449) (lf 3825639449)) (node (lf 66526963769369) (lf 1044959922079203408) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872496543863466033208) (lf 15570518120) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5704687637) (lf 1026938369496236039) (lf 5704687637) (lf 5704687637)) (node (lf 97926090784102505085681668) (lf 9372081008709192351820) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859747) (lf 990906276626694156) (lf 1859747) (lf 1859747)) (node (lf 3522861) (lf 14765309990) (lf 3522861) (lf 3522861))) (node (node (lf 11208532131) (lf 139646432821292) (lf 11208532131) (lf 11208532131)) (node (lf 12249124496039062568972) (lf 9371981935014948159574) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 892971) (lf 118756785979406) (lf 892971) (lf 892971)) (node (lf 3424613) (lf 127556637229126) (lf 3424613) (lf 3424613))) (node (node (lf 26941189349391) (lf 1080962874132037678) (lf 26941189349391) (lf 26941189349391)) (node (lf 132505178579089) (lf 1022431474555158548) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919587536) (lf 127553281785876) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 126450682658821)))) (node (node (node (node (lf 1204359) (lf 125351036829701) (lf 1204359) (lf 1204359)) (node (lf 1482931) (lf 125351037141038) (lf 1482931) (lf 1482931)) (node (lf 46734814781461) (lf 124809066528856) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 101165136543766) (lf 1859763) (lf 1859763))) (node (node (lf 112159850864772) (lf 1008919575154917454) (lf 112159850864772) (lf 112159850864772)) (node (lf 103366039781530) (lf 8855464075059188760628) (lf 103366039781530) (lf 103366039781530)) (node (lf 23220338762) (lf 81373255860236) (lf 23220338762) (lf 23220338762)) (node (lf 139104664395965) (lf 14899478560) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5972893719) (lf 1080989262411497477) (lf 5972893719) (lf 5972893719)) (node (lf 8486430125394151096454) (lf 9372026966613175435342) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563297027211302) (lf 720660612304338958) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195205) (lf 990895284463042616) (lf 3195205) (lf 3195205))) (node (node (lf 6912598055) (lf 113255335444524) (lf 6912598055) (lf 6912598055)) (node (lf 44535523106831) (lf 9150666049822886068324) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194637) (lf 7010483405318030360596) (lf 7584194637) (lf 7584194637)) (lf 3457393))) (node (node (node (lf 1351813) (lf 927840488210939956) (lf 1351813) (lf 1351813)) (node (lf 93091568025198314593222676) (lf 1035953265466703918) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122610110882003) (lf 15235055652) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712114357) (lf 747685509408800800) (lf 16712114357) (lf 16712114357))) (node (node (lf 5435957261) (lf 117653516222471) (lf 5435957261) (lf 5435957261)) (node (lf 2089151) (lf 9371873843126332932172) (lf 2089151) (lf 2089151)) (node (lf 1144037465621446862) (lf 87970325725196) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 140203706269886) (lf 103365099356196) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14564139161) (lf 1135033558861054054) (lf 14564139161) (lf 14564139161)) (node (lf 14564270279) (lf 1035953265466703956) (lf 14564270279) (lf 14564270279)) (node (lf 66527500754985) (lf 90169483231246) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342673) (lf 999917877149237308) (lf 3342673) (lf 3342673))) (node (node (lf 7046897705) (lf 1035945568885194796) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092566125297862) (lf 1022395190134030348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523751535) (lf 96766955749396) (lf 8523751535) (lf 8523751535)) (lf 3391869))) (node (node (node (lf 1253511) (lf 1116991671687872519) (lf 1253511) (lf 1253511)) (node (lf 3825623063) (lf 7896125296833490157620) (lf 3825623063) (lf 3825623063)) (node (lf 9076798002144061571222) (lf 1044959920468590648) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114800375) (lf 12349292600) (lf 17114800375) (lf 17114800375))) (node (node (lf 10134659219) (lf 136348368306260) (lf 10134659219) (lf 10134659219)) (node (lf 103366442483872) (lf 9298167931624653324364) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709890896033) (lf 7231952416195958210572) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440925) (lf 8560118003799113007142) (lf 3440925) (lf 3440925))) (node (node (lf 157234323783702) (lf 1144052852743716988) (lf 157234323783702) (lf 157234323783702)) (node (lf 13893214411) (lf 8855446079352376918102) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899561) (lf 8560136005003482988558) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440987) (lf 999907982081310788) (lf 3440987) (lf 3440987))) (node (node (lf 26941055131685) (lf 1117019159478976556) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901283135817486237712) (lf 124804905680910) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129722695761) (lf 8560172037099036901396) (lf 62129722695761) (lf 62129722695761)) (lf 8925855788))) (node (node (node (lf 10403029131) (lf 1035940073407561804) (lf 10403029131) (lf 10403029131)) (node (lf 12416622761) (lf 1035926877187506228) (lf 12416622761) (lf 12416622761)) (node (lf 123709622509769) (lf 15235481688) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641238713) (lf 91270202834976) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 810731505810817156) (lf 1080981567239487574) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8412634141899923931268) (lf 1080977167783460942) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280612) (lf 14899314700) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457327) (lf 6936804530807277813808) (lf 3457327) (lf 3457327))) (node (node (lf 1351717) (lf 963869282075574316) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 9298276023513268551766) (lf 112713566560397) (lf 112713566560397)) (node (lf 614443) (lf 127552879132686) (lf 614443) (lf 614443)) (node (lf 3359079) (lf 14899871824) (lf 3359079) (lf 3359079))) (node (node (lf 34637770711055) (lf 927853678659469358) (lf 34637770711055) (lf 34637770711055)) (node (lf 8265082710607389065360) (lf 1044959918052671508) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367650955440) (lf 120956615049238) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 136348368306220)))) (node (node (node (node (lf 1335435) (lf 131948911902725) (lf 1335435) (lf 1335435)) (node (lf 1482805) (lf 139646433132590) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486623764) (lf 1022413883174158368) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389599349) (lf 999903580947726358) (lf 8389599349) (lf 8389599349))) (node (node (lf 79174434898054) (lf 1035941172919189582) (lf 79174434898054) (lf 79174434898054)) (node (lf 68723570810925) (lf 8855473082258443518004) (lf 68723570810925) (lf 68723570810925)) (node (lf 16913268957) (lf 720660612170121228) (lf 16913268957) (lf 16913268957)) (node (lf 139104060407996) (lf 7010510435711887654948) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 3825475609) (lf 1117018059967332357) (lf 3825475609) (lf 3825475609)) (node (lf 4899528773) (lf 1008923970718318676) (lf 4899528773) (lf 4899528773)) (node (lf 131407143297191) (lf 10335928334) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211591) (lf 104465953177656) (lf 3211591) (lf 3211591))) (node (node (lf 126455112851590) (lf 1117005965339246636) (lf 126455112851590) (lf 126455112851590)) (node (lf 12322920481182758551566) (lf 9372063007504822370404) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7315693613) (lf 87970862596116) (lf 7315693613) (lf 7315693613)) (lf 3424627))) (node (node (node (lf 319495) (lf 963869285229969460) (lf 319495) (lf 319495)) (node (lf 103916265447573) (lf 1144039658134208558) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653084887) (lf 1022425978204897318) (lf 135804653084887) (lf 135804653084887)) (node (lf 1135043461982748852) (lf 936836693758705696) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 9731956877) (lf 123154362794068) (lf 9731956877) (lf 9731956877)) (node (lf 12819308721) (lf 1035940071327039564) (lf 12819308721) (lf 12819308721)) (node (lf 193520556769360) (lf 7674584201973245181964) (lf 193520556769360) (lf 193520556769360)) (node (lf 3449251) (lf 999917875538624548) (lf 3449251) (lf 3449251))) (node (node (lf 4093911061) (lf 1144040758250029158) (lf 4093911061) (lf 4093911061)) (node (lf 15638012101) (lf 1144039658134208596) (lf 15638012101) (lf 15638012101)) (node (lf 108807751488355205487591464) (lf 990883187016384526) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3473749) (lf 14899707964) (lf 3473749) (lf 3473749))) (node (node (lf 15637749927) (lf 1144031961552699436) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092566125265038) (lf 1022405085738827788) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449927759) (lf 7231970434992514236436) (lf 7449927759) (lf 7449927759)) (lf 3506557))) (node (node (node (lf 1253509) (lf 1144013270459334708) (lf 1253509) (lf 1253509)) (node (lf 4228276263) (lf 9150503893848021368884) (lf 4228276263) (lf 4228276263)) (node (lf 1777753) (lf 12617277500) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 120959031001150) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403111059) (lf 138546787287047) (lf 10403111059) (lf 10403111059)) (node (lf 13624713411) (lf 9150611993433217990732) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714698912) (lf 990895281510252556) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522847) (lf 990895283255083046) (lf 3522847) (lf 3522847))) (node (node (lf 270361) (lf 113254932529196) (lf 270361) (lf 270361)) (node (lf 1679437) (lf 8486529212276024311894) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 8560145012202737745934) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3318163) (lf 14765555780) (lf 3318163) (lf 3318163))) (node (node (lf 33538124849165) (lf 1144046255204073516) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858316945) (lf 15234875406) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488510795824) (lf 108861583835156) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 112155286667271))) (node (node (node (lf 11476787339) (lf 1117004865827602437) (lf 11476787339) (lf 11476787339)) (node (lf 16711622825) (lf 1144013269855010868) (lf 16711622825) (lf 16711622825)) (node (lf 136903762043033) (lf 15571116136) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521933496) (lf 7010609512704666730528) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 204823) (lf 1117010364392734806) (lf 204823) (lf 204823)) (node (lf 1630279) (lf 8412679181188222074958) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 7010429358823966933006) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375413) (lf 990895283926171696) (lf 3375413) (lf 3375413))) (node (node (lf 88255274414891845003001860) (lf 1116991671687872556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121510062301325) (lf 9298185957018279116896) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941707) (lf 990874391325884436) (lf 1941707) (lf 1941707)) (node (lf 3309929) (lf 14899937368) (lf 3309929) (lf 3309929))) (node (node (lf 1450033) (lf 1026932871938015278) (lf 1450033) (lf 1450033)) (node (lf 8855446076609772716176) (lf 1022405086409916438) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974931) (lf 999887088273063958) (lf 974931) (lf 974931)) (lf 139646903238700)))) (node (node (node (node (lf 1597603) (lf 136348368306222) (lf 1597603) (lf 1597603)) (node (lf 33538930286613) (lf 1117010363385823278) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 1022435873407041568) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 999913476552523798) (lf 8389566565) (lf 8389566565))) (node (node (lf 113259295359110) (lf 1135020364117164037) (lf 113259295359110) (lf 113259295359110)) (node (lf 2072765) (lf 9150666023434607001652) (lf 2072765) (lf 2072765)) (node (lf 123710025162959) (lf 936833394284298252) (lf 123710025162959) (lf 123710025162959)) (node (lf 1720444884563640382) (lf 7674638258362913259556) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805780631) (lf 1135032459349426276) (lf 10805780631) (lf 10805780631)) (node (lf 5436416069) (lf 1135024762163740756) (lf 5436416069) (lf 5436416069)) (node (lf 8781695141208057757862) (lf 7674566188674247294990) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440973) (lf 990896384243122236) (lf 3440973) (lf 3440973))) (node (node (lf 3288670247) (lf 123151745450028) (lf 3288670247) (lf 3288670247)) (node (lf 114912858267791) (lf 9372026979807314968678) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177957) (lf 90169885884436) (lf 16175177957) (lf 16175177957)) (lf 3375481))) (node (node (node (lf 1368199) (lf 1026919677798285319) (lf 1368199) (lf 1368199)) (node (lf 6936804533563976614036) (lf 1117024657037197358) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 1022420481317765168) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147479) (lf 10738679840) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 126450682986501) (lf 10805715085) (lf 10805715085)) (node (lf 12685090977) (lf 1144026463994544204) (lf 12685090977) (lf 12685090977)) (node (lf 123710025212121) (lf 6936723446222775697420) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178761) (lf 127554355527716) (lf 3178761) (lf 3178761))) (node (node (lf 156134677938196) (lf 1144046255673950320) (lf 156134677938196) (lf 156134677938196)) (node (lf 1663051) (lf 1144040757645852756) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 990888684574605326) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424599) (lf 999917877283455038) (lf 3424599) (lf 3424599))) (node (node (lf 12416589993) (lf 1135030259721961516) (lf 12416589993) (lf 12416589993)) (node (lf 62127843434573) (lf 1022425976460066828) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449731119) (lf 7305766418486741418004) (lf 7449731119) (lf 7449731119)) (lf 3408255))) (node (node (node (lf 1384593) (lf 112155823800325) (lf 1384593) (lf 1384593)) (node (lf 11437512784544570687510) (lf 8265069185507607035956) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 66526963769429) (lf 124809469542470) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528305946681) (lf 14496776280) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161240211) (lf 139647037456468) (lf 14161240211) (lf 14161240211)) (node (lf 8338874188302428700867) (lf 9298239989218691383372) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 843875) (lf 999903580276637708) (lf 843875) (lf 843875)) (node (lf 3375405) (lf 8560145025396877279270) (lf 3375405) (lf 3375405))) (node (node (lf 15100813457) (lf 125351036829740) (lf 15100813457) (lf 15100813457)) (node (lf 12249124497688531386436) (lf 9371972927815693402198) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9150666052578913616040) (lf 107761669537806) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3490145) (lf 999917877820325958) (lf 3490145) (lf 3490145))) (node (node (lf 90673421238059478307651596) (lf 918833285130780718) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085573265) (lf 1022418280415428628) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057856721) (lf 122060555845652) (lf 132507057856721) (lf 132507057856721)) (lf 8926167084))) (node (node (node (lf 1155085) (lf 1135019264605519879) (lf 1155085) (lf 1155085)) (node (lf 12819341467) (lf 9371909858729212428340) (lf 12819341467) (lf 12819341467)) (node (lf 1008925627905540248) (lf 7674485122781442850828) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1121530463204868280) (lf 103364830920736) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 83573018345606) (lf 1144031961552699399) (lf 83573018345606) (lf 83573018345606)) (node (lf 98530627489893313900199942) (lf 9150593980134220103758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8707908163813707907236) (lf 8559955861018387841038) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3408183) (lf 999903582692556848) (lf 3408183) (lf 3408183))) (node (node (lf 1026913085091496068) (lf 112155823800364) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130306960629901) (lf 9371981940512506298464) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958059) (lf 828747003764080660) (lf 1958059) (lf 1958059)) (lf 3441003)) (node (node (lf 11216124826914795094032) (lf 1144026463994478638) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5704933443) (lf 1044959918186889238) (lf 5704933443) (lf 5704933443)) (node (lf 2023669) (lf 999889287296352278) (lf 2023669) (lf 2023669)) (lf 112159112134702))))) (node (node (node (node (node (lf 1335429) (lf 117653515911173) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 1144027563506122798) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 124807187480636) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 6936768487716607623190) (lf 2023635) (lf 2023635))) (node (node (lf 79174300680324) (lf 113258623828046) (lf 79174300680324) (lf 79174300680324)) (node (lf 104466222563498) (lf 9298167918430513791028) (lf 104466222563498) (lf 104466222563498)) (node (lf 23220338762) (lf 7674512144379207122956) (lf 23220338762) (lf 23220338762)) (node (lf 208915598770236) (lf 114359947362336) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 1677910037) (lf 1035953265466703877) (lf 1677910037) (lf 1677910037)) (node (lf 127008023044291) (lf 9371981930616901648462) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 990874390923231246) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309881) (lf 1044956071641022512) (lf 3309881) (lf 3309881))) (node (node (lf 3154452519) (lf 1080976068271767596) (lf 3154452519) (lf 3154452519)) (node (lf 8707854107422429315212) (lf 9372081019704308629600) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 122056126660628) (lf 1941613) (lf 1941613)) (lf 3375473))) (node (node (node (lf 565253) (lf 139647037456430) (lf 565253) (lf 565253)) (node (lf 93091568025198314593337364) (lf 1117015860944044078) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511405016791359471638) (lf 1022418281489170468) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852433461) (lf 14765178902) (lf 7852433461) (lf 7852433461))) (node (node (lf 5435957263) (lf 1144027564110495822) (lf 5435957263) (lf 5435957263)) (node (lf 8523341871) (lf 927853679062138956) (lf 8523341871) (lf 8523341871)) (node (lf 123160269340878) (lf 7674566187574735667212) (lf 123160269340878) (lf 123160269340878)) (node (lf 140204243271902) (lf 101166076067876) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14563877013) (lf 1080990363466727526) (lf 14563877013) (lf 14563877013)) (node (lf 7047159881) (lf 1117015860944044116) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755045) (lf 7674584203072756809742) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490127) (lf 107764756545596) (lf 3490127) (lf 3490127))) (node (node (lf 7046766629) (lf 139646433132588) (lf 7046766629) (lf 7046766629)) (node (lf 122609439694991) (lf 9372063014101892137072) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980484301) (lf 7305658332095684329492) (lf 16980484301) (lf 16980484301)) (lf 3187075))) (node (node (node (lf 79791760605869320014184452) (lf 1080962874132037639) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 9002857885867424645268) (lf 1144052852273938478) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068439) (lf 1022420481854636088) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 11812421680) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027202705) (lf 131950321729620) (lf 14027202705) (lf 14027202705)) (node (lf 104466222612640) (lf 9150548943038434689100) (lf 104466222612640) (lf 104466222612640)) (node (lf 123710025113761) (lf 7231916387398939181068) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195149) (lf 7010591501604692099110) (lf 3195149) (lf 3195149))) (node (node (lf 4228128791) (lf 1135043453861691399) (lf 4228128791) (lf 4228128791)) (node (lf 5302214667) (lf 1144050653250650196) (lf 5302214667) (lf 5302214667)) (node (lf 132506789388489) (lf 101164599672846) (lf 132506789388489) (lf 132506789388489)) (node (lf 3277145) (lf 127556100358206) (lf 3277145) (lf 3277145))) (node (node (lf 3154468875) (lf 1135032458745249836) (lf 3154468875) (lf 3154468875)) (node (lf 62128917192777) (lf 1044959917515800588) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911055) (lf 7305793440084505690132) (lf 16040911055) (lf 16040911055)) (lf 113258757996549))) (node (node (node (lf 7379454317793767374980) (lf 1026932871938015237) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8120639541) (lf 963869282075836468) (lf 8120639541) (lf 8120639541)) (node (lf 103971162662587912732344344) (lf 15235416144) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13872496542763149099064) (lf 6125057710773940551712) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 99516071190675) (lf 1026938371845161046) (lf 99516071190675) (lf 99516071190675)) (node (lf 125907840311491) (lf 963883575726997582) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 114358605185036) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 1044957170481561638) (lf 3359023) (lf 3359023))) (node (node (lf 11476967587) (lf 918833285130780716) (lf 11476967587) (lf 11476967587)) (node (lf 12249124497688531337228) (lf 9150666042126304673878) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909411) (lf 122060555796494) (lf 909411) (lf 909411)) (node (lf 3457381) (lf 990910679236673616) (lf 3457381) (lf 3457381))) (node (node (lf 34637904994343) (lf 1116991671687872558) (lf 34637904994343) (lf 34637904994343)) (node (lf 132506252353737) (lf 1022435872601735188) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587504) (lf 720660612841209878) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 126452763508780)))) (node (node (node (node (lf 1335431) (lf 125353251864622) (lf 1335431) (lf 1335431)) (node (lf 12148170915) (lf 131948912214062) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 15235514522) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 990895282181341206) (lf 1728691) (lf 1728691))) (node (node (lf 1171471) (lf 1008919575289135182) (lf 1171471) (lf 1171471)) (node (lf 104465551409306) (lf 9150611980239078457396) (lf 104465551409306) (lf 104465551409306)) (node (lf 139103322218701) (lf 6789077436038792790028) (lf 139103322218701) (lf 139103322218701)) (node (lf 139104597410012) (lf 127554087092256) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 2214797333) (lf 1080989263820882020) (lf 2214797333) (lf 2214797333)) (node (lf 8486466154191170060422) (lf 9298276019115222040654) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805726957799) (lf 855768601125699598) (lf 135805726957799) (lf 135805726957799)) (node (lf 3260741) (lf 103366441533496) (lf 3260741) (lf 3260741))) (node (node (lf 92370185240710) (lf 963883575726948396) (lf 92370185240710) (lf 92370185240710)) (node (lf 43435743043599) (lf 9298240002412830916708) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194605) (lf 7969714097152671875092) (lf 7584194605) (lf 7584194605)) (lf 3482023))) (node (node (node (lf 1613957) (lf 98961684070405) (lf 1613957) (lf 1613957)) (node (lf 101716973740197) (lf 1080989262411497518) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 1022413883576811558) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549861) (lf 828750302701617184) (lf 16980549861) (lf 16980549861))) (node (node (lf 3288604689) (lf 123151745449989) (lf 3288604689) (lf 3288604689)) (node (lf 12819341497) (lf 963882476215369804) (lf 12819341497) (lf 12819341497)) (node (lf 139652943757518) (lf 6125057699778824273932) (lf 139652943757518) (lf 139652943757518)) (node (lf 1148553160883421374) (lf 990896382632509476) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 7969822190145161576596) (lf 1144040757645852677) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 15638012103) (lf 1080989262411497556) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642341) (lf 6936723447322287325198) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375445) (lf 118759872987196) (lf 3375445) (lf 3375445))) (node (node (lf 11342766245) (lf 1080981565829988396) (lf 11342766245) (lf 11342766245)) (node (lf 8191291231262545068174) (lf 1022398488668962828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211023) (lf 990893083023835156) (lf 7584211023) (lf 7584211023)) (lf 3416479))) (node (node (node (lf 1384583) (lf 1135006070465789957) (lf 1384583) (lf 1384583)) (node (lf 4228325415) (lf 8265060178308352278580) (lf 4228325415) (lf 4228325415)) (node (lf 9076770979996205891734) (lf 15235219512) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130791) (lf 120958896783420) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 136347495596039) (lf 10403094675) (lf 10403094675)) (node (lf 4765294659) (lf 9371954907919625748556) (lf 4765294659) (lf 4765294659)) (node (lf 123709622460577) (lf 7674674273965792755724) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490077) (lf 101166210285606) (lf 3490077) (lf 3490077))) (node (node (lf 157234323783694) (lf 1144052852273938439) (lf 157234323783694) (lf 157234323783694)) (node (lf 13758980291) (lf 9150593984532266614870) (lf 13758980291) (lf 13758980291)) (node (lf 136905372803273) (lf 103363622961166) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473755) (lf 990906280384790596) (lf 3473755) (lf 3473755))) (node (node (lf 33538393350181) (lf 1144040757645852716) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553901350691461164236816) (lf 1022420479036063758) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129454063665) (lf 107762072190996) (lf 62129454063665) (lf 62129454063665)) (lf 98964972404780))) (node (node (node (lf 11476770955) (lf 1035940073541779532) (lf 11476770955) (lf 11476770955)) (node (lf 12416622745) (lf 1080962874132299828) (lf 12416622745) (lf 12416622745)) (node (lf 136904298930391) (lf 1859804) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641107641) (lf 7674638256163890004000) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 98966046916740) (lf 1080981567373705302) (lf 98966046916740) (lf 98966046916740)) (node (lf 1026930679425286276) (lf 1117005965339295822) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598382910851810972958756) (lf 127552744914956) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3506479) (lf 7231952435987167510576) (lf 3506479) (lf 3506479))) (node (node (lf 55528894275619) (lf 1008905279020367916) (lf 55528894275619) (lf 55528894275619)) (node (lf 121509793849485) (lf 9372062999808240975958) (lf 121509793849485) (lf 121509793849485)) (node (lf 13355938164704931299370) (lf 5903633724897170210836) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3408231) (lf 127557308317776) (lf 3408231) (lf 3408231))) (node (node (lf 91277957943850287122169894) (lf 112155823800366) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8855378520966094717072) (lf 9932922900) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085497268139327664) (lf 10335993878) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 138546786959365)))) (node (node (node (node (lf 1597579) (lf 131950321729582) (lf 1597579) (lf 1597579)) (node (lf 31339638579237) (lf 1008923970718318638) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974708232082422267924) (lf 1022418281220735008) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121131109) (lf 104463671476246) (lf 8121131109) (lf 8121131109))) (node (node (lf 927820697673220230) (lf 1080977167783411717) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8389107765) (lf 9150620987438333214772) (lf 8389107765) (lf 8389107765)) (node (lf 138553499295948) (lf 747682209934393356) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139544861982818492) (lf 7305658340891777351716) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 5972959257) (lf 1117018060839911524) (lf 5972959257) (lf 5972959257)) (node (lf 5436416071) (lf 1026938369496236116) (lf 5436416071) (lf 5436416071)) (node (lf 135805189808295) (lf 6493974567954688507918) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227975) (lf 990910677626060856) (lf 3227975) (lf 3227975))) (node (node (lf 126455045701766) (lf 1135020364117164076) (lf 126455045701766) (lf 126455045701766)) (node (lf 12322920481182758518798) (lf 9372081021903331885156) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8389501005) (lf 6936714443421567451156) (lf 8389501005) (lf 8389501005)) (lf 3473779))) (node (node (node (lf 581639) (lf 1008905281503756340) (lf 581639) (lf 581639)) (node (lf 101716973625493) (lf 1080990361923141678) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881943) (lf 936839988602601510) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 972865490777735200) (lf 2023543) (lf 2023543))) (node (node (lf 10805715087) (lf 125351037140997) (lf 10805715087) (lf 10805715087)) (node (lf 12819308705) (lf 1080976068271833164) (lf 12819308705) (lf 12819308705)) (node (lf 1585320401054597152) (lf 990882087370522636) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3514795) (lf 118758262374436) (lf 3514795) (lf 3514795))) (node (node (lf 4093911053) (lf 1135039055815114757) (lf 4093911053) (lf 4093911053)) (node (lf 14564335817) (lf 1080990361923141716) (lf 14564335817) (lf 14564335817)) (node (lf 132506789404901) (lf 8560036925811680657422) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490133) (lf 999907981678657598) (lf 3490133) (lf 3490133))) (node (node (lf 11879653541) (lf 1026943867054456876) (lf 11879653541) (lf 11879653541)) (node (lf 8781650092016033906830) (lf 1022407284762116108) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 990895282047123476) (lf 7449927727) (lf 7449927727)) (lf 3539325))) (node (node (node (lf 1384581) (lf 927853678659469317) (lf 1384581) (lf 1384581)) (node (lf 3422871575) (lf 9298077846437966217268) (lf 3422871575) (lf 3422871575)) (node (lf 53332287348821) (lf 15235252284) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 12751945790) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 139646433132549) (lf 12013723795) (lf 12013723795)) (node (lf 14161584323) (lf 9371972922318135263308) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976446263456) (lf 999902480764993548) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195173) (lf 103365233573926) (lf 3195173) (lf 3195173))) (node (node (lf 270353) (lf 5637521452) (lf 270353) (lf 270353)) (node (lf 42336231399437) (lf 8855464093750886432854) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855486620552901755048) (lf 104463134605326) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375457) (lf 127556503011396) (lf 3375457) (lf 3375457))) (node (node (lf 90671650296583557193433100) (lf 1135043453861691436) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 123709085573321) (lf 124804905730068) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074449) (lf 990906277163565076) (lf 132507192074449) (lf 132507192074449)) (lf 113254932512773))) (node (node (node (lf 13624270987) (lf 1117004866700378188) (lf 13624270987) (lf 13624270987)) (node (lf 16711622809) (lf 8855401024664405458996) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930377) (lf 5460875833932270125068) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531563521802424) (lf 7231970441589584003104) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 188435) (lf 1135024762163740677) (lf 188435) (lf 188435)) (node (lf 56630151028807) (lf 8855401038958056620110) (lf 56630151028807) (lf 56630151028807)) (node (lf 134705543946405) (lf 7674512145478718750734) (lf 134705543946405) (lf 134705543946405)) (node (lf 3424565) (lf 999902483180912688) (lf 3424565) (lf 3424565))) (node (node (lf 125906229436579) (lf 1135006070465789996) (lf 125906229436579) (lf 125906229436579)) (node (lf 130306155323533) (lf 9371972933313251541088) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941675) (lf 82473304375316) (lf 1941675) (lf 1941675)) (node (lf 3342697) (lf 1818844) (lf 3342697) (lf 3342697))) (node (node (lf 62125695688749) (lf 1035940071326973998) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 1022420479572934678) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 87970996813846) (lf 811091) (lf 811091)) (lf 139646432804871)))) (node (node (node (node (lf 7158066364012550996100) (lf 138546786975749) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638464533) (lf 1135024762163740718) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 124809335013408) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566549) (lf 114359276273686) (lf 8389566549) (lf 8389566549))) (node (node (lf 1187857) (lf 1135020364721520718) (lf 1187857) (lf 1187857)) (node (lf 16980091061) (lf 9298239976024551850036) (lf 16980091061) (lf 16980091061)) (node (lf 140202833862871) (lf 972862191303327756) (lf 140202833862871) (lf 140202833862871)) (node (lf 210015244697662) (lf 990888686051000356) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 12416393367) (lf 1144039658134208517) (lf 12416393367) (lf 12416393367)) (node (lf 5973286981) (lf 1144031961552699476) (lf 5973286981) (lf 5973286981)) (node (lf 9076843046387410583718) (lf 990879888481452046) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457357) (lf 999903583497863228) (lf 3457357) (lf 3457357))) (node (node (lf 3825541159) (lf 125351037141036) (lf 3825541159) (lf 3825541159)) (node (lf 131406606508239) (lf 9298276032309361573990) (lf 131406606508239) (lf 131406606508239)) (node (lf 16980517101) (lf 6789149498030877360148) (lf 16980517101) (lf 16980517101)) (lf 3408249))) (node (node (node (lf 1630343) (lf 1035926877187244037) (lf 1630343) (lf 1630343)) (node (lf 9002857885867424759972) (lf 1135039055815114798) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631495) (lf 936845486160740400) (lf 122609976631495) (lf 122609976631495)) (node (lf 991351) (lf 846766900234387492) (lf 991351) (lf 991351))) (node (node (lf 11879456909) (lf 126452763508820) (lf 11879456909) (lf 11879456909)) (node (lf 12685025441) (lf 8265105227498765598796) (lf 12685025441) (lf 12685025441)) (node (lf 123710025212113) (lf 7010510422517748121612) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227913) (lf 6936768496512700645414) (lf 3227913) (lf 3227913))) (node (node (lf 156134677938188) (lf 1144046255204073479) (lf 156134677938188) (lf 156134677938188)) (node (lf 5302231115) (lf 1117024657037197396) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404841) (lf 8560081961807954444302) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473751) (lf 118760007204926) (lf 3473751) (lf 3473751))) (node (node (lf 15637815465) (lf 1144037459110920236) (lf 15637815465) (lf 15637815465)) (node (lf 62128917192783) (lf 1022431474018287628) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 7674701299961603538964) (lf 16175194343) (lf 16175194343)) (lf 3441023))) (node (node (node (lf 1646737) (lf 112159112200268) (lf 1646737) (lf 1646737)) (node (lf 11437512784544167936022) (lf 8855364995867386429492) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 66526426865737) (lf 1044959921408114758) (lf 66526426865737) (lf 66526426865737)) (node (lf 66527500640313) (lf 14899970202) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7748434236364146507923) (lf 1008923973201428566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1613893) (lf 9372026965513663807564) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 104463000387596) (lf 1876195) (lf 1876195)) (node (lf 3391789) (lf 104464745218086) (lf 3391789) (lf 3391789))) (node (node (lf 123156108083344) (lf 131948911902764) (lf 123156108083344) (lf 123156108083344)) (node (lf 12248998395249496195084) (lf 8855473100950141190230) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 909421) (lf 108861181181966) (lf 909421) (lf 909421)) (node (lf 3514795) (lf 122060556255302) (lf 3514795) (lf 3514795))) (node (node (lf 90673421238057828838834188) (lf 98961684070446) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132505178595473) (lf 846758100450377748) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057856689) (lf 1044956069761974292) (lf 132507057856689) (lf 132507057856689)) (lf 5637505031))) (node (node (node (lf 5167489035) (lf 1144026463994478597) (lf 5167489035) (lf 5167489035)) (node (lf 12685041819) (lf 8412724202890844700724) (lf 12685041819) (lf 12685041819)) (node (lf 1117015867454570648) (lf 693635715870916620) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2072701) (lf 990896382364074016) (lf 2072701) (lf 2072701))) (node (node (lf 963853893275631750) (lf 1026943869403299936) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 98531217821732469624815622) (lf 9371954909019137376334) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003056068993060733092) (lf 81373390077966) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424567) (lf 104465416306736) (lf 3424567) (lf 3424567))) (node (node (lf 8412526037914533249156) (lf 963882476215304236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707854109071898132676) (lf 9298240000213807661152) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859787) (lf 846761402273595412) (lf 1859787) (lf 1859787)) (lf 3457387)) (node (node (lf 11216124826914660876304) (lf 113255335444526) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5704933395) (lf 15234940950) (lf 5704933395) (lf 5704933395)) (node (lf 2007267) (lf 7305658333195195957270) (lf 2007267) (lf 2007267)) (lf 113254932529157))))))
set_option maxRecDepth 524288 in
private def p27802 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x73c0e88cbc8de3015c02480070a06064402c800907160c342ca8821038a000c0298099005a0e3c0b8829b10a10e3e32085b9054e06346928e97071e1bc227cc4df0c56151427c50c38f1e1d9a860c5b30a0d1afe3cd86bf008d428e8518046a17f1a0c857c7650f461ec2856d0af215a19da85ec47900cd42b609490ac8f271ebc3c985faa177048407e50b987d2019a85bc6a304ba1efc85ac7a30dfd42ce31287958f461e542fd47458f361d12364c7a70d9142c632085b307620bd4351901f0a0d3fde32384231fee141a363c7a90d8d42be09590ad8186019a855c0c500cd42a63978414a14f11ac360c0470d821d1a851d0a30d7d42961e7874521471e6c39550a18576179a36cc79b0db1427e490892300cd427605d8066a13704b403350998406080403350979f0a187c84ac5630d01424e0ac84baa053084c1089028a123194c2e286a89f6f12ec3a4cfb70e91097e325825ea11f418c354473d8f461cf2393c75f0e4d42362748ebaa117031c03350898e02421e3c78772a10b1d6425c50838f5e1d627fcc4dd1ff142061548f98a0ff19042d9869a84bf03e412f507d85f6141a80ec75d203941ee03981309f6b3ed414350798b3e1a4283bc08305c60d9283ac3d3076141ce19a8066a0e30d14837c401090d41b63608046a0d702446b547078eaa1c1a834c4010849419e2d085e4a0cb16b435d50638c120a1a830c5ad0d35417e09482788eff1dfc2b7505d8b821a9a82dc6550d4d1ace35987aca0b30ef42ea504586823e1235dc75d0d76407281bd0450e791aee3a4869b0d7617c481b50578f761d2280ec48b091215a480e505580be018c0af50538b821ab2828c0911aa51d763dc87bd0d761acc3d5874b20a11ade35b875c8e0b011c382826aa0a3122c24485630be61a02827c0d5020541362d68fbaa00b125c7bb4a718b76191415386a30f7a1acc3a5848907f629c223fc599200911ee23d806308fd3f9e7f386e6a0971954228c2ad0d55112e2288607089541262dd8645054e1a72823c18d1db541163d187bea08719042d9869ca0831374286503f89c2171c18486570a4140f666e81391e3d40ee0da81af09f51de635d87790add40e6344856f0f561eec3bc47518d6e1d4281bc7ab0d0140d62dc9023a0461d2a818d0310d021eac819c6bb0e921ee47d25031868a16e42f885f30d3640be1f88486a05b1ebc3a5502b8b1616b4804869aa0530d441a7801ea04f1a6c1f8c3f10e95409600d8130a0470fc47dd50218a4a142280fc7710f7d40762fa869aa037138c272801ea033190c34d50178f661c7e3c7871ea02b123c2d38694a0271aec3dc869ca023174c3d687af0f11403e7c08786a01b163c7fd85d30dce1eec3c3500b8c3a1a02804c3410f7a1acc3a587b90d761eac34085f3090d401e2d6869ca00b1a1c801c7ab20031aec3dc869a9fff3a0c7fecdc50266337a7c3cfe70f711bc626e8f868d731ae437846eb8dd61dc63d187709ff707140fb81ee8ef71dec2b74ff985f614327fbc7730f1e1cfa7fac6a31fe73f8c0f74ff18ade1d3c3c7877e9fdf15942b685d503ca0e527f6c3f908453fae3a487bb0e353fa63a48fe78f761eaa7f2c78f0dd93f8e376878f0f811c1638286c18f0a1b027f0c2d30619091e01681af02ca05fa11ec23d0c06091a069c03d0362063a068c0d301a218427efc20d050d3f76015862d01e13f6e21684350c213f36015812500cd144e289832f1f993f660b2817d02f618cc1204fd782ca05f27eac5a50b42155a16cc2d91faa0c44187839b05a60dfa7eac32906560dfa16cc3a505b13f4e2e38fd1869a16127e6c03d1f9903a606780e89f9f033c09280e89f9b064c00e830e887f110c21f86109f9700fc19780669d1f3a3c2e78e869f930ad47384fc7819e08dc07440878052021a7e2c2b705823bfa36bc7a90dad3f0e0d7803d02ca064a389c7a70e253f063d586888d6b05c414986b49f7f168c31786909f7b09d413b80669f77191415486a29f2f033407746b585c6188c04184db09e21d9435a86e10e3a3e5c2b683649f73016c23e47818e4215bc35b87809f6f1eec3ab43f18d661ef21f5c3eb00be0fc27dac6030d213e5e2cd8f969f2b136c31285951f293ece1fd80e508293ec62d384929f5f08341224fad89be13e27d5c5770d2d3ea60fa81dc9f4b16e41a2869b0bea121a7c9c29302e203946cb4f9184e209027c6c3330ce5272e0ac8f9317322e747c88f8d173618a47d282a913961a427d3cf810ead272e31485a715b2272c0418293152a09c4106824101c204ec32286d10d3e1ae43e24fa582b23e4c5cc8b9d1f223e345cd86290d2224942d38ad9139639f40418cd9017a02327d1c0f902993e86173801e9f1b0aa47c68f9f8f563e7635d87b91f313e6e3108599052a1a0a7c8cb9d05523e6c35d87ab053a2e6c1488f910d0d3e6e3dc8b9d1f33191434f4f978106077a7c9cb9d05522e7431c8f930d3d3e560b884f09f271ee435d875702b212e422e8b369f2316644e54f8f8e921d2c35d86b30f561ef4340855f0d353e367bf89ca9f170d0424545f78d3e1ef4359874b0682166c7c485f7090d3e262dd81c51f0f1a742b787bd0ef71ebc3bd4f8587f6121a7c1c2d3065218ac1774f818f761ee27bfc5991efb0a643434555810604fa16cc2d90625154e2a980650aa9) (q (ReplayFast.packedGroup 6 0x1dde3c7878c8ecb1e8c3d046f78f461bda399c7a30e651c463d187648e131c2438847758e121dda396c7090e591c6638487188eab1d543ba46f38eaa1bca36dc7550db51c363d4870c80031e9c00045fb8f3217ea3c1c7970bf51df63c885fa8adf1e0c2b746c58efa15ba023c6c5008d1b0e36180468d7b1af402350218b561374810474b8f5e1d2c24644ed89b613b2277c4db09dd13c626d84f08d6b166c35a50138072404a85dc03b21753a5e2708e969b7b0f4c6de4caf8b4232ba870c5a121c143de05f8086a077137c81d4fe1807e3f82827c03b209d43d62dc90189faf06bc7eb4fcf80563f3a289c1b50a2503a601580e8a1e701b4043418f807a063a0c9c03d0325065e01e8196861f00fc1874313807e0c4a186c03f06190c2e01f830a862300fc1884195807a06520bec02d02f9022e014808a85bb138c16e40ef805603ba075c02b01d5027601c809c8a4313842904f9780563e5a07fc03b01fd040e01d8102820300ec080409b8072026a04ac0390129025e01c8096811300a4044408d80520232076c02b01d903f601d80fc81e300ac07844fb89be13ea27fc4df09fd147e270851e8a3b138428e451b89c2146a28cc4e10a3105ee016817a830700b40c1417f805a05fa0c0c02d03010bb601782ec85d700bc17542f1805e0bc2177c02f05dd0bce01782f289fb137c27e450189be140227cc59d09f13e0e0178f828d63074c0e78cba80031ac400050f181f2286a877c09500ea01dc2c247ad8f5e1eb434150ed8cc21e7c875c7af0f5a1a02874c18d0a523baa873c5810396072430890c7880a101c00f50bd8b661422841c5ff0c0a19ca809c077012d3f062dd80911f763f8c0f94ed98c5615143394ed18b2a05c40ec4ec1807e112a351c5b70c821a8a33ec651089a180433b467b8cf617f433e4e999bf2136274accdb1b8204cc73f4dff880e36fa6fcc477217937660998ca09ba7048408f86769b7f11d42274dbd8b860d341d94d9f88ea112a6c5cddd026633a26b8c49909b133d667a8dbf071a36f2679cdd919f60e346e94cbf801600340984caf8b860f4c2f547e78b860f7c2f5447f8c8216cc23f40999f021d82024c04901311bae26e85b70c921baa3dcd0830f591bae0c685088d1306346ff450d8c0210c433b438f8f761ee48214049a18e012402b8007031e399c0168029005e13e428690e5071e1a2414a87fb10a62104153818d1d2a075465f4689805600b43e687f50f9e1f9c153818d1d2a08846d1438f8092015c003818f005200b4017838f19e6191434487fb107621042dd81c5054e136c0c68ed91d2a32fc27481d10a121bac0f746898092015c003818f005600a40168689101e2424153818d1d2a3b4465f8da303a2087c76082bb1d8d1a262cc8171041218840248057000e063c0168caf0d1208941278e988d131bec38587b70d1133ce016882510a624844988171031a0a9474a438f805a1f343fa87cf0fc61f9c2dd82a70c8a18842c8818d071e3a52657c02d1d6114360248057000e01540c78e67005a00a401784f9000a0a8c15680fd1bf219142868cf3052a1fec42085bb038a06346b88caf03a63fd26b8c1c50b76073c7fa4cf38006014c0248095005600b43e687cf0fce063474c821b0442367c6798d71056e05146c5450d805e13e402b80070092063c73382ad1bf20a8c286880f10761f8c7cd87738b76191480987aa8a1b00bc27c8057000e01240c78e67055a37e432282a30ee6204c2dd850c8ee7191415185b30a191bfe26d87610dea13b4112852304c219d2286d0130c3a16447e0438f8d06082426d87b30f621e3c3d187730dfe1434284825b05ea148c274821f071d436630e85910d0537e60028055009203f40018053012a015c003818f005a209442989210fea24c414a8171031a37e2733c4e121b137e67498df91a4a0acc0a28e66a1cb193437650e39d4637ec1298e928dc71e3c37150e1805200bc1f18388a1bf0d147c250dd8c5a3eba86dc5c307b60ed26ffc0f905f637fa86cc53b0c9e3a5a86bc1711d5943562e183db0bd5434e29d90d18b7e179a867c40109111c963c787249c6338c464dc133193543362178610a193133c0af50c7805600b48644767844a06463b3878f0df1026686380570092026429d800703222084496802d031a3a62865c7650f461b82863c02b005a431c42890c984e20a6c11e50c7805e13e448e81710fe143162be85ea9b8f127426b46e78f761b9a04cc099005a30b404c802f09f2247462d84e918e936960cd8c388de3170c1ed85e48ddb1704354438f805600bc6d28dc70a0a373204cc0990c5a21442fe802f09f2247426d805300060124003802d00ae20840c78e97125a063432485b7012a0a94766894d0d461f043c786ed0ee61bc428685e705ea1fc42e181c50b2a05c41c7889e9d9b1704764c2ad0d513a46016802f1d223b342748ec89d2f16fc28d40998132253432685c10cea179c15a86a88de316cc0fa88210fe20a9c0c681c503dd026601784f9123a026444f85c30bca0ee41e9887b0b26234c17183411f0a3fac1ae45038ca211bc3394099805e13e448e8049000e015c3f88099125a193c2df818f0a3502662ca80030716012402980991042001c02b850303221bc402c800907160124281830d0c8207142dc8029005a0a9c0c6838f1fea) (ReplayFast.packedGroup 6 0x3dc7ef82c91482070c0fa91fc81ef12243a887c3241224fc49d8941127a0d14106829b0ea61b543a790870e4a3f943a682a3148202442de91d7237e0e640a8815502ae0c5c17a80f301ee31ec32b8b9d031a0be437591e103e614b410581c7000131ee258844f0c0235c420390e706aa0a341e7913b02621cac00a806d0d7e06640c3818f18f604dc697520f8c8a18fc5d345678ca247d48c785611f7648242b38a5f041218843ca45618ac22a82906cfbb241216ec501520b95422e74104862123c148262dc8fbaa31f17c4322864915422e7414b86830b222e44315918ea40f1254260849f094247cc5b48b0b01f2192c2008345090e1d3439e842b05f62e6c902c2ad2121480e32691f4a40303e4212c459084947fe22c8410a3fb0a948e751f981f2116483451f3a38a0ab484884890e9e47cc8f786e31fca17f4304829b23220a2416481c3039607d409880cf048a05b48fd895f054a47e28fdc599053207628fcc95f239e264a8fbc597226d47d631682710ced47ce15690910d5247bc8f8c57d232147be8f7874d0ea21cf43da91f10ac3082431087950ac245a28f8d1ef14be29dc54a80f905f610aa8f7c6490c962d7a8f6c3fb0c8a0824313915da3d6121c2b4856b22ba3eea8f5c6450e9a1d443ca87c30ace3eea8f4c6a323cf407c37551e58c9206343759089a112096a8f1c6452301478626e86490f29477e1068288a3bb1d7434f4fd98b7a3f628edc1cb05154766291851aa3af0a948dd51d582b212e28e9c1f5239d474614b86210d09473e04885bd03e14736081904f2397035c14451c98ebe1eaa8e3c18d1dbd451e31f91469f2318b47c851c588020fec58c51c381f2192c22b9068a38303e43259068a37f0d1404885bd072946f60908100a3770d14048848b029e46e636a8752a36f06cc0ca51b580ba01840af508f8ae215dc84751b38bfa180c35491b18afa0a1a8d7d1af052e0a4c4e951af953e0a644b951ad8252057c02e8278a3573fa42454f5f88423d7a8d4c05b07e9469e1068240a34b047407e51a38b4a0bba88ec61f223a3fa482251a1841a18428cfc325035a0f3685183cca31318e48c4519d8612113a875d0eb0f79402e2c8900aa33701d404e519980de021a8c0c3fb2301465e0948066a32b1ed4367813ea3270c241d6519185363f7a8c7c5390ce5463630882d705d51a9e32985c50d4d462e200864323131854801cf8f090e158c2b490030d01461e3138794a303187c8998f8f090e1ef48c0518588b612e281bd0370849460e7c08487230315a434d517f8a460bd428c517d8ea212228b0c5190a3e15c481d9160a2f7148c22a8660a2f33e1c341517782d205ea8bac0e5052e106434187370f6945ce32785390ce619d422a827508460bd428c851f0ae245860c7816509f544260c282f50a411d0688487b48bf71d042fd51438c2a18f48a184591f0a0bd43a691610a3145c630b840108b243e2896c48f225945ae30e916aa2df1644818516d836a063a8b5c591223145a614b8682a2cf187c88e470985ca1c2402351658f760ec28b1c7170f3945863b285230cc1457e359873a85d316941748faca2bb1e4c3de515b84c208fa898c5a3226143e617190f8a2b301cc04a51578d661e7a8aac0d522a7047c07e515187ba135a8a7c01b061945360ae8fbca29707042ab51498c2e149c3315085a26642128a3c61508ba44cc3cf8664a28b40b486f474b868a10043a5876ea287100422c8f850846450639e874c8de71bcc361513f824a03b289ed13709151bfe0b886fea27701cc04e41fd8d861bcc0fe50098b26402287cd0f9208944e63de902d20893f267e48f7aa26f3fa434151358b321a0a3ccc1ad033e1e623a4c1590e9144ce81686b3212d44c63178faca25f194403084750cf6403433b512d8b4e1a3a895c073012d44a6265867aa24f0f441a683aca24b1934353455582b215523a4c4890e9212e2891c41122431cdc3b4511f89261a3a88ec5970d01446e14e8fbea2333fa434051178176026a88ac7250e9d444e2d38690a223172482d510f88b63dd2886c45d0969442e062815ea2131adc25a5107880244161a08486a207172425086a69a47348c0a38d0aa20306dc0c150ff8c5219d287ec1bf0aad43ee1a28486a1f31044877c7330e99430606a80fca17b186422e866083ff1b0c37981fea0fb112c224840701f940363158556a0130b8c2754ffb828a3a327fbc64d0b921a9a7f7c0b901353f660e2877e875f15ec1d74fc99e36197c7ba4fc785a60c3a7e0c1c51bff0d043bf400180021af26dfc4590cc11bfe31286fe8ee70a943b94c9b8b7a3fba3ddc03921dd1ebe26e8ff68f5307dc80647a7805a3f623d1c2a51f811e86323907c8f37162c80442d9807e0b623ccc4dd21791e5e07d8dfe8a1b181c2864791826a326a3c7c4dd21811e363288dbe8f0b16c47fd477d824a3f1a3b6c2b71f91142e26e850a89d7136c275450789ba141a0bac02502e905ce012817285cb009c172408580420212049c03101250bfe01b82fe85fb00dc17e450989ba142236fc7af0dbd1cc63d787308ec71ebc3b1475f8f761df238bc7bb0ed91c3e3c2870e8e171e6c38b46fb8e161bea372c70b0dc91b5638586d48da31c2c36847418ebe1d0239bc75f0e6d1c863af87208da71d7c36946cf8ebe1b3a3bfc78f0efd))) (q (q (ReplayFast.packedGroup 6 0x16947e852b18aee160c1c252af8bba175c2c252ad8ce24a6c1dac59d0ab10ebe1d783b4a557171435752a989663dd2953c06109054a961ba83f4a54703041f952a18ae215ec1c2529f8256120a94ec5cf1ef54a6e338855aa533035485d50118b16404294bc0f924aa388a94ac26d05850dde318869686d70dac1bb8584a527070419d86710ab94a460088066a51f421c3c140db81b61842946c16902fd4a2e0d7818ea51313d42ae5287819e03aa942c67104f14a0e0368088812701e4098406980d2024a940c06b016a025a808d0110d0149fe0dc817ca0e700bc839527d8eca198a93dc63d08b6108a2afc55f0d3949e6332875f0f3949de85784ea9cdf02940518e6e9a2f02c40538d169b33008c01380251b3131961918c648db71b6c3615275a4ea2a8c3138b46a4eb186430d8a74a4e7431c22651758c4245d23c7c6412086407c3c752718c12183c2264fc786523f1a937c7650f7d49b60b08172a4d716442cc89aaa4d3005c0435267805e00a41c152658d423e9c25d52638a4619ea930c18d0f45062e0c58000a4bf049c078525d825611f402f815e8287020c0a1525b84260a3292cc2f5072d495e05e808ca4ab04740805253816e026a928c06d0261493e05a808ca49b16ec34e524b8dee089a924c631053e083434892478aee0a32922c0e5044d490e10491e0a483084c081523f8c2a1a1291ec299226b187c89a523b85120a2c304857d0d5148e622b84b8a373164c8dc523786820d9291ac0e50831483e31c869ea41b03742048017026147f68fe8b1908ba2d9a8fec45b08ae2cfa8cec6290ce5463e2cb8686a2d3035407f50f1841209725c6c1c5239d09fe2be828e82a318e48c740f781ee0544878848f171a09fc244849d23892e3614e8fbf0e9e1d343a8871f0e661f0c8b4919d238a483490d86910c2618a48fe91eb171a08245374b8da41e039420c841505c62d5c22c8b8c9feb16ec7fa520f94ee294c5469171153948362c38fbb0ad216ec4fc8a0f145e41dc4af519d853a3efc8b487510f86127490651698e9a1ccc3a790c316862e4456f83fb0c46164c171841909e20384072816d154218c47d750f1895212ac907829d246a0aa43228fbf0926169c90d869121e217f4300862923de42043df87c30eca1b4c35b91d508aa11745978a6f02b2099c0a6914901e646748b45235a3ae2d0a919c5c70cae0c2428c52318c7248a2916c33b0ab9483e14e8fbf0ea21f0c3a790c30952483c2c385a70d164204916522f82e21894276522d97022d0c56f8b9107f6188c87c82e308aa11742758ba70a461944339520f9f7e1d443e1874d24361a443098629241e42045a18b9115420fec26d922b84121e52914c2ab0d3d489e2dd86a0a44b187c34252238c56140207bc0f7211f0ab414e91b3211e1a42910c63b0f29487e061815ea43718c41508690a41705c411252018b2216644e151ef967e475e1fd8488a3730b8c27850e7841a439c7ef46b9868a16f41cc427f8912122c1fd834515d9055e13f861082a3055c07b86b9175212545a0849907f6054424451b1855203e486791b902991ae615686ab0d5a28fc304857d0b920a94147913b20a22c2a12fc18d04bd15be048833f03e61ae42b7518f8d023e1c34f46a3854e1a8a63dd0e70519055e63d8156a1e32a0c8f68b24927f0fec8c4470b88de25020a8c2a90ea61d4436a87c31f7648342d485bb0b660f441a683b3146e159c04790f102a1158635586ad0c1246c20abc49523ae463c5d3920f01ee2d0c1fd8615093212243a7874d0ea2421c39e87b50ac22904385815724022daa0abc355127e24ec20e8157161a46ee1e89193869a159a385ca410c2a2e740c686eb1dd2149c34081951722161c319903a8acf171c8c94157854a0fec244874d0e661d3c843872509620d148dd80910b7a46fc0a9815502ae0e641dc831709ae0f3c22a872b08221c2c35f82cf0ace0bfa8c7d1d723de2d0c1fd8aa10c420394244874d0ea21ccc90587b5082a193c2b08455231d47ce2b58486a3df083414d862d04e2090407091d714822d0c30f83fb091209c43a7874d210e1ccc20a84551a5e19ec5ce85230dd51cc6398873aa3af03dc156921b0d4e1aac35686550b9247cc0a991ef0802286c8eb8af6a3df47bc244521d8c9a1aaa90dc0f7242948662cc8680a42f192431f8b98a42b0ab414d86ad0afa3f7a903c64d08a1297e27a855681ef481c07b8a5f17522da486787510f863eec2dd8a3ea427193c29052118f7e3eea52fd20701ee125425e8c7b14bd45ce3159172a3fb2adc8f68a52a2d32a548f68b369ae316ec51b4d2f8c9e47d263dc2a90c8a477252fcb6b0802192c244874d0ea21ed42b080f90c961004244874d0e7a41a43a7908714be2e9c22c8b4294bf47d4138864f0cf62e7429186eb1481250632891f48ebb18848b440f7892a127490380f717522c2c105d209068a071e3de902d091503de24a849d240e130425f84bd01ee17cc1fd820b12821d740e34941868a122c24a84bd240e127425f84c101ee0fec3a887c324122d0a2b3c52d0dd5082e32891f504161d4457682f9868a122a105c7b50f862d0c7dd92090abe45a452f40f789121d343a887b50f86159c90781c7241203dc2b041c7a41e2c34154869e81ef0a6c244874d0ea21ed43e185670e9e3f949048ba70c2a) (ReplayFast.packedGroup 6 0x3e8e2d881f08a2b168c28a47c58f8a3e8a9c7c20d05363e423e2c6d50f8a3eea9c6c53b0cf5468e8d1838487030e041c285a508754e2e3d990c309e14e1e9c3814ea71302dc89553878da61f0a7b4c3bf1ed14c5e05e90f29ed302446b04f5d8c2a4c5a6b1cd631ed20e347ae47af85f614943d75385a0da1d1c234535985d64db416a83ac81bb0c2c9ac830e81b7037406d53838b4a13ea9c0c4c1055a12a280dc0c120354dfe383826aa6fb132c9bdc12b09091c560958714a6f3004c0434247848e119a942c12d25094dde19a82eea6eb0cbc187537386f202229b8c12d0ce20cec240536f817a021a9b6c2d306520baa9b5c65509464d3a9b4c1c100cd4d9e196830aa6cb06ec7e553638b921ab29b0c337099e120a9afc0cf1f714d76001800b00cd3f767ee80ea84730344075422f847208bc308535b80b6017c2424fdd9fba03429acc5c70a354d5e11a8fcea6ab01bc0388584a6a310dc9a85353866e048421b847ca4f706bc93d5351824245a238ac029017a019a386c315059e0bf4172870d0e294d3e2e486aea69b18543415111894644422b2c2d705e107862ce86f0810b074404241d783ae15940f05289866a4a229a5c4c102bd4d26090843701fd3ee609380ea82eb017c7dc4161833605840ba5347838206e427d5341875244aa63fc027063e41b211dc23b11751e463c88c7e980f301c09b8bb297fb10845fe4da589da1d8c3b74d65981a12cc6054bd381462f4a60ecbd902263072547c52916592a2e26f84e115162a3c2948a8c985735946d28c2aa5a7045c0878be6a567311c09b8bb8a54b0ccc17740cd823603340754bfb97f62a5a80dc375011135960d381a11849357e05480b1177d2f861bc82f0977731045dd813317c1310609a8c409abb002c0258088846f08dc3874d2d8bfe1a42620c137175d30be6178c41033a30e2617c1ab034230ba219c32d0865342e5f384b317c933fe2c492d298d3048c0784b399662149459c4c5d819e03ba5fdc52515391c3e26f84e50e1d2fe601b803317f12fae63a8c6d0cbe313a0bfc4df09ca06ec0bf4bc3a1de105248ccc5b081e31b2472c4df09c60bba3aac7550d8510ce27084e308660c3a467c37106620bb234bc02b0d2d22ee09280f0907b2f0c0998bea8de7030495241fb8de607ea387c1b902fd1b0662e8c6908422fea34bc0cf00da406a28bc06300c2155a28ac62f0d2d144e2d686390d39040e01981031a1513de360846688770b4c1774103806e357c48c8102848f1c3c3a341038206018c0804103848e359401b8d5f006a34e42898d6d020610ec01b8d5f00360064066830f19fe145427b863305de357420788cf1176197c2748d47047234b227bc43b006a34e49598d470cbe233c426840f043e357469684f705dd145601b8d5f006a34e428a85fd0c5a3e0c31593411aba34b420784e91175091e01b8d5f006a34e42898d6d0876048419680ff090203343168f830cde18ac67f8d5d1a8e091c696821f09d220f221dc0351a7200dc6af8bd511ca048421d832d01fe006c06b8517061d239647280371abe24662228d6a91cb00d469c80371abe239428b8bd501ae040a472cd65006a34e401b8d5f1f8e35749a38fc30a2634b427f8d6d09d222ec472845912314d1e2899347023e19ea9a3c0ff0a26006433d93458366064a9a1c0cd023603fa93dc16502f532f6200927a992332f412c8c9093c7188430e89e2a68305fc12381bb0a354cfe10881c9050d3aa6290916d0a313a4e28081bb1f5927b61e283bf13d937ee7548e9304b237ea99ec12701d14b2630b92c8a67719347645339818a031c1644ef799ae3aac0e88ef6a66f11747d3c6391f4e12e299ac0b722b14cce2f085db0b094cc61569052a65f135c0ad815d2656153c996c5ed058219ea995cfbd00ce154433d53298c8a1a722b3c34d07a6159a800d0010f394c9e0dc8182a64b195c87353238b3e18a497453218b7e14ec2f2531f88ba421298ec59f24354c6e3ce8664a633190c2009002a3ef47dc8835317a2f21a6a98ac401261d17be84c85ed8bde15c42f653138b420f8c2f247a189ba1e82988c62920f14c3e3408fe921f54c3625086aca61718f422d90eca61319543555307861248cc97e84530a4242ec0da93058032063a981c11f02014c0638b87aaa5ff016c07e52fd8612195c22452fb8a5e198297cc06d05153f4e2708fd2a5ef172476452f585be13aa979c59f25d14bc61ae83b90bc94bbe29b85bf0bc94bb623884d6a0b7170482d52eb8ef21b72974c29d0d214b9e2508ff6a5cb430c3a752e38e421da27c6c2f3066a3e32970c1bb03054b7e104875ea5bb0b7c1ae52db85421a4a96cc34106b94b5e2d6858d078a174296ac5a724354b4e2d686390a5e4afc34e4fa385523e8a8adc7c10f7e430c3b284ed0cc605b48ad52d18c1208fa963d2c70f814b3e1068faf047e049407552cd8b161a1c34082990c3e255a965c7630f1149f693e87bea59314bc27552c78eee174a962c58b0d013e9e7d3869aa587403c34d52c18b161d7295fd00f0ba12de630f86809397272c5bc50c9818a4322939c66b0cd2184206cc019002603ec93940d781b2035c30852bd80d602d404352bb8ae215ec1c14389871215d41c052b986fa0dbc2c252b78422072414652b5824603aa959c11f036609e27e8c2ef05d6)) (q (ReplayFast.packedGroup 6 0x171c75454ad86123aa2a55c5bb22f14ee62df93b898f7195c63d5027a04e4112a54c53724654ee629b93b91f594bc62c982e3068217042cf90450e9e430c38f90090a464bc2a53c3f121bd52960c69040a9471e548f9d02d23e552862e183d30bd1520e1e99483287943ee1f890faa93f0fc48eb549d81ca3782a4dc32f08955266226844b080a0c32a29c4dd068a514a9ccd399195d525e78c88bb1bc152567458de1026633aa88cd11921bd524e1408584a8030f4ca00543d8b420f4ca1e5491812a0ec273fcd511c26051473f548f87a652361a68382959b0fec81686b3208a123484a8acc992b04e464a4307860e3aa2a45c74f21bd51269d8833b28914b7e31f92dea72b171428c42f386660bca3c0c78127291d6e3bb875aa91300bc0168500a247186417191231ced521e2919232a1f30fec87c544187f25102212c3f90849521626e85b5068a1dfa910c4dd24411ede37d87b6a9074af41d854818c3e0fe4a22547f80c60fbaa3ec62b280951ee1719394a8f303944295477939214944e754758c9e1462a39c111082951c622a8414a8df180c3048678a8db16f43bf546b8cc2102c9645469807a00fc29054678f621a12a32c34106c5518e0c68784a8c316ac294863b0a11517e011802708315176294863b0cc5516e2d284fca88b1374a22545981a203ba9fcd3f90a35515e2ca84eaa5c74b8c91b545589ba16d43bf41af835e08f2a29c5b50ef1514682b9044a89f007417394049b7f18646df541f8c32507a8ffc3f923fd39de17192c89b6b39dc0998db4a89b1b4409e4dbf8c7a36faa25c063289301842ae54478b1214bc2e854458c8e1e528eccfe50eee07bc2e9818523b1510e2e286530a35510622c84148e971d2c3d04e79868239e2a1fc4a1269d109631e8424a87b0d341c2522b8c7e48aaa1dc6571d2d0776041859b03b939e67f8904499ab36dc66a81331cf150e622c8b70a86f166c3bf5435827239e2a19c125250d41662d79058a8170634a0541778c6605daa18cba5171e149c5cd437b8a5e2e7a1b6c36d06f61612965d2cb0ba550be05f808ca85b15c42bd837ea857188c2c4852f07f60b8c1a084eb25ca12327d5cfab051950a62d885d2a84f193c28d54259a9239e40a28e0e82ef16947d6817709f5409600b9024a847006c0775355a6aa43daa10c0470e5a0f2aa0fc63d08b21992a0ec12701d90c1e01f8307003d506e06090f2a83314945d154178e2e1e1a8b2c57d0b02160c8b24c4b98961d7aa0ac5291715504e35a8ae2a8230394550540fa4f61402a06c21127b60a3a749ce930ab63eb2a05c63b0b5614a428491630cc550262da940785f61d2c8204fa187f61e4a0bbc1771f4150162808e9302f5500e2d085c3069a36f41d692bd08760e0aa00c34d0b4236f495e8384a05f4064200902ea7ff18c492493db24fd4ff6036808aa4ff08349fe80cf1f5e49fc12053fd841a4b3c0be8061037203ac1204701831a096c0f78fe50e014fee75881d519bd4b462fe92d0a7f3148c2e94075a276027403a828ca7ef4c0c080811b04814fd655c808313454fce0fa85eca7e3164430e84eca7df0d048d5900aa77f007416d93bea7db4f6c95b53eb8a5e49f428953e98c2e18745a252c78b5a1624289852f258d4f9e2cf89a0a7cb071476853e38c9a1aa2844c18d21124f8629386eaa7bf3e1c84053dd8ee63e6a9c3c5bb01224e1c34e53db802a0064098513d868244f29ecc5b10b762d0a9ebc5710bfa1aa2975c1f7038a4bac0ee4cb381060a4c65952f9811601bc97c53d38a5e4f4a9eac341149536962c485251b4a4f2a9e9c2a7277a4f469378512a79f0a540e281f71f364f3676886e50f6d45e68bc869ca1730f9c85c53cb8a4a1baa547c52f151d4ef6133863f0cc515be2de856ea75706fc9d550b189ba42c2875c58b21d547e62c593bc85d700bc1754247863e091a7aec6391eb9036602a80d8a25f192c8fc50f98c4643e23d4c063225d1e9e2d887a8835f06bc3d353bf8b8a4efa9e4c5ad26510b9601d82e4810b02ac04250c982464322956c33b25594a6e0e0929aa29318ec8a453c7866612029b0c3a1222d4d4e0959360a513130c9a9528583764a22936c1c12509066e0cd926ca593162496447a18b6a1e82977c59d25dd01a60508068a78b06dc0be4e6f814e39ba68bc0b31a2d1e663208798a403162c90047978ca21e5a3bec02b0ef94f0e0919286820700c4081443b865210ea9e0c33311c94aae32992aa9fc30ca47f04fd7805a3f5a9dfc6531d5143ae8759328a77b45e49944fe39fc6473a9ddc64d20b90ba62a382e8a7734db428c52f3a7722c844ce85990b1e2ca4592862f25e54ee62ca899ca76f0fc434e53b586ea17aa9d9c0910b7a0aac34e87c11fca1c940f9856d07314ec619d8484a13706f484d46fd8f261bf412d423b824a08ea9d7c0c101194eb619b8480a75742642ad423b847608e29d4c62b09f54e9e05d83a122554a462ba83b285d70f8c1f4929105d54de69bc80eaa74b02fc87953a3817245629d0c57d0b060eda9cfc0c106ea4a0a9cec01105dd01e603d80790b094a2e06283f482cb059494552d98b860d342d08584a157165c96c42e5823a42aa123c24705c94e6e32a86eca73316846de939781721eea9cac33f06b94e4e314912ca723180430386768a1b112c328850d0891) (ReplayFast.packedGroup 6 0x1f47d455038b42540a84ac5952129432e26f90caa86b04cca1a544f8b4a513aa06c1c92819036602680d8a497190c92551b98c4646e2820c6412081523e2d0948ea013188c80453e98c464fa2917c595245d4a6e19d929aa2b7185c8ad55098a46149c28c8ba2aa0f148c293851917391d9e2ca922f02e21d9aa82c5a10bcd362e2938b9087db362c74443038cae16fc91985e70bca1464101830307d94e563299394869f0f8c1c2838925420d3c9bb9312aa070f8c2f5550181f2385aa7fc16b032d53f60db82cca9f718c489652db8c624b6aa23d447201553de2d19488a9bf14dc27e54478a4e511a1bbc2a106ed1e0619f8780a21b0ee488654dda1be2c32393c5a324351bbe1cb87270ddd511e8ab90bca2c718fc29494e922c642f282dc49f20b541662c69058a51f16bc1df944685db195c94742d385a60bb2a63c0f9163952f62e183b0a9730efc2ea54b78b5a174297ac5e906fe148c97a455f8f3e1e743598f810abd52b61e18390a92f2cec9f08a12a77b186c9de52fb8c2e4bea89cd1390d3943ee87d924aa55b0704956546b838e492aa20c49d09a14efe29487a0a59f167c86a528f8612114a833c5c320cd492e2dc869ca4030b348fcc05d00b609e28ddc4d3275a1352878c0d3059942a61f185ec8a3b16fc28e4fb589ba4a3c3754fa187c613527c2c2a90ef93c3624e91ba971b07dc5c64b7d85262d4e0e281f703b92bfe13390f08f2b0fec31f845920d11a7e3b2861909b61e520bbc63f02ee0a8c30c869f055a28ac1fd8f0d053a4fb47df8c5116ee2a2426d826704120394854922b21122d4c3a68b7d21be52bc57f47a78a5206343d34f0d8d3e05dc15684951e1a0a6c157827d1512099c7244f0d8d3e05dc1568b87092a3ccc14c89be9b6f0d34a6f4c51854218c490d8fb10d252fa630c94f68f2b51ac3ca4b7ba05a475a5bac1c503ee076a34fc63f0d3d2b362e193989453195ca56495b8b7e531a3bed12f0e7a52da37ec5ad23f11026a4f869a84ab52ec91e4249a9764862113c619288105de30c863f0492423c0bb82910536102454382670412039411386f5092a0fec12a440982ee0a6c30c84088adf13740c682a50df905e615284dd0add05de124908f0c3205dca70849502f21026a5d94bc82f326f454380e5052636da0bbd33f0492423c31f8619041a3f7c1448577081205dc4ad8a8324fe2dd40bc877d234e09845148acd0f3d28a630c866317d2148c3298fac82ef102410682891fbe072c2c185810aee4cfc124908f0c32196c24a895b29622a0c93f81790efa469c1308b7502ee194c5f4879f1f0a2dec514940b16fd2fa6a0f94b9169905de8d080db02ed2dd62c0865501b6024a204d33f0492423c9cd9091032e473424a8b7485cf415c8eb41778812004417393bf02ee0dfc19c8e9296eb3d0c71382591dc9256e124908f0c3217f431986ed18a218645f48b7512b626f25bac3fb0b6218642c781f709121d3c3a887770f6a174c900852f16e931464ad8a2897d32dfc4add4bb240109264ad8be9151208241338249053a18644df94e101ca0a4c1138bdf0dea0fec96f477d819e4f0c3be80eb0586312e02d82049507083412280cf259d288e81683fb091a15ac7d0495b84922fa414e94e112b6288ca4f94e494472a0c4dc8a25052603941538db292b70a7499f859f20f23efc7da86030302072c1448c5d12b60a9c7908eb11b8a08844b793fb039e43dc77f495b93c2256c51180e529b92fa6a75824884ab4b7c62588bb17d109261fd863f0c32525c5c3849524960a6c4df933f053248f478e8c510f621e5412482551e1a3b54136818ea393136c8e4900aa9ef099c10482972489525e24a94f71e8653eca4b8de104a2033471354fb927e039454354f981ca37728f5d1eb091153de14d84951e663d0c1538a290532256a34fc3fb0552536434f54f58252057aa79c02f00520e1a925c619170e2a24133820923a2039414b9161a4961ec27d6cfad26da45828a0c0e50ebe4502833c3d320cd53c696f931aa9df0a548bc54ed838a4982a63c59d298d43ae2d690ea8adf06342b7546b8c3214bca3554eb853e3f7c2bb921aa2831bd4113506981f241a48a08488a86f0cfca1b54a78b72529c34e54e9831a5182a73c5290a0d539631c9060a033433c1f89018a9bb0a2499f8c5d29b9538e2d69018a9471a6c3df94a30f79500e1e99402a19713842a98c749da316240fb922f21963b42a70c8bb18d20b1a0c8c171245e064411554df8b860f4ca41843b06fd4fce1dc93f2a9bb06046cbc1710526365a854c61907f211643af90a8a9b707dc2e954cf8a5e162431c86190f821efca6790c30eca085e27682170cc553661f88488a9af1d44a6ac7c32451409e2dd9026a9a71054a68d0ef090d533e29784db0c7218643e087bf21861d94a358794a99b167c34a54cb877246faa64d3970761531e29b85e6a98b16f419f8778a8db0d14a3654c38d521aac2e484a6a98316747d654bf8f621ccc20a455f8abe1a02a5ec6810d0a166414b896ea2f748cc8bd92fca12b149c91750418b6641027c2d02d0d6642547c2517fa0ae437a5b9c52f16e5108e31e845907f21cf43b2842322fe36faa5dcfe923ad52e630c941f28ba2d2a900d2010d0152de3df8f98a96b020c66554b38b3e1a3aa58c02d00560912a57c3090cae)))) (q (q (q (ReplayFast.packedGroup 6 0x36fca0f80e10a46098414d823d02ca147c17a824d084d45ee8ab934ca2df4c5455351438c62450c2fe80cb15ca17147648ae4a2cf14bc2d881f72021450e8a1824922d6032c8eb8abca28709248a19163a976402a8a1c249055a402c3d590570912122c2008345155e4dac553510982b246127d4c63927a24bea7c4c5930106544277ad0af22cd3b5615391789603170c1d6493f892a3ea2298c531034a4fc246ad057230518b622e81768853430c80443c18b2a3f62065c0cb068f527c84043438b7e4c4a183c5bf287614640c28ef48317127449f40cb9daa18c40658b2906ba18e43188a1324521f043bb85bb049218cc31689a50b2a062c5a0952b29b5062e3188a13134a0aac12484db06ba18e42ca8f890c6217dc1a28abb168a2bc20c3c5ad0b76283a065c35d16023b5431c863114260aac0658159270d032e2fe863106ba18e45808ed5142641243df873d0f82421c124949715e2061c9ed80ca830f171c7548a2905ea061a065c35d16023b543188a1320921f0484382490556525c14d863909b6180c2fe828d256e26942be81cb0b2a3e240ac80ca830f2c74a63845b0851032e75482f5142641243e186b711a2234c46a8639097212ec231845b08ca2c74a57830715e2032c1e093b306860d1c0c3818aa17f18e4a72926f25f5424e7a081491acd3bd617a93b296030d7422e90810f861adc8ea435d86ba2c0476ac24927be402a64dc59116f12d161f185a10c6617fc2e192d9195e080c8b2843b26aa523a59fcef51a9207a476a4ae183aa3c9a4a3c5210ab114d689b90de86bb18c43168b3f06ba2eac2fe8ecc86bb18c431689d70c5a18c41ae8b0f1486326c12484db0b2a51b429a435d967e18b431886130492172c4a18947168a326c1ae8ae1148617fc96c81cb13ae424ca4790f7195d424e1e9834d0b86168412486330c2617fc16f843b07624e5c2f4852320920264a2b50858ab217b220cc3fb05c6106229ac7c124110d761a083fb0b260b8c26d92e5208a43e43a7874d21861c7c3bf873320120d941ae85b30832069c19280ad022614d264dc6310c5a326c4eb503185c64b8c8dc4c9b838a290a59fcb010c5a326c81891e3167d40c65808c9b0492402c801c7ab1f02413264dd0031602092426d862d0c622d145d28b830b1216b48188b0f068a0efc86f874f0e4a1ddc3bf8c9b148540c631690030c622e9412486332062154c5cf8525092a3de2818cb010c5a18c45d285ad049216242fe85c71486275c0fb81c50c8a41241538ff50f8206143bb93f8a0072c0431686132062400c59f8a11054e43aa801d03107f6184c5808645200540c6318862d04922c0481885fd168a2e941fd85ad0c8a290c153908515c23eec3e087bf1fca421c39e93cb173e171c7868b6d13ae03e43c29109085542165219027168940d63209180a0632c04124862d0c62421481a82490b222c04316903120161dcc5025035960218b43189035161d3fc67f890dea06b40d486f5085968a45bc5774b8d83ee3e8a580d30116012d6e5ad9044960318b45a38631175609544ec4af5877e424a519d0bf2011108e26d946d0f66402a124c4230c6618b45988a330c2609244e24423884618cc5068a330c264c0459a90490f7a1acc90c899e8ddf16c40488b8d077e1bba49fc6130c0245ea211d163127e2c04353908502ee2c04250849f127e171451986330c260fec2118af524d64c3a211c6130bfa450c21185630f621a0284bc58b16f11ee63dc8684a10b52ec519845d263e0fec3099225212e1d34399813508292c065198b0102ee11740ac9084a25f171c9834b018c6624fc5198613238e1ec43d5873d20ae4cdc86f8b011e1a44bc5ae53378c6628cc88e8ad6a38f48644e44e798bbe161235cc74f0e4a1ae2721c023004e106a49fca33127e18cc980861314662e2c99b91c7031a2e3c5c885b709ba0a6c2ff93ed032e27242cc81c5053248f473c8e430f662b5c142946d25b22c028e3c29b26024cdc5198633267e54cc0cb91c71392063414c8ed6a38f4cdc14d933f032e471ca99c29b26024cdc519863317160a9c4e082991e41471e15391c68d5f0ab48c8857d0d5d54c614d8288a66f18cc8b18a3526030ab414d91b2a2c724fc51950ed9f0e48925c9c63b0b1614a48764b8f8b165184980868096b744548df4a338c6618b43188b9316662d6c0bb9337172e17f415686ed171e4244519916317114cde319862d0c622e4c5998b5b02ee28cc2dd8159266d2d6e319862d0c622e4c5ad8b97166618e48eb87510f8648a451953b7a76e433a5adc6310c6618b45c98b33242a127c3ca8b5aa4fb18e493e94e4aa5f16bc2d88a06aa5b2cbc59f8527166d2ce65478b38aa572d045a2852f166554a629485251725549e03180610aae19ea3aac5450bd914d63aa8534aa4b533ca7252e5a08a4b948dc55239f024202a90c1491ad1547e196830eaa3b03e4713536986724da2817c5ad205d546e31c869a9787437c07283fb1785528e104862729453f4e10486270f250c0618083ae8363171c2fe851b1fa606c40b5c16b031d546608080fd0ca2035a347c6290d1d545e09180e8aa2b084c147551388720ebaa88d00905c64b8aa87c08b27fa072c146550d8026542e02d80ec8ecf0a4c3b35453a8a61eaa97ad3f1215e402a7d4c595069a0f4ca1e85c325ea) (ReplayFast.packedGroup 6 0x8440e4828e845b1884149923d01ca1ec437b822c88bf46547cd43c39c2205146a7424d88be2e144dd908f17060f0c14d8a851f361eac82b82ad04990f0e8478b8313760a6415683c3092a3c72230c1711851117e1e18f990f7a40b48eb8b26884f4f6c0c044118b6a3fe21e1c2a5144d0f0631380e504550d760778c5d24b50d2e2cb875c849b122c244834508022bf49b58b4e84930d14a35423b8c5a2e1422b8b6e835f01bc10694b126490696037823f047609120d1c1592471032e6a38e0d028a39ca037d301019601bc50a80cb00de269c0e28249019618c40378b4903462af40d281af21b21ecc37190c30b42164426d861328da2bcc5a2893e834b01bc0658631169206940d7c299134d069603780cb049206bc3188b4921b21ecc2c88777142a2d0c4d393d929b5068e12480cb0c6201bc9f78b48831716fc754417381221ae486f4163865e0c32071c4db078102160ac84b680df06bc065835d0492136c31882150c2601bc0b98ba9129e252c2c4808508be118407185af068a437c3a790c30eee1dfc27685d30ba2058c0d183c281c718c40b980cb06ba021422c8b7108c2117c22a8427096209240378ba90b12252c4a781af0c2618042fe8b13093a4bf42248ba305ea18ec2d585070ede1dc484387630f161e9473b84ed0ba617448a481a501665082042c4270962032c0b9863107f6252c4a7806f175206bc1ae8249042a184c8918ae503162c4c07180850f4a36fc97d8b710c763c345d140858b12136c86184eb09da0b8404240e387f615a42d5848d17461d3478687651b7e2dc2042c77707f6174c2e881a301660f2c39587290db21afc363816302aa038c3bf841506961ce404286d10275062e1fd85891296253c26d82150b5e0d1486f818b0e9e1d3433390c30eee1dfc39984eb09da174c2e88163049a0b840d283c387861b6a0c5d1450f3d05ce124900b06ba18fc0c54163834607340b18172849b1184a3986668317104428c82490b2206bc30987b3218613ac17093f1004a0d743d887651b7e1ddc3d5824d0196198433190bd0c5a1184298818b0a1240442e880b322fe0f2c285872b11fa1afa285c3cb0a161cac78689330d7d142e1e588a5214514260c584110f621d94284418b86ba1ec43b28613035e198431684111b7e1eac82b806f01962dac5ce818b29b914261ae8613035e19843168dbf019616c4a978a3b03162882208c519049216440d786130f66430c275835d0f621d946df908700de032c31d8411229219840bb840b239214242d485ab0b6a2dac586834d093a0f4428583ac8a13184c124835d0f621d940d787b32186164431d84eb0cc2102c8e49149210e092c2844519849206bc3d990c30f621d94843824d00de032c1ae8adf22862b6c31d90212292092c34f44118c76511a037c41100de06bc065835d0492184c30085fd20161ecc3d887ab2186421c3b29057201236fc8a18acb15b60fec86f863b2292488455694470cc205dc22a849d0892142e17a824b0a15104603781af019609243188ae506874024a28876080df14642c185a1035e092431886130686272c1f1841115c20b7c1bf806f07051046065863108222c4a570c59124ee402a4e5c4ab0c6712547bb43438a32160c2be83d30b4218cc2ff83430bd610eca64442787f6109c1ae4411819618c412484110386522c065824909b618c4a368a468a3309248b18631019617fc96c8b1321be1d3c1a2824909b6291c1e089da884f05dc211c62d0e9110462ca89da80df15f42d0806f21ee4ed21a1c5ff25b2523c657806f21ed093677a9008835f09241ae80cb084e06bc12693ef228509362938adb223a2cf20d8c58306fd06be12484270b220d74293852f0a46032c26d85fd049a06bc4e58b431702326c3d987b10f561cf482b90df22d62c34a83923305ea32f45b541af849a0924213859106ba149c29180cb09b617f40d78b3d165616fc28c82f520161ecc3d8873d197a2c7c4d3923315e60d147ec8a14835f0d7431f8249084e164429385230196184c30185fd0c5a0fec5bc87b30f621eac37187330eca415c20884150cca437c16f84e901c209840d88b071d2e0a6c0d741b18b4217fc2e183d325b2523c2f481c300fa07d40d881db139d0936291910d06860d74124852f01962754065835d049214bc8868a41038a032c1ae82490a5e148c5a18a41084e1644126842315c22daa8b5c5c7161a29041a28fd913a94436213824906ba149c0658b3d22d6443486f8b06a21b09241ae8527019614bc5a28b9c95c348cc586442786ba032c3188b49084e18b40bb82490a5e2ea42938ba30b7e148c5708b1321be43e482b91430eae168488685e495c348cc8338b7122e22b92213c5fd0c620d74124852f01962ea42918b49230617b40fa89db0c66109c21d8613148e14bc5d48527174616fc291931315ca164c57087690e420d0483b4ae1838a14bc5d48527174616fc291931315ca0b8c2c991b9230a1cd438f86e3238e0d045708364a38f0a440ee518585c64614589923323fe2dc28c2c1c50b26136c19f94c50e3641da8c1c249019618c41ae852f17520f8c572859307b62c4c1dc8b4909b6460ca3d871b148e0714a625183819618c44ed44278a4e14bc5d48ba30b7e5422126c3f906ba18f422c82490c2617f480591c90f621ccc39e8765044e)) (q (ReplayFast.packedGroup 6 0x18c9438d64976f07048394237976e08dc5dc41918c4a064261ac037006a30d25fec117022a31225e9c0b117a52fee0bb8a68952b31ac5fe8c5e951713845458bfb08c214bc54a4fc386aa0bc277ac1c11f99362e2608c7297f713845fd8a8a9a5b45844744c6589be13842f190fc98b3127c0af4c4f8b96155a623c4df09c62f8261ecbeb0c6230ee63a904118cd30c626f843a984b15e426f857309c2154c8b185ea97ef2fdc6394c23823a45a260bc0c5180704ac0af4bf798b6308c472805f00c64d2c6374bf5817a057a5e7c0cf11ca2e7603180ea971718143058a9b807600fc2274a4181820dd40464a3b816e057a233c4670c5a11a2387c06b21ed118629385250c6105fe0bf8c4f08c2093c3874461948211841588c5888c311845208a3b053627aa51dc46112ca2a6c52384df146a187490c87b3218615e42b9922f0a46179c51d4a9b853a29062308a9b0c1a1604146817f188e2904133860509c213942ff8197148a19dc6189299171529060bf89eb0c1a311c27085ff047e09047e18a40953740342308a9b148e0a5c4f54a41819a29025c5c25317ed2a6e2b98d2c88c31384272819718762e7426f84e109ca06345c58461179e09f414d8a9b0302273c0b88c02979f13840bf85810c1a15cc2ff8691059a0a345d1933517ea30f40f48bce97eb138460b4b9d82fe18142c0860d0ae613842ff870f126a063423082b105721a441468ba317ea094c5ce91950cee4a645fb8c178532273a5facc47182e04d4959869717b92e76270860d0b020a340bf85ff04a6099c54d91a7019a1a5c5fb8bf5026e2ec2387c4e109ca1c3a520cbf704a630c2230c4e109be2e2c2c084e523222a6c4e7818108c11c3e0cb8c3a82ff05fc63a918502fe15e426f857309c241c45208d8b0bce31945ce8271031a1c3c7fc8c24948329046c5c60d1dea362a520d0710ae605fc2bc85e7148141c62e58a3b20e209c487385ff0ae63bd434890ad0b0218348c19075233a0a5461e4ef582fe31d48c282af057605fc8508a3b18763bd462c519d83ee41d251dc4df09c228ec5208525146946565d0818d1489362e2c0918298cb41c426f84e10c62362c5ce432798ca0c9c1928c6298cb319463548cf89be138c4675161a2c231d28c3c5910c3a4e2c805518589c213949a2516198761414630500d8b02183426f84e50bfe403249ac935031a209a856c4df09c2448a806d27f051908d611a88ba985b31d462d84e9185928ce3118a329ff32e448068aa09deb079c621417f9dea09c40bf8ff91dea09c40bf84e109ca07040c984df187630b40c6916114693fe626f84e117162a6c7fc89ce97e3070430284df09c217fc8a590ad17e145864f5817112c93bd627084df0aa6070477a91610af2160430685730bd6460e15a8286a2ff02fc8bdd35d010d1fe63fa87f9153945c6600916b82662f5a8b1c1bf0a6145862bc8573057617aa850c5790ae642825f8c5790ae617aa519c5911465246648c8bf097e745ec3314bcd97e62f340a28c00a29306d40c951438c0a17fc33b4c33984a13a46195141967a149c5a35123a8322e5a88ac1f7148d439e26f84e121cd44362d885ab1475439e5498525153542f66168c4303a22f22851cc2d189e087c5f8509d89be138402f805d0aad41c62709070a0eb137c2709476a0e341c42978525174141c626f84e1282a2e52820c5cf1885408626f84e5278940360b889d49ff305c46164fd98676155a7ccd35b1ec70cdc1f94c2998520932782d41116853b460e28ed09deb0ce42984eb3954603945a34e7788de46726dfcaa501ca2d226a7c5770afa179a667c06f2962439a660cb43168e14bc59a4cbd893e1aaa64dc55b25360ce426b4c2982ee2caa5d3c337217212125d2c33721392e6683f901f20811ba67358cad03a239c236fc6df0dd12e167458f7309663daa5c1c0e502e236725b3cf051d6607446734b4f8ae24a425a2c02b005200b46ce8cbb026639aa593c05500a600ac016805910a6427c7c988d8916305dc4584b0985262142583c49509320f8c9334afd866a4d62570c52327052b6e31c86190c5a235498d4aada2c21a0a54ec54f0aa2019a542ce8b026637849438e60947b3db47b1838d1ad5289e2e1803f00720d3483a49d1a05a41c24e5c5b92a351ede29d947487ff0a5c8e887b704550ff6016936483673304667816f8366063a040c03b007e114a03fd00d0cf50006072834b0f6a1b3c0a0807f010204f43d887330f66430c30f859705c628cc8dc91750836069c193816f07fa0ffc08b800093770b8c6e4493f8ada077a499c2ab270d23f62108e28914b160c2bb94f28ec70834a98473981ca378a394cf1d19b604e46e046db86e61612318c6db211e2e948f787510f6a1ca431846db8db62e9c7cc87bd205a47ba394c29913a11b6e1548ba68db31f0c7cc45a9974e093415685a92122127c2508b99242e2d9c58485b5280e063451e46c787f6189c8a046318c621a1a35fc34520e244541cc46b98266334a34fc09522b2476a333d255059518c62cc89d08b534aac5cc86ad0d5628f42e4865516122d9c0c685630ede1acc8479215174a2a747cd89d08ac7191c208436787f6461a1afc3670ac60d7a298c4e109be156228cc59728c9142e2c586828a13070413c44b780de05940c781b3047d12360dd817c8423) (ReplayFast.packedGroup 6 0x3bc441488d28433014c0f88057040907c61ff802b0052278c0f88219185e21443be81d111a60394646477d80aa014c0168b451d724d2c75d421983e2278c01482190efa074414e8cd88efb278c0f88613843200b414e8eac843300a401686b083e308640f882910c264c4498e805500ae086c13c8700843700ac016821b043a3672380c02b005a3a9c1108db083e30864148861326224c74478877313c607142dd80071076212c4189049054e1f047f2908703e24f8404888410efa20b42df8a291069184e10c829107fe00ac016861310a201bc7d7461387fe08644f18215161108663b989e3038a172c1ff8c2f0432184c5f9891d18561c0449648298056039415d8dac8e030ffc4a2863910a216ec5d882a704121c02309c3ff043230bc428877313c600b40b886131d420ac41558eb08c2700b47564219985e278c02a802b005a00bc02c88f1053a4c4483c8c551d5a36ec7938613043205c441882e3081e20a479790150909086641d89171172087c10c8639081e103493c4b838c2e00b45f38e9b09d2198a4f1c9e30fda18e41ff8c0909b61fc498e87cf18b61ef43ee83fb1fa5278e4f183ff26221fc24f1c3ff053a1fc23b9c77307fe208414f877300de00ac0168fae8ee720143fd87cd07fe2084478880f005600b45c1450b805a00bca2d43ff988e30bc3b98c4d0ff60a5428585a507fd1dce61a858b0b5a1f343ee87cf0c8a0a9c30f829722f10ffe3b9880513c61fec407820901ca05c41ff4773986a2fa43b9913497d320c49e788b88a17142c40288310c42317a285cc35000e00bc30f850b0f621eac37b8f8118b6317c3fd820917d203941ff881d02e251f44074c5f986a1dcc2854c5ba0921f32623cc47189b0a9c6178c4d0c4243ac61a4c47988e30d2626cc351062187c8754c4981ca089a623c7fd0c8a40aa61acc3523c6231a620c2950b2e136c0b88c411f2a3e6c3d986e3188e1dfa620c7110f623e6a61acc350b2e478c0178c2f1882312427c8831119a20143ee82950c7216ec76a4c49a3c620146178c490fc61f3c14b8c42989330bc8f193dd1061311e1ab81de98871dcc86c4c418c4220c261ad1e3186a1f723dbc5bf0f6d30d6617859923c6191461a8817108a0a9c2dd862129dd30d633f8c350092168442f4c35986a3e6c3d58f812092201261ac5990ff6212c2dd82991eb930c630a8621109530ae2ce8c2a985f00ac016806f05363eba615c02d005e537a613c209178d304630f8597226e4112606cf872589302e8019096980b18ac6024c098fe223c43f14c05805a00bc2d2850097fb16b42e94bf99f3642bc7ca4bf78b3641da5e4c02b005a2f225f9c02f123a13e449c4be7805200b40178ea5199a07447774be5805600bc5f282e301ca37225f2c02b00521f8c5f1c08301ca32225f0c3f723112f76133820904492f6e014802f19de3d5c1ac8f6e97af05c497a4bd5861215625e9c5f520c12f3e294890897971854110821f17e52f2615090dc978f136c8594bc582e232ca2fdc4010bf647025e0c5870b22162ca44890e977f165c89e4b2791e2015c14e8b26977b00ac014802d191207446cd4bb985c6020c6634bb190a2099c4a24baf805a00bc2d2948909fa18ac2ad4b938c5a2e4a5d6c6b50fe923c631794f685a70ca416948cf8b9e0c940fe4775a4be01bc11c470f88f63dca2e6d13308ae1cec8e0453384ce451a259cf51071a3d3211bc2370152028c5d68d5f26c22f1211bc0a317aa1c3c11b43278672319217ec2cf05f908de0578c4280d7316c9e08c5b09be138c9bb806a834f137c2728c2f278a30aa035c06b0332069c26f84e502fa4614615406b834e01ac11b81250ee908de0358c5b18de137c2718be705e20de462f8bc080d701ac62d84df09c608dc1788c5b18de233c5fb84b306f204cc5df423797ee01ac25981a718b631bc4678d0b024a302a035cc5b09be138c7e18c5b18de233c5fb806b18de316c4678327034e14cc61888f10b9a2fdc08b8261175e2ec411b80470e5a2ee45f1943318112ee64678bb9024a4a1c6094bb987162f945eb83cf071a173c5e58bdb017244aa5d8cc4718b52ebe6378c5b09be138c62f8be1179123c62e68bf7022e098462d88cf09be138c47282f100c60de46af8237008e1cb41e58bbf0266302a11bc023004a008411b8bae8b9b461461a406b813e2f4c6af806b26e514ce2998bcf178d14ce62d8c4718dd069e62d8c6f09be138c0d385cd0a662f845e3453398b631bc0d385cd0c0a17fc33c8bf717fa233c19384df09c60bc421d835506f22ef45e08bbf177200dc32f84b30162093424788f1019a2ebc0118c410a6523c65de803717821814305844f176210844789384834f137c272819917ba06b40d3817d184d2f760cc84e109ca31340cf8193187117362e68bcf97ee316c0998bed179e30422e6cbf718b617340998bdd179e30122e6cc4917ee18142ff867917fa316c63788cf064e317c2e68be711ca018c3bad287181917365fb80a90042316c26f865f026e10ec12688cf09be138c47282f100c60d542478c0b0a6600dc5fc80cd17c514ce26f84e1008e429c3968775079e0f2c2e68c6b0a662e7c9f4911898d754a429ac61f0a69302e5f292871815317e0998bf698932fdc62d8c6f119e31240998d0a986330c462d4c4997ee316c63788cf11ca))) (q (q (ReplayFast.packedGroup 6 0x240248613102d002600480590b164b143d987ab0eee415c243833d0ad240442ea8523077203741d844a382e6208402a80050b52128c47c80ff055a184e15295008b53172415686ac885316a421481f110a64bdc0018053012a20dc02488450ff601641f98f69105916a621487fb03e2214c0298003000e015c8818097105a086c0c988410122063469c4429809221143fd81f110a6001c02b80590ca619340c988411096156c874421b800e002402c87728093086c0b980490b4215c401784f9085207c402a8053000e015c02c818f1cce4cec412894d0fea427c44086131261086e214821b052205cc0f885a9129a25243fa927511b21664104826701ca2ab22d4c21b052210a476686090bfa0ab40b98005000600b40178131051e15dc2c18501160e22942d487f10fba30443e945a982e616a443d825510bd16a60b9859b17ca2334469861b227910a602b805503e2214c2d482791096001c0c787fb000a10a415690912736210407f818d0d1e20ec2ce94888d1f015c02c84e70a4e15647018e9104a23b722d4c1f110a610362e0933a843705cc0f8821b009215c4206933b10a510360b980490ae207c420685a9267625322d4c1f1052a16a2309c1c50b6e3102206c173009215c40f8840d0b534cec3fa440d80ae05cc0248571005e13e40f8805500a60164206933b213d103601690d6843700b40b98055000a001c02b821b10961fb44a282951862063c13c8209081a245c0b880fd21c5103640e802b005a00bc2ce8c2b09fa233449485230c9206347da8ed3081a368210dc05500ae086c13c87cf02e6214414c8057000e063c02a80051e1e3b5c12980fd1c21086e02b805504f2086c02b805504f2099c78744298bfa07c476688528437086c380430b9162240a10cc00700ae063ca2141c390522f3a0bfc625241505ce847817303e205fa0b9c1f1038625240b988f11242014c02b8059263a4b542ae83f5127a22042978bda838707c45e4817f964e1fd20b9c1f10006002410c8629272605cc26d85a90b3e1a3c18587af02fe209444086130b26201437888a306a616f421483b90f02070c0e293330fc510a69908428900b05cc10c939303e21ebc44085930b520c2c02a80530a46544404187f8885307c4498882500a6000c004802f00b2025c451830d096610a482286510e9e23ec843818d0ac512ce2598d5a885312f482286730e9e148c21447af843216a42cf868f0c52193487293bb0b8212fc25e85eb056a19da185c2190b52167c34781f111b219349dd85c120b6440c18584bf0bca22ac44388bf0a461d2a2d4c17304324e4c47881f100a6002402b80590b52236442f88c70c9a440c185888707de22fc1868557077a149473b8f5905f622aa2d4c17304324e4c0f8805300ae16a44128881127a1fd410281f7106916a60b98219272618a4478805700b21934881830b0aae19cc22a87af0b5243e43fe47afa1f221622d4c2190c9a0c2c2de85a88617440c003800900b2171418545a987f608643268173272618a4478805700b2155c3398e7708aa43e443988630f5e21b20b9c219272623c40f8805500a6015c02c909f101e22e4434864d2206224c0b9890f077a2d6a0b9c8f103e2015c02a805300b2427c10c864d2206224c45c880f0c524eec2cf905b296612fc471932102e60bec4844219843207c402b805500a60164478908f213d0866029802b00ae16a440e821910621ff424794fb100a1fec10287cd01ca2ef46d548318432205ca158804843307c4412861704321ff497888048b5307c441889490b52086443b88cd0c464bc22d4c83103e212c42d488cd00ae0164478855d00a600b401782050fda07dc41a8877091e3c1c78184e91d3d20d6014802f177120c641881f1211e2362418c1f1211e20c498e821910a62eb4440483183e223c40158029005e015c02c855d127a14bc41886131b9a3384a3c813905423c92418c1f100564b5424794791bbd20a6297852712491f8e0f885e70b821fd23b9c5c50ca60c2e353849f06163aa2309c1f111020b8c46c43ff868a3fc210cc48f21c107c64148c2f043207c43b983ff0c261fb43f1829d0c5200bc3488f270b4e1f4c17187dc8fc720d410c88290c261fb4314877303e230bc1ff87e90b121f8c41885bb005600a4017829104421a446468dcf0b4e13a43e98c5b06b24afa41ac02b005200b46ce8cbb106a04e47564835853a0862309c77303e230bc3f1883104320ffc0b88612906321140fb87ce8fc707c410c8c2f00a6015c1028029005a20c43e78ea1199607543f1483180a607c402b8205043200ac0168ea11b5a08843f1c29d1df10ffe0298057040a23c40158029005a243c3f1883b03ee3a846d68ccb07fe087c77c8ef1057a04cc7384829985e086447881f10ee601540298029005a015c32d8279040a0a74414890f0fc620ec0fb82671dda3a6c0ea8cc4905307c43b98617105220c40fb93d30f9d20c602b80550cb609e4014802d108a1fa40b882671d46074c658482980a607c402b82050ee641243df876500aa196c13c82a70c724b1c42287e904ce2e0a1ffc02b005207541108c8084330ffc10c81f100a600b402b82051d410ffe1ff81f112721df43b9421987fe07c449c877304321df60fb87f084330ffc0158029043236b466587f103aa3be46178851043e) (ReplayFast.packedGroup 6 0x16841a7477d880241a23bdc34d29051dd62d08db68ee715dc8b247238c924222380c06f27ed1af620e92968d1f23947e846818cae44ba309c5af295916f60378a828a7f0aac828453d8c4e4912299c59d2771145630d92de8a17186c91544ff8c724faa175c3e705d513f6067907a89d306dc16244e39e423efc99f81811d624fec0e78eff274a0a2414586030aee1a42251ce8d1e8a05246b5442995463acc4ec8d971729106e7138d69028a3a2a04cd4e501324b22209c04b0016021a1f7c5710aea0ec21d5c5fd0c02113a1d3c29f0a290e4e08b81150cc90e4670d838d1c390e1e0a481471a110d6e6b58ffb1c510d5e83383d3069a170c27184e100d64dd416f83b1257a523a185c00320ce32bc0df83d30b860d346de83ad273202e41978fcb0bfe182c302853108ea374c226424381aa4bfc8ac422587560e9c2c2422380de090a10dc4372379047e08f80fd0202111c06b42199fde0eac9cb41f1870e0e1419880bb07e5079e29f90d083cb000c7de41e380064da20ecc16f0599070e82a84828367008405086bc82e7017c02e855a81ff000c3038673272207048cb40978006056c84c4059824e1dd202bc33f0b5e0e42029c1eb03d23b6a024cd3d1a6a079c6a8402f8b1e07140fb81d8805b0824133817e805736ec0998cd88053106c2f984128013000c033909b037e19d2003c59d0a8a4ea2002c53d0bc9000e61780ff001210a40b9802b005a06cc0f290910092001c014800310421ff4409858b000a207431d8de517963af2003c02d005e13fc9eb84fc80070124003805700120794848819300a6000a024c00903ca42440248007005e015c02c85570ab64f8c2b8947c80a73d1c0f68eea805300240f29091036603fc02481c300a600144948525122d00160f28009000a0124014405390da1494434400383ca000c0298005012e355400380570012079484881930006014c0028097085200ac0168d371a5633f40f38221043e34fc6a682bb1a8906ce0f280490366078c48780090a460864414863101fe21cc002802980a600a40178059243a4f8c2b8857b25760e1c25f83f283cb0ab400441b38092078c0d9890e83c703fc02488730012015c02c9205175d06ce0248173127210a497a81710fd103fe00280ff009222640d983c5111a014c02c835507de002402b821b112a078c0f2889b0ab614a45ed41e58012001c017864d28fa15c476441e3800a03fc44a80491132014c02c835507de015c2ab88930a4a2f6a0d9c00501fe1f6400280ff1002012444c85b102e6227c2cb84290c42014c02c835507de00a40178057038a0a540fb820519923c0461f8357207103fe0298059009200141aa83ef005200b402b80ff102e0ef41028b670f9903fe07f859b038a079419f8009085201240b981b3077a24e47cd87b328aa1a9c49241b380a6012402b820500b200141aa83ef0006025c214802903e2078c0e881b318f907c62cd81c500a6012402b82050b7a0cfc02c800506aa0fbc2148173005600b46d48e9d187e088c110877b286e1e243d985d50d0624e20f2c1f10122079207fc04902e61fa407f87f083e30024214804902e60ef41dd89390fd224043108295093e47dc47641b3805600a4003802d190e32d4664821f03d206ca0f2c0530092015c10285bd067e0164002835507de000c04b842902e600ac014802d005e356463e8d2719ee34ec1ca835b03a2088411187230f5a1fc20f1c04900a60164002835507de000c04b802d0122349a07fc58d0852188434083bd0b1a16f419f805300b20124002835507de00240018097000e015c3d987ab0e4a1ddc2ea85d10a4603fc1c98bd105ea53149ca81e3032634ca07fc3bd0b1a001c02b81e503d253140c78c3681bb160c1c1405583ee4f92004c1f10852012449e8005114600243d988d90eee05cc4a6858b00aa014c015802d00ae016407f8225129203744408c05213e51e41fd917509d2367206ec1f101ba2092112c1f1104a148c29789210a16220406ec0dd20b103fe0b981f1129a188441285b101fe4042004c1f1009224f40b9894d258210a2002c1f10092001449e842901fe002448287f502e607c44a6858b104a16c47cd93cf0f6624843bb85d50ba60f14291850b110103fe0f8882501bb07dc3fa400982e607c4002894d104a10a402a8053005200bc02b8059001222041e8834d07061fd42d28295038a3e6c9e6909e8013012400281f100a600a402b8205296a1fd2002c009000a037440e4009800a0c2c00481f70b924cec3f640058616002400281730efa2082002c4290012015400284a3055a4dac3e680ff10120a547cd87b10dee10a430d865b00aa00a402b82790412099c07c822503a2323a251c00300a6025400482ad0cb610a402a800700ae063c13c8267054a128a185c30b009203743188817001210a402a80530006001c02b8095031e09e413382ad0947350c0f48ec686170124152881681bb172499d4009855a1724986802d005e00242fe864d00b2012402b86530ab613fc9b584a317820c2c214862100921a043d887ab20ae037431888ed121e20a498540dd8852188402480dd2022070c59c88f312520824a4040dd8ad216c48378808801317240018053012a50fc9b5842909464f8c00488f311be14cc455400980aa001407f8057000e063c21486210802)) (q (ReplayFast.packedGroup 6 0x2342020c4ef01c6010402240d1a28a1dba022c0450282076c068858b05cd0cfe17d805685cf208c152818d0fe621b436f878481a30504013806b00464b9c32682e70c5619cc33a845508ee11bc13891b70622034419f8807054a06341568da2867f008c19f888510060bec0c68da6867f191c26e80270046187c1fc84170e5e1d7c19f820910550cfe01182fb1ba90b9e97382eb1122203445b88e10c3e0fe432382fb0ac6480c33d883904c208242b741db8282148c0ed891f25ce224417382eb855a1f8a0edc1db0a460504411833f11ad076e2a5862b0a460504013806b25ce076c90382eb0ffe221419fc61f111a1cd484386ea85d71934315852306c2480c33b8261067e1d2c15282ea86c31934973854d0a9618ac291802700d6008401184790ce2131419f809126760ab42be82cb23223fbc8bf80d118ed0cfe3a5880681a30344a0e42eb90660ba610491e483b71934973833e808b050426e802700d60114973864d03b6148c174862b0a961514175833f88de127ca4c8dd32a310bae973889702821d2c47542e99122243482d82e78e9623820edc64d03b63b3448641db8c9a4b9c0a0862b0ce619d423c847708de46f413a91b70622076c27c859d0b820bac2f241db912e205434488ea808b00840128027123e1f2c49d85450d9a01143f988a1104621fc2cc81c5067e531436e871b03b64fcc1b042578c5611bc32886730cee152c2a6827704ae00fc37d882884af1944237907c8087148c28340418282038c277825709e2010432087c70b66010c42b8045112e41843de86b3212e2212022c62b0a8a42a4174882d08f221ea021c021004a165c3eb87ff054e071434e87c10dc61fa2020c0410c3e2234173872e808313bc0a080e304ae13c436686410082115423788c520c21efc39e91c1115101063668641118a41843e087bd0eee1acc3cd858b096201040218045004a009c38b8523296e0f2c395874508d63d4c27a8eb68e2f19ec138882f0c421f6a37dc83b22a11b362a281e089e322dc2d9861f1f761b343df425781c6095c27888b68ac7009c011845508de23841fc8fed0e62105a12bc14109de158c17d864121ea1efc5cc86fb10061cf41fc948104ae10aa37dc2a71041158e2b190351151158e23786510e163b64315867704c2158c83f8c0d0c3e18844174563804a008c4218621041208a481986f4812f167424e83db0de243542a3809725da20b2278c61f111a43bc86f44ef8282232c1b289430c3e223439987b124321faa071c14106ca038c2c984ef128621dc3b4872109e113be07181410e3a13ba278c021004e48da277c36509de188c46844ef8b26009401384f10ed21cdc2b184ef11a1158e2c98027004a13c43b586fb0ac61d8438b867b0a461b96375881e8ac70094011826104e2204442744ef804e008c22a846f082e0fe447b40e382820d94372871d10f2207c07189370b1213bc3b08717279510460c6841081c716841f1881f0ac61f244a58641004e01ac91482ab0f82038c44e834d195e419c2e193970a4642c2071c34501c61fba3e4d2e7093e227447b86a38c8e0634a0445638ac6481c4a54563903e1f24012856311ee11bc385884f0c4a369449b83e31095158e40f86a30f82421c153818d0dd64f2c2b18523126e419c44e4811841208a23edd2190fb51c760128027230d1b960a083651286164443b876b0dca1fac1b289430042009438e87e98532077a38ec1c510350d9638e836510ea1f9614e901486cb1c741b28915004200943f488ca86cb18bc393912d109221d41b288ca8e3b1c743f2862910221eb488d883890230d9488d88b686cb0d0401080270c4e223439a871f06ca161c97447e5a726446c433471da7261c742c985950fa11c7614e87e5262200840128027246e1fa438e88c50e2213ba3f2d393053a4c44438885d09de188c890888c89df0094013852509dd0506439892b02821f94149883f29d6423c96a8811054624bc43586450bed1b361fd873328bd0506439892b028222f431189070b46189c90d883e8283008401181410d9a1ccc45e888d87f6517a443c59121b242bc43b4881a02e146243dc2770cf521ce45e88730c3e0feca2f873328cd21de01280270c3a13c2439c2990fc921b6010802516e9000e0018ba490d3000c5f8486380062e9a42fc003153917be00185ee90b3000c63d4853800642e2172c00305c9214600193aa9097000c997484580064caa420c003218d20ee001914c906f000c74c4835800637e2418c003205120b600190989053000c7e5401f8006007a033c00300cd20962dd87f4904306342b141ff8042074c0ff481d891a19ea40bc20d047d0d4e03d835290274ef428a879c8ac7158c80f924a901f06548db81b50cf52026001833721152016691814b029237da22fc29708bd20062588ada8f5f16c43d747ad8e4e1eb212fc2a504bd070e09581c28ffb083466747fb8c2a459a3fac643276d1d9e31287668fe3187c88c477d8c961df20c8c59503211dee2e1877a80af0ef402b47ed823a057a20cc62308311fa62c9903089ff18545c743158c2e13fa17ec31505f91f8e32a8cbc8fbb16b4a9747d980de469a3e9c06f234108fe037823e848b01bc122424180de090231ac06f0c691f3e037915a8f9b01bc93f47af8b1e4baa3d6c2a127fd1e0603c8130869f) (ReplayFast.packedGroup 6 0x1efc85a87c11fca430c10a86c7005a0a743228fbf09c62b4491789f70a4607dc0e290ff1f461db4130814504b91b1e35c85a304be1f047f290c3083e0a747df946313e91b1635c85a304be194435c87bf216a1f04861802d053a16b47df86c5083e1b1a362c7f51585097e3df90b526462b6414e86c50ca2097a362cfbf15a63e0431482930d89168e35c87bf216a1f0486193230c52193c2d186cd15a600b414e922f0d22148c2b890ff0a3609840c2825a8b47193c31485a30a723eb2366c58f0c9e1ae43e086290d9a00b414e85ad0d2215c44fa81f7038a4762366c64f0d721efc85a87c121863e0431486c5245e0a44291869121fe15c4130851b030a00b412dc64504b51ae635c802c84bf27e412f8ac48d8f2b0412f89f48d8b165437f46b98c8a4c8c803846b156d142e032806108f90e3e804838f0ec10d5e037820d053e3eaa185c30b06ae2b32211c99f0a160a8c21189c90d131b643a891d68c93189c5e1463d9bc2497c7b945158d7236ca285c99f08462724322850b2302271a285c3fb0a16108c4e48645264653ac4e189710b5a528a285c423139219144e2850b136e267c8c083fb138e2004a75826712e1142e21189c90a16271c3229181133d142e21189c90c8a53ac14e87e512e2260c4cf820929c203945f783fb06ce1d34882450782ba056c283885f08ee133c2f7450782ba056c422885f07ce4cb2211c95d054a141c2858991094244444d580f908460ab474192551c2d142e90289c1031a0a941c58091055a3b7c6ab809d0136005402e818e8a0f141c90389c48a0f4cc44ae86a71382270c29494e9210e1e949de921512e1108e0ac89b6883f149491743bb8c7a1dc43b292210a0e107c330419182fa09b4a7e402d83221eb43f2911b005a423c52c8a9306cb29d41a0897917ee514438d42e7853a124ca66423b8b6e52920c8c23b0a16423c14e8fbf06ca083498e92db243653ac2b885750b0e0a8c0c8863f05ce2b5c56f89fd131614bc211878b06c10b9e106834105ce2e045bb8a2b137e14bc26d85b1038a108c36242e78682122c3a986d502b20b9c0a783b9078a0eec04780f707662c320c8c24d15c606441a082e686cb142c016908f1546423c01683651511142e016908f053a4c449f6850b15122a8452c8341078a0b9a285c29d1f7e083492482711f224d7c40e823e84770a7411d8629222508ee14e93ed2236423c614802d0a162a8c5ca8b47263a0fec8eb8159148a18c43a4874f0ea60a9411d90870daa4f2c0a78ba1012252bc588450ba11e30a40168c5106cb0d9453a44238c2e1c443b284ed0cc605b4130823e805b0a747df802c86cb0fec21142e782b23edc2454191849a18c41e28ae282ff363409b8c82805b0644847802d053a18a4889931102fd06460c8829d005a18a434885772226423c10a835d27da06047c983fb13160d0407294d10831064614e802d0c521a442bb91132622085484789c917222b5c1a08b3506ba0a4c072808317be1ebc51a402d8d12423c104802d172a099c31f908f053a0a4c10a8b3501ca1b1c5ef88bb188900b6344862509b60d941fd802d032218b4133863f29e10646344836507f605c431284db041208548478eb3052608ac0c886f90dea148c82b875f21be192c3248b1105ce48cc5d0402da11e1f94a0984db0a2a1bd40164365a11e2d1c31f86890b2a189426d8209142a071436f850b0a2a1e0c3a6876128da1b349178af3163e148c660836507a6441c55e46df8d12423c50a81c5168e136c2008b1f0d9a1be4016c29300591b362ca90c328da48bc579852324664502344d08f13b2423c4e4863f0412423c26d89a706ce1d348eb46658d261a54301924682ff2af44d38a1516860a4c59a8b7d1da21b84291852519821bdc59e86290c9e19d4130820902fd18be03191a8844706ec0e082228adf16cc2d68d708ad708cc0bd42d7866a0b5c1774569816e4d021c9c0b10cca19841c9919e8acb254c048897a8ac745f436c44f585361ff2278c1ab119d13be16284a5836e08fa235c6450db21d441fd84870ad215ac34e8fd30f79105e7d8869088231f0c913829313c90f2e988859f0c9e14ec86982bb21fd0b4e169856505e611221b2c5c30b3e1792174c59f0bd50b9e1738b65053a430c5ae82e916d6167c98e9079262216fc53e85fd02e248bc7ca8b1f0a460b8c2f28e9715960f8c7eb906708f608ec2528eb486c307dca1442e986c20ba42d88a2086c30b9c5b2829d2186148c2978b6f0c52193c34890ff0b4e09c45658a7d02e246e458f42e98b2a136c861922f14fa4b545108fc115950b9e14e877721860b9c5b5858f0b56446c5ae852529b62882173d31d20f24c4453e862f16de42545ae41418b4a16140e5944f003d038e15691f1267501162c7886c808319442378ed8804b05041b280e309de010448d862b004a252c973864d113a207c02292030ce619dc427852304c20a94174404588aa11bc46888f70c8e0bec7f6873f210e1042012c4ef02820d940718041123619042d9802511ee011446883f908aa08a607c90371f75076e05f8204808b05041b2804109de038c48d802511ee16cc32081db008a19ea0edc5230b663eec3e090870dc901161308271109e082415480f9216d00962d9862b08de19443858677109e09849088209004a008c37b82290c4e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44e08781128aaf172c4f6855713e51da60528d1c8ecf14bc29289cc8ebf00c468241179c5605146b641138226041c6f841098212045c6b94709804e1c22210c42111d113be13684ee8e9315cc2bf8382833b3b3c0ce8ef08453190c114474587f6200239fc731026e1e4239bc657089d071e0e3951a84b7099c0c6825a8e6338c46bf472b9bd638cc0a28d0e8e432aac86f8ab68e3b0634698471b831a13fa38bc271058d1bfe25093628df711bc6e346e58c4e48d20f1c129018a078a36cd1e720911b360679250800700e4001416782ce05ea358c57f0af20ec2349c12b08f9188e13386308b47018462545879d5e3c4410f8dc08adf0bec3c9873b1fd9158e2d690188a2f03940b88d9a884f0b8c5f18422883338e40a28d108817392c6c3821f1c810ede05b80b905950bc61a685c70761060e14e818284af1d5c25c4249855243ea10ac49d04ad07660ac91d703ab51343a94183a64600b40ea81d905e2060a0ecc5ad0b76257a0eac1d503b2102c7df92b70302085412441d583b218a40c1840b0d263efc99181d5005a16b4178c3412046122a0eac6b101ee39420c1c1d9081618a434885771f7e444c0c18a5114960fec311802d051a081c8f541838c524c8c7df86910ae6102c0ea83b70306076488982f1084625f431283fb041247ac01643b7a8b222ec078864f2a4d0bc61498215156603946bf4215852605c471f418383064b8413a867a83ab0764016840b03aa18a488982f1042a158c1fd8a4a85e3102c3148693099612f423c80f11c76394409a8d8683b30764124c40b03aa18a4889802d0db2158c3a883fb0b450766314869303b24d7c88993fd0492097426584bd0dc9097e2d68643227109262058fbf084d05a60b4818083b3097401682f10c521a4c124840b0a2e444c0ea86910ae615c49918699098212fc7e793fd27b612bc32880db20f605fc15a8283019218440ec825f07ee15bc366848885e318a4349824909823efc205851704ea060c7e7911327fa0754348858726461274812802d05e20edc20c86fb0b5a03da37dd1d70d9b1d443e19328883303dc2d687f5155e2c5c5e28a66876f108c7ce86f90e3612243a887c308320edc0c387f5133510664bf89530c8648a21dbc2e3083236d491b42498a2e18a434885770aea15c412483b70d9a097237cc40107f6266a37ac0b905911b9629086df1972088464546df827204dc6c946cd84ee09d435c84d707660adc0398287042604c235cc3dd07ae019a1dbc5750ae200e401f83b68a2b188c3138a92849318a488993fd0816145c7e781d50492104681e8dc2849300b4314911327fa102c28b8fcf03aa4c8c15b852104920a4c35c87510f864f2420842498c8a09244bd898d204e25520bfc17f194a39d409c8d8c82ff145409a817e8d8f4aa47b64557944a0ef45004517a64618a488986930a2e124c2ab84c10a360b322abd3230c521a442b8857503aa19dc328864f0cf6145c19783390c6e1b1a28bd3231f7e19ec31486770c9e145c328863703aa1a442ba85710d26155c87e805d059a4d2c0af9025099a4dd4363c02d075a15bc34e87bd205a475c3fa82f915cd1ae68eb85a3a7aa122a205c2710c521a442b98fbf0d264c8c11e85a30482102c697867b091a06ec2ab80191739168e304820f091a43fa205c23d1f72016409380190ca205f40c88065099611f211ec27125a208f402c91f483ab18a434885730816075413892d1047a016433b452199ae36e40998e7a89d73c8c6dc840f1e591066171874f0e9a1c7c3999237027210620eac2a30c52444c97c869304ba075466c94e11b7604cc73e84c11e690756151825d0c521a4c205911325f23efc99181d50d6213ac265846f097a0b1c9b885a31ef513ae31491131f7e1a442bb82a326464be427581d50d620a1c3048f8d040e19dc33982610582148c35c93e70a420b8c4c346b98ece29bc7c48a528d63108c1498a8c83ab18a434891131f7e13ac12e86930546102c97c85770d62108c143835d0c121ae433b82c10d8e075409b8e6a8d73132c25e86b90d8f32b4362c13519191ae60ea8eba8d630a8c314911325f2102c12e869109d61ac40fa8587005a16b45fe87890f0e40b47c0869b0bea1222358c6290d260a8c34885771f7e444c29185a320c619ca2d1c2f3099612f4846852199c604dc742451b80be019410244eb85460b1413b84eb04ea0b2431486910aee15cc3499519267e0a1c304821304ba132c260815d026219cc9ae854103263ba412c8e2889d70a8c31486910aee0a2a274cef70d623c2a271ce471cb6173c732425d8c52444c12e440b85463efc205818304ea13a2205cfbf054609c416282c7036e05f400c8169256a09021e3c2a900590b46328949b0ce5097e32794690a42146c19781e484bb124c349421584121ae43e090870f7e4c8c10a8981130e00b414e8fbf084619143128bc704ba193c1e3425d87ee00b43228629053a1a442c385730ae23efc9918987084616b43df90b50f821ddc84390c30c22097c130825d04b60614168851b078f26149e5895285a3108c3e889870faa148c94984eb0ba61744168819d01660f1c271840b021a1c22271cf3f0506397212fc629053a1a442c39323130e00b42d687c30d6e1f043bb867721fe115429185d303ea0b340a984b8842b1b1435c85a304be) (ReplayFast.packedGroup 6 0x503a395c1a903390fd641f8dac87470d348094373873a1e942e5833710e24d6c24281211f324df41b983a304fa02b21d1c5cb0f4a0cdc1ce887126fa4d6c7cc83f506e248cc24a91311c7a1cac7324373866e0fd41d183730f751e963d2839d086a10b427184950d1a055a439c495073921c61ce886b830612521cecc6f073a21ac438833b26f521c6435839d276204b442182ca90db0334a4a486b8fe60e7419b8485025604b416581210b963e6413e8e6307421062433c0d524a120ae7a18e27029635a21cec651073a39843358157085a3dda1cec39d030620aa421c27d1cc1083e8db820e8ed716443b543618b1e0d823f7c11d14751ac63239408821f1ac43f74109821e04222b5c1b90ad50006443800089e3070464d43078cae0c1a229c6191725114605984f0873b31bc1ce84371eed0e76228865110ce0e841ce8453080e210a433c4752216194420c884f0cde215e13e82ca909f10640ab827d085a213a421d07b1cc5201e7368e05028a34e2228c5cb0712201c328884308a210dc20d484fa1263a22364c6c91e71210e2558f76907347e487947cb9e323d0c1278ee4806f00dc3e543f38c56153433a4389866e0b5606283f283e3201c0f8838905aa4a92403c0bb1ec51ffe1d790cd0fdf15fc2bc83b28fa309441278e008f5f3c6471382511e851e967b6929d1e151d7e803900f17f9083e0b28197041e08fa2d4d3a50659142e96185d4899f4664145438181764562012c0250b96210c43340259086009409393ad0b960e0435387af26be138a188c33b1d26154a08bc271059900968de88430b9616a401280bf0f4a0812012c0250b52172c42184cf06224af41c086a70b961ebc08b44cf87023dda188c3750ffd02a63148690804b00941c082b90d5a15ec2b8921d26a616a409581c3099602a49e3837e81530afc15c92f8804b172c01283810d4e1ebc9a98839038500962858381224a15ec2b885cb0b523fdc26780bd0256057c265847706fe0094043917b002e153495240258a1604ac2d480bd02be0e042e58ff7099e44942bd84cb243a193415b857106fe1a9c32d802506aa0c4495e80a88a17495c2d440a98ebe11dc25887fd0cea02a42858f6d0c561f4417781990fdd133e19b84cf25451f4651e9421014e02cc6a045a9a37a16a442183810d4e11ec02d87d1013602542e48807224d1f463e8884308f6132c42b47d18b52210ca4a812b26a61f422d4d1bd070216a4421884f0b96219e3d2805b0409215e15680ac909f0e0435388430b9611ec02d87af0136213c42b87ff022d215e8dd947f09a9213e1c0884308f6172c35387af26a620e23b3c7670845212e42586aa805700ac73e47ff866e13243ff45cf8b9e1fa240dce3d10363622425c6ad0c1209fa362c1370d8921160c1849890870e04903483989961fca3e4cd810f9238d21e1c3c31cf91e0e1288e268b9f200c09987fc8703173c26282ad09420e049a886a5a27602b22e7c6a508f5045e3f481170eda173c3c146a587024d4441c84c509424cec89d86a5015920fe0998cca90774e9416548398c9a0ab4a6147838f063a1a3f7c01110691f469e38388870346f41c084c50fa21284940873e8fa346f41c087ef098612f41c48333094213143e8809d0e7d0e061c083370b9605d47b183a108f61a4c9448183092a1062419c1351ca50e0692e8381257a46f439f450b820e044470643818a1605d42e5820508f6060c1c087ee905f09ec939438182ea129c41584950b920d3419d83810fa25242415c4950fe5208e24a942c90431254950481f8b460b3240dc133194520467158e090b9e387a364c5cf1e8d02be05786c8901b385c702824f1c19002605f8008900f005ca8f4801900238f2401cccb19de173c67348019cae051c6f7448380a2013424147fd8ffa36b23ffc62f09051ff66f285cf1bb51fd66fb8e7304a639b23f9cf6b1e12173c7bc473f8e7e38f23f7c7ef097a39823f7c4931cc11fae19b83f48e7f34540a28dee8a8702e400441ed8e7e3a2a029c54300cd0126029804903da3bea3f4ce8f1ce108c611891768fb7466495c47d79be6052c68f40dd8aee03723ead3c10f8d1f461c4801706a2468a3c2ce390f0a393a3e5c0331c311f260998c9c8f8f15cc2bf837e83db07b4761475f80661d7a3d2c0650f49016e02f805b09011ebe19d855b0f4b01842404419883237b239fcdd91b091cc639f8731192a35e23cdcc99026635f23c9c065254d1e468b88bb522d62eca3c2c13719411c166038c1e80a7014c02446b188661ac208ac1150e090cb63c2832d1b211e1666a8137026a3222196d43519510c4619683108e570564395407780ee02723adc75b0ba90deea94837b17111dbe0118027004232120d9c17b251a06ca3afc0370ebd1da612882591d950c6e18d8768836315dc0d84031806600c2057c0af0edd1da67198d0d0296379a364c76f01661da20b4c169030206ce272861080d306cc3648068806300d40188d028edb39c46a081451c1102b64028d571d06051470b40a1815a02846b0472b8eda093218dc72b0292051c68040b18d5212a2054c0a91ede0c6c7ad40a9864a0c5c7b240a3814602a405680a718f102a665380a11a39028e05480b1014631f23c1cd61028a387a3b8c039016a019a3b7ce6f1a2e34ea3b6c52916e51dae86c861d24ed)) (q (ReplayFast.packedGroup 6 0x1c845078b37054a411a014c0291681021600091110306194404280012222060c23a865126760ab42b89309281a10dc24a80ab059619c4337856b109e4ea495e81f0815731641c480bd254102162e0905d0dda1684a8285eb086e0acc3359117092a213a014d11116160a6c3248a9e80030a4422a822b00020a6c04280ab005202bc2f683b90be22ac44ce8a690696020c44040af805202ac2398651045602140a1829b0002115429d867125c2060c14d8291093618f478c8eb9043e29b423f896a805302ac04284730ca208ac0a1829b0522115430f80af0bda0ee401481610f661ec438f87331f6629fc3dc8a4e815f02ac04284730ca208ac0a182f30306126c14d805908ea196c14884550aa214ec33892e11b32148c31e8f191d72044410f8195015d02ae04284730ca208ac0a182f30306126c14d800100b211d4188819b0bda4ebc0558abb134a29cc599808302e233a465b843724f64c9c6498cc304a63342055c183275e1dbc14d84550f4a08c40728dab1b5e377c6e48c8903560c84055842710fa099423582a703f908c69d782bd04ea0abc00180e51d2a36440a48cf8833711cc328822b010a050c0c1849b053611d433592e103362aec4d28a731666020c0b88cb72a32495c9fe92bd0831066e2398651045602140a1829b0a76148c0c1849b00020164a4e8a5715322a44154838e810b0a6c000822b052211542d08caf21a60214118819b0bda0ee42f8899d14d24bcc5918ae914163e6c0e29452833708ac0008085033608c62d090d3195e060c4d28b3b15e253b45094085845616848698caf0536194402c847508e60a4422a8085046217b41dc83e510d600a41358275055e07948db80030092202a135c6750c5612ac0b087b31bba03944b78a8114ba27842cc875484630214000822b033711d4239886b0ce215142a88caf0b42060c1488455033617ac410942d22f602f416b882f0595066e1dc83e50de5058691e90d9084502be78c8f091dca1cac13580350e061c1c36b819b02c207443b58ceb05c24af48bd80c1017a02bc3614085845616848698caf053600043288059030621ac0428641095637740728a6313d20a9ca5340858536060c22a8a990c922c12014c74124490006328822b00b2060c239829108aa0a6c2cb8029093602142f683b9275e050c00089a714ea2af459a85991f36020c0b887b30e3e1b8c49f8362800308c44c589790fee000421142318c3e48f43d987b10e3e1ccc37b823115262964171808306bd08c65f185f915ad050e315859d04624d1c1f940858306126c0a189a714ea3e6c85780848287151497085230d061fac3f0923d0f6a1b3c072851702b2050c56b4029830608ac14d85970b4232bc8698029134e29d459e8af30b323e6c3d98a150eab0714a4240858a4615149178b34805308ac65781830536165c328805908e600a42f683e5010a001c315867503ca003c2b5408587720a6c23a829108aa442c88b8085137e25e44cc80e502b233c40488964810b187c91e87b10f6a1ccc37b86b70eaa17e40428a888bf303940b884150bf20f023aac08516ed00a623a822b03060a6c2cb854500521d54413885e8eab168414d83e50bd6208c4f58965146a0b7c5fc402984560a6c657847308ea151497085510b42434c0ca802910be1fe404d909f10aa229c49a809102e23492014c45504560a6c65781830b2e151429185a121a6194402c83e50bd6208c16f8fe1254a0b5c00b9273013a09ec0148979133203941528cf48053187c91e87b30f62430c39994570052039454945978ca201645a48aa51b7e276c41f849b15ca165c5f193af0ea920fe5a48455195e192458947eb94b228cc5494683959e28cc5bb459795ca2d2417989bb172d08ae188822b0b2e1a0c14d883e8d0708ac2cb865100b21faa2cbc18306220a4422a8ba916862b7c30f85970d061ec439983fb082a0a6c782422b8ca20c44115829b00b21fac41fd1e314de26849ef8f9a8a7b082429e47eb8536060c1888a9f168203943f582b30552370407b8dc28fd7060c5a080e516fe05646c880f71b2508ae0c18311052211545d48b430c3e0a6c7828aa113aa3e6c3d887330dee00a420a82df0bf208ac0b68ff90b4a488a3f0c98b1466108a390d2250f56415c60887208f730b8c85547a594ae43e45484231800e18ac27c823123191d9e2a2939d10bd1bce2a2885f0be223fc44788b50fc2165429a45f1896a1bcc3ab85f30be22352379c7b909691a368b0890a8a87005c952942c86230a7418843a387463a32279c0390a8513961288db086230c4415d82b10c6610dc24a87ae8747378c0998cec873b1254a4a43738b1641921b8ce891c4a05146b3431186e221cc2e5831118760cdc1ce86f309be138427281830542060463a90bd0ecd0c462e5839d06e24f042ff857309c221ac188437186e60dc4095887127610df672b8d15029637ba1b8c37106e621c49d8812d10ad0bc618482f086e30dc4438935b011a172c1b9839d06e221c4a24935b06f20df4439868d0542021c00a940486e30dcc19d88710b960dc4a2484f3276201842ad812126b61cfc731809b207e05ac112437186e20dcc43893b10b960484a24935b073a124c2d2838307461cfa1b8c37310e24ec42e5833b00c2156ca24935b073a3e643f5903f0b4a0dc424a868d0542) (ReplayFast.packedGroup 6 0x99c544422b90f20a3a0b4c29d092a05a20f5c169095632bc24b41958046206a0b4c0231cc101ee5dd8bb5183204e45ec406980f604c2011c069004618342c08287053a08aa03cc83d183d01a6011806b05be181430584df0bfe0ab40b48069095601e40ca9517056e221a0cac02300d60b7c03482ad095601e413e865f065101e6a47819480d309f44488820804701a403c91b503d60e748d68023040b030c1024023804607ac162439f8f360a5c411439da0aa40940ca839d0956523c233849483d701e482a8069204a0ab414284ab03d6125488d82ef0926169c1a68383073e1b6a0f5c1eb032901e6011806900f2145c32fc87f0d89145e0118329913a0b3203cd3db204a32fc45081950b4201e400f821303d60a1c2c182c927460e7425583d3291e52f424a832908cf446c177439d8b4242449cd88a3114907ae156828525b212aa0cac2e7092d040e6eb813919c902868da905f058901a601188910c7a008e14e8495073a09f401187ef057a1eba011c195073a0af415f91b520aa09f401190910ab622ac03487f30c623c647b9865f1ef101a613e91b520aa0b944154023873a0af415f91b520aa545c13e8f431e3222ac7b985170232040c6f08ceb1e1235a47b58023014206a40f5832320da01a443a874707160efc45484668a2f0b943c1419584fa0a0414e8195114e125a0cac39d057a0afc8da905504fa227c76685c12122195492a83b5253e4e9c0ca80491086145c383489f873a4cd41ce82bf04fa227c3f6882a873b317414e839c916f17642ef8078906720cc6c447498c6247f43a448b1813a543404d43b58bda0ed42f548aba6b6300a1cfc39f05a922a620e84ac914f4b64452c4a7273612aa451d48f069a3f1c1b44895912a394a450c5c10b8612aa44fc0c50bda0e2405b805d00be12ac25487e7297a16745ea48738b4e1a447df85fd0c02113c1cd843b29191cde24986948e0f1c1c79d42d186121cda07fc651089621cc226803f05a203fa3edc323214a1f6a44ecfcf0d89226e32886290152000433b489984b23b3a44bcc5d0d89225671e81371945224e2f685eb065e16fc1864891aa2e1daa447d39f0d89223628688290cf5221e86590a3151520ce4198e3c910b4e94362c02b0d8a32b409c8d94910312542f8487f8b4603a2099c1331c6d21f63289391089d21ee7578efb03a2336a43cc577218921de2e18b4f0bd51f464b2818d139d1da63b487d11c151426092850882271c0c0ab41098212044a43ac1eb03f9215642a8e2c90e717f4300844c90e33d9c6eb840f1e9d1c1e78b82511c4110e621c90cc8227044c383810d1add04ce6c18133193d21566bd8133192d0c6618c831f1e91150623a847300cd014e2a08052909f06ec0bd4843849a05dc505483f8a5214bc516482f97f60932413c32309ed036607880ef24be03623edc32308d11d6605f87da83bf05c42ca81de810b0efc25d87590eae40b4042475b8eb612ea12bc8d504ad0d667f58bf682770d6409d4823853225a20e3c345038d1f8624a8f328edf1f843b747a58f4a0a6414b89789043317419643bb8a520eea405c4dd0b6e37fa3ffc16d15c11fe61338b6c8fef18543108a788fd7192c61347e1852e0a644b647d78c2a486216dc2db26cd0e161f185a107091ee66488cd28f4b2a9414989da8f37298c14989968edf29ec14989b28ed733ac79981391bc10dee1bd94308ecf18e492641e780ce20b40f347558f7a1acc96642178eca186c2c4852f042e2f1a3a4c17716490eeea74941706c1092ea2e824b077505fe074817e8e83171ca1346df8c1219da1b6c545000e1bcc33d40af83ea02ba1b3c7bf0f7a47cc1b340c18f3638ba038c08d010e030495c836d0b4201c41bf4231846217aa290c6df0a4117c62f88f328dbf1b7c6558135191515ee2ba857b0bc91a4e19d86928e57385c390cf1504a63b7a364c6c91dfd05be0b790f08e0f04240898d8e833f067c0d48ec48e0701ac16f87488de706e40bd46ed8dda2abc22e8ac685c339541708d108d8f1b1c74645498a92151c03346ed88b6115c55c46d79e8a051c71446839aa638540a28e8086d70dac14b829912dd09ae13587d71cfd0dae4de8293150d030606093af23320daa337c4a91eed198ea0d8b848c9334a46fe81451cd118f679985f99d1604dc67545f19d1604d46f045c58c3e29d22cbce2504b23b8a2b5c0c12505145e28b845d08ae287228bca1108b6282223fd1f50c123e4216ec33106560b720a8c61502a111ae31c90010cc5109e42f867287c30f941f0806687e7153c3b3438f9a42052c6fa43898aea15ec2f543698b860f4ca648cae81174af404593af00e20eca0c5c65703150d7e2e182e8846316fc1184321aa261ffa18bc267150d08c61189084862315e42b98c250bc90bce1fd915c85c3052c6f6426b84d6051c0a28d5084d7384c0a48d0684cb0c5c18e8f4a84630cec19b85ec81571684055400183060004115c49518dd087e12a89b883e30feca6940018306000423a865108e60ac40f880b909e6456404a860303960a3a0f8c001057e0ac431984370159066e01d80390159050e2d085ea82230da42f540af8b425282055d2bb0bd502167c08fa4805323543ab40018ca2060c000808500521bb42488842805344440c183110522115424d933b055a1714a0681970052))) (q (q (ReplayFast.packedGroup 6 0x118454a406198e601ac030812480d70184009819e80c3018425f8c7280c302a403085730bfe4ba2030cd8b00da018406680610d2e4af45e6406180c201e49d2801300d60b7c2bc84df0ae613842f58553187601ec48c801309be1384a96407b8026138426f85790ae617ac2a98c53184204d45f6407980c21604306828c80c30184036c70309310186009806d046a01e405f937900c6018418881da80f3004c2bc84df0ae613842f58553187901b626b80130af2137c2b984e1093201b49d285eb0aa630ec07b406d8b021834058835500da01e4258801300d60b7c2bc84df0ae613842f58553187618c45f58089230a069c03d8035122230cc61c407b8026138426f85790ae617ac2a98c3b00f601ac01380470e5a0f3c63341258bfe15cc0a0410f80d60b7c26f84e1185a1a32000c46f000102c6158828e815312f463940898c0a182c26f85ff037208cc0d9407b846e306c0598c1480f301ac18e831f18c501b69698c1c80bf2bc459d874b1639004e036805f002604ac885805f002604ac036921f00f215e42b985eb0026017c03686050b02183426f84e10bfe46d47ec81430ce901e6009805f00da000430285ff057a1a4c33a401380be01e4044807b00f2004c02f8a4126be303a044c07900be049c009833700da000423e407ba6be0e72009c07b0c0a17fc009867504e2043a03dcc7300be01b42b9807b000202a4440407b80da18142bc808900f602c43c8401398e6004c02f867100da01ac16f857f0ae604941c181951136000424d835f0e09065602f8013024e0cec036847c824b017c093833b0ce201b430285790c1a137c2b984e10bfe043c1b7847d001200042f5823f03763f62087d25f00bd004e02f806d0c0a15e4009807b0f220004058c27d0161004e02f84330ce201b43058573011210dc44d878d002612543ea408980be01b425392bd021d004e02f833b0c0a15e42b985ff1aba493c00485eb213a4a0c044801326922f32089c1bb047d017e8a1805f01d309c445d405f8c0a17fc33b807901d2017c02580c510d2420a074c06d0c0a17fca7a867680f303a403c8195181d03a60c1849500db31cc194806d01d212f41bd8c0e81d318142ff86770226049415791f501d1044e30285ff00da0ca4305807b00f21e4425f8113108901b603684bd18dd01b603682af8b02183414685ff0c0a19dc157828e80db0ca4193806d203617fc30286730af215cc9d285eb213a43ca193c6050af2137c27085ff0ce6136433b8339064e15aca81914a873b301c600437b80f20d7e30285ff26be50cc33b43298c0a17fc26286770b02183415e8143856e0a1a0a0c69109290236194835f0b82050405f808d0b424d520a0c35f0652050400c806f033e17041bd814320f20e6e24d8e6086f70d7c1948141148239820a0c5c1274a506c0a0436f801a0134075435f833e00640379079092a398419486cd257a0064106806f06be4e7c25484ab092610fc1b794bc86bf067c2f8433181263f7a194c19f003201bc83c8495033e18f218cc051009e14c203bc5c10b420c5c8cd8076862f170c1d093970bd50c1622384410fa50b9695d83b084ff176473c422b8ed23d0a112c80d04a22262088c5a102221612102c2030afa15dc41685490bca0cc4a6041eb86460c620cfc29b0031008e067949480330064011860d0b02067c146941b0af215cc9d284e109be43cc02e805f0ab217a4a8785ff2226137c2708c5721962a2c14b837a832b01ac16f93fd28361f1a011c0190046067c0b4866503d6180c889819483d7543c146857d039646643ac936f2401067e14e8168833b067c0ce4195a4ae0234a179200829338f40a48d1482d312540118e60828317ac2d093fc8047006498b802281db1b342f840a19076455405640238032008c41c883a8047006413e93a5240243ca00cc0190046304a04ec09d04a2093c6f4409d9bd6094c7224019814231a400c8023112900660508f97013a008c00c82ad06360ab445885c907420ea43548609051e1dcc8fc83b680333e5c0118e6101ee20040118f9724be397439f829d05220a8c15782b1116239341d084e3003245b40b481590fe9006600a80192a160252050c023014203b4156923a81db06548da80a1235a02740768205058903b68da8023256e063c82a815305460ae4076911b0cca157425584a901ee138c945910b05ca04ac43940ed8ed603dc0118e530f4a0dac2d6926507720efc271839f0ab6037e81f84a88143065404e82bd004639348da82b304220afc82a818f0f9603dc06f91a50142084c13f40df9cae09446f740a185ca4954223844509c63aa42ad40778b0a089403b409d81421704011908f1d9a0ab42fe86090c0e1954329923b04220a3c2bb8583039602740f59055236a0afc92a83b501da179c06f910b0ab201340a0849b05c107ae0508023055a3b34304828f0aee194c91d85c1032a07ac15d85090bcd07ae7cb80230422065c726880d04a21c8204ec09d04321f9c04a4169849a197418b86850f563e049078328814312a40118169256e08ac0f5828905160284304860f0426072c10187ed1806057c227804d003e0c1425541eb80464adc8da818f20aa0ae40f5835f095507ae15c81ea86bf170c88d835f20f2167c1cd85fd128e179a115c02302d22252076c12301da442c109822a8653) (ReplayFast.packedGroup 6 0x2252035c3fb263a12243a887c302c2060c0ca80e5263a446c14e93ed00d6097c56a923113e9097e14981711b2e317471f419594aa18e491489dc82c3060c4c486392452254a092c137024a1eb40b0829d111e20ca0b0c29d1176207c078412589ae446c2478195093a00b43d68183024a18e40b085bb04be0aa434e87bd205a16ec31c840905f22a9a12fc02d01ee53940dfc7bd205a3e2a0b0c0f729ca1ef48168f8b13de2774a9289f4824b0aa431885ad037e049455c8a5507f60584322820906cd049632285ad0d3a1f043929139024a2bba0dfc64506e90656247829d005a1eb40c18645032a16ec0df82a70d3a097c1bdc7bd16f62aba12fc5bb0d3a1ef481691050bee1be20dfc1bf032b191412f80f70b5a06541bd89f1227228220cac2a3032a473416493a310090dee80387bf216a3e1407c8aff13bd097e154863113f6287412f8a1086eb0aa44fd913914210da6156884a86a745641ad40138bae17742f1902506a6004c18e828505910d7e8aa8328866f035486091530f510ca642b82cc864f0a6c164401380264aba13fc01304fd0c7e00988b68223004c0884077802601da046c01301190c7600994928633004c21c4071802601c20abc01302ad08f6009823c8433004c10c40598026016218bc01326a90c460099518860b004c9cb42ff80264b62172c0130fa5036e00980da8473004c11c422f802608ba167c0132665035e00980d684c7004c93941f180261eea0d9c0131fb5069600987808317004c2c2416f8026184209bc0a9093212fc1ba8e8d074633b409b8e631e6a0a6c62e410f84da09bc42940b18026168425780b1069a4b642e18caf06d24bbc3ac843b01b902c600985a1095e228c2e18759195d02a605484d70942127c156810f0162206c72b8105a57a0522058d04f0d4902a605881050152135c24e816f0ea21f0c840416f85f2475c5784105820a02c405484d7093a06cc0a0c1410ea21f0c0b0c645241248a4502414185f2475c5774105816202a426b86fb0e160dcc07b8041020a475c3a887b50f860584904839e820b082c1cf8aeb188627fa058c4990162041405484d7093a004c5a48b1321be1d3c843874d175607c4037829b060a083452393ed087e01d40b7814103162e8c0c6880682832eac5d481a502822e8a0f8c6f716922a9413382ce834b004c32b806f053608343e993ed10b212dc0d2843f080e3aa4928851f250a4aea082c0b1093202a43288b4907f61074258870b0df62a946df8b130c4e0d1486f81f10e9e1d3439287330dca1bdc5a48aa50c4e0fec10491e1174608d40828ba8846b16849904105863e0d146df8aa50cb6253c5a4810508d21d0c3a38713046a184c63f8263059f1e9429e4235859e0bfa082c013020a05547ee8d9483b70a94a3140b18152135c24e80b103b608d48eb82550ea21ed496291d10d0a03dc4bc801300de0a44182820d27da05bc21f807503161f44403423583b62bcc17c87510f6a48644d340b181521c2c37d80b1008208d48eb87510f6a402c8e88a92816302c430f91d70ea21ed496291d1154102c65a1858b016108d60588591166902c65798a7505f23fa43ae40a9816202a411a82e5163a2db48eb86390ea2535450f42e58c86433c3a887c32452290c3ca8a12846b06cc11a8255136206fc4b0423594222c6c0dfc2ab104902a60df80a90efa2dc20dfc1db037e1d443da921913b226d43ca89a683b7185430f8b468163004c24c84d7095e02c42d08caf0b864c843ac88a2837f475c8678b1e816312640ed84d7095e02c407b81bf0b5a158c58e8a7b07f61914a5141bf96e22d2455284010412192c3138a2309121cec3a687eb288a2e5c8b98ba281630b9411a8d2f23ea0a6c13880b1022e4b4419a81bf14bd076e26b81db01ed0b961a682351a5e0a6c08b80b1037e0c4481293a30d9a4dd41724311841a0a342d1851b22fe03720edc58b06220dcc58f831722661e240ed4317862e52ec58f41db9a5e47d431b81da862310041888789205a1222188c58b0c960c6469781db8622076a18cc58b20ca100418b87ab20ae122218bd2c525821712188c2a3046a0a6c08b80b103ea148c3af910d0ba5096e00985c30aee160c12d42af8aee15f42f2425b862e0ec2125c089051d08de14d87d8808716ac0214235853611fa119d0570285076e14d8716836718e430a8f8f2039069e82780ac832b538497c87308323185496287b10eca16ac294824b09fd050e86782f909160d045544141a9d2291a092c3bd237d047e06688b10e7d043e9a180ad09fa2002074c5ab29cd02c6074867a81532eaca1c8b488113180c36f4081802619b408f406d841201b203dd2410e0101e632585fa80db0a9c12d406b83220602030c5a91cc1004e0098c6e807b0f6c257401380c2012c026803d0026132c0af403d80c201ac03c804b0016021c036401380c22e2c0098319007e00f401d84e118da2ffc8b0842118c101e60098319007e00ec302860b09be138404084830d8223d447388e90a4e31c2036c06b00c2004c0cf8cbf073901ae0098061063200fc01e803b0c0a182c270806b010201b426486c11a5901b6030806b0c161814040804d00a2004c24084d680d712fc0098061063212f4028831100d630ec01f803d2042043a035cb8b00260c6401f803b09be13844778913124e)) (q (ReplayFast.packedGroup 6 0x107405440bf800e15141a7846f0cd219ac2658059097a14840ab8e62803b0f8c0559377003a4522054c1330fb61f22028c0a909b1013e2058a64808f12cc679840f1ac5001e023850721520f8c2bd8007070a0134027805122fd011e85483e30af6001c1c284d908f211dc023804f22fd011e85483e3000e136423b857b070a16841bf80bf106a06dc9d482ef002e43da007ca650a6a29d2003c0070cf60f8c13b8046800f0f8c2d085e5215211e423b85ef04020044007836f22fe4aec1778007271e05ea023d0a90b42179402393930cf602a40de80510022003c8bf827125760db41774047858244a201bc67b05821362013c431085e1014203842d08e6194423a84f3000211bc20e838b075a15d42c1834d0d221a3c2488f6b1e123d847aa8e27006e099405982fd004e1c6418a8199008e041c0858de11e3209cca0e431588ea11cc01c87710a8233ac05b8a8485ef125c7b5429f81ae42ea134c4910831091e066873e83f3049426941dd849a05dc057416985ee14ac3c74161898212f409b415180763b02057c0af1656423c071c99d015e2cac0718151164a10340b4933082a3282c0fb8b290532038c53480af16560ab40e292c1279e1ecc59086e30eee07740178361156205b429185a509f64ea42fe8169269e091a071cb29015e2cac071816102a22c920b0c0af16560a6c156939b092a2c548e6951c815f282c15592f3015e058459281f914d2085c5948f9f0eb9085e14e94cc83f3058459280af03f2167c1bb41f9941616ec97986bb165105860578a0b055616ec0b0829b0d424fb43de902d203a2ca40e1c3a70f9a0d5a0b0ca6914160aac2dd88af11661a843e087bf0f7a430c816901d1652060c88d824d164218e418a8217258e33fc7d48269035210040fc8826815f282c15585bb092a124c4128f9d06aa1d840578a6903862c940c1911b0d42093459087bf0c720c5410b80991f5209a40b041c3815e124c24a81c30f7a40b417c8ae90306006488d9402815f282c1558825162a124c24a85bb053e4fb435087c10f7a421c816848905f2122c1fb85f515d215b417294af0ca22c8c126818d0db253a47fa8523015e2c920e1ca0b055648a4821863916460f2c1264151838609340bb8b15133a05440c88b22848f1eac7c087b3210e09340bb8ae906f630a415681c3094e091a1bdc9cb0499091e126817703864aac58a93bf1645070e1268177055a22d432a84f5211e2ca4417824d0c2a19fc0e191572581070e1268177105e05a413392ab28ba2c8a0a8c2ad255609340bb867f162a03e424a8019033e0a6403d8e0e80d701ac55481cf15960dec904406b93e201ac56281c3149a073c56581511592060c563863922362abc56094cf2451070e0a887ad159101ae4bf815115924c7452681c3155e4b3c0e78acb053a446c0728ac12202365c078812300d5073e0a8908f159105460a88acb0386073c56282ad1d9a1bfc848860915520d1421c91ab048d10e65618aa90536083c03a89f101220a9438e41cf839e054456582ad21222b0c21c8ac7087e09841338a4d08830a6c8ef8237019e0cc221fd40b13e110e60e1815115960ab437f8025243a2aa44f8809102a22b2c8488ac30386219440782a5031a34c49b09253024a13620e7c151159618543108ac701c629320a8c645039e07d44f8922906e62b144bf81c50b76166415487c11fca07bc0c2818d1586399c0a88ac6872b0aa47f19208839f25fc1b98ac50386073c4f885bb038a0e541dc83db0bba2aa490487a3012253b43e0818515861c9492c851c872b27c42dd8373158a073c2ce8ac10c3a25fc2cc82a90c8a17b42918395158e1d9c8bc8291052a293410687ce872b148c1b98ac5055214ec8f48ac2839f25fc4f881c306e62b1486a8aa924121f047f290c30b7216641548395038a53b429187a3239e2b0c0c28e6712b62b1c5608f5d039e4fc21cac1c321aa2aa490487c10e4a02442dc85ed0bce0ee42df8395158615b493041c3838610e4156849713e20a947a1443983860a8624b866e838725fc0e18ac503062b1c8478acb0b1e10e41508727158214bc31c94eb041a0a8c3e785128873060c526801905260a7479a41c383062afc98e801902b23a340e186ed1ee910ce15386452955095e1fd82568843214c41685ea88130b0405643cf8b5e1de21dac3b508c228dc2978a38876f1d5482643b5946220fc517425f80de194413891f50cea11d442f414188da11c441640d1824a13241ba847108da17bc291882d097a115412f867f093232bca8185bf01a2185431f86610f3e1acc342921905220b2416682a324da157c037820d13320c641da8a3c81a30edc0a08a4516222e8406886ea876f05045a343b5995e44ec73143a3897a04921bac12504be016c25e8374874317b49b8832886eb46f41a9c3531cc5097e092846f04be11e425e8375004a11541d0877d163d0e862c5802508aa0e841fd861f0efa29f407294bf0eb90e869c7839da50e398a1bac37304bf097c09284bd240e11bc22a83750efa2daa1bac64506ea286c8e294d709110dd622a877c86cf038411b4157a41a055a12fc125097a11e423b84c9105a17bc33883291cc507862ce81e10a6e43542a38850848f25fc7cd8a4c832b194442082e482c3100c1234125826e0494247931d053a41e4301950f112e) (ReplayFast.packedGroup 6 0x2ae431c80970a6e0ba211ec1f51572079c55e8639024227bc11e8ab30a6e52a4174c307154d08f60f38abd0962292c82487c1218608f482487bd0d66474455d423d8242292c2cf83030a4608ee917897c83cf048432b8ecc8243048455e86531d9904860fa8ab902422aec5578a4b0c364c62090c1f50b3e08ec002815b03ce0484005821683cf085c26481248243167c002815b12fa292c2df82e925de135c88083051566048411e4005800a16fc0f3805d072100162df83e7000908ee5578ab9015e11ec00c910e84732adc11c931d157508e611c865703ea2ae411d8ecd157908ee32b8be105c908e655781f515721854037823b157a194c2998ab30b2208e48b7423ba3162ae211cc67f03ea194c88180af08f612443768f7283eb07d42068abc83eb0f2c55d87b71cce4db427c8ab30b2218740b2897d0336292c14a843313dd078e43c81e31a9d07ce8438fe50b8619042d981c5054e063411d86eb03e607bc17a8523011e07d41f785e882ef05dc0714003893a0c2400140bb8afa15dc05d81f083c3001ca00940301a2056c0f041a985fe0f4c05881a901b9002e00582388747002c1d141f9801607e2028c00b00a100ee005803a8743002c27a416180160582068c00b01a1097e005825e832b002c0ca41e180160782087c00b021d050600581408723002c210437580160dd209bc00b026d04960058124840b002c10241e38016078a029c00b00a50e16005854083cf002c0f3437b801615221bbc00b084d0dbe00583e086db002c28340978016025a1abc00b176d0c8e0058808862f002c38a431580163bd2188c00b10c50c36005885e835f002c0d742fd8016214a177c00b10810bb60058836853f002c41a41e5801620c206dc00b1059007e005801e80cf002c033404d80160792025c0db066101068cc92b08073160c1d8400d8956112a005ccbf009a012c005815f0071002e020829f0982003400581311cc10a7e005800d0262398a139c4c7099a3dda132c4c509963dda12dc5c1031509262d6850a805300a425a423d82e219220bcc1c502f1071e0fb80be836b071440540df8b8e484a05cc0df0955028e2dc81c6808332fc01cc0390145009e2d794b88007195c2e3903f246651a40da833b000611c411e86b900ce436c1d680b90711000e00182ed024248cc9d8923300060bb4090866b0621000e919833b207e06d432b85c728d201049d880670a7610c401383d500064a2c1ad4041886218042e38041075a464c2ba82488083367c30092330082159c2ee8249a23e4012020c6012466512c317834d0b4a0102013c601004e0eba11ed233207e06d432b85c728d211bc8938471245a1ae41d68afd0aea1a040b286010a0106a621d825a82af279c11e8019049a055c15686a726624d8c9848975152e18c45308a79054a0bec3774157849a056400c8849109a2a8c15585bb2a463a347a292650eae0adc15c84b91e3602fc08c81a901664dfc0ab423d847a279c15686ff14c202443f18a7921222a5c17d85b50d7d08f65518a7113cd08e626083a2846b1d3c3e08bd3090d06b60d481ad0ba5015e2828056836f469492a80d78caa035a0d8c29f087a46f20cdc29b04790616a38867a82af0c8c08c86c282674af444a40bf9c8e3c2c7848185017e39c40ab8133092a124c14e908f0306444c25488ab0755061605f8e7102ae38242b48d41029604cc8da93db1f8a3bc40c782531d8905ae32886771f0614320abc1511c8d04760a8811d239603f20a8c0d5234904ce09980bf1ce104ce78584c11e1104260378238817f054c05f8e470eda4af427e83f4817f02fc0668e4724a20fd205fc0d51c8d02f61c88d088083171c81f818b207605aa01fc185031a40fc5cf403b82ba056c03340378bc61362009c41904fa5092004c46f0ca200242818601153619ec00985ed07ce0fa40f24013802611bc004867b037a19442818601153609dc0928853006d004e23780090cf60b0423780090bda131c05f40098306001c24c846f007e153c004853b0aa2141c385805100264ebc1f4885303ca00ec06681ec807f0f6ca20403b90fa04bc008d4230619002600380410a4611bc0a8905b002200ec328803f089e0fdc24e853b0012216c437864104910026237800720b6010429180110076194401f844f07ee14ec00482a3220a1d3c3a890c30f86410c4619009121500260cd846f02a200ec01f887d09820022008c88311ba0d0c4914009807200ec15b8cbf05c1001e2068011000e0f8c00486510cd202c408484af09ad02c62d085c3062e32ba004c01100120f8c9c980b108260142058c0b10022001c1f18235017a04cc260849d02ae50b40d8807082af15147f083f305ae04743c641338162002405fc1510a0d02c600483e3017e103405884d702130044003815b017a153c2a8917a817f16841f182350012134416c877b07c60024268840d095d002600880070aa2153c23c866b08de10341f180bf0e2a002465784af0742398a05fc40d0022001c2a8854f08f21dc4237845507c6289c25780bf0efa222a05fc03f1479028e01d873e80234e4c32d80bf081a028c0088506820f0a945034011800e151432d939307c602fc20680a300224ddc06e80ab197e02a615c82bf0515028e1f1805109ae0dbc1f18039014600ec0848a2706aa172c25884af197e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c443f5922f290e2dc208cc3fb09b614bc409410d954203a48eb87510f6a425c0148aa481e70d141e740e994ea02640148b49134e16443ae8bd70f56148c82b90cf05f22c7c5799233167a14948338b4281470fec37240998146026401687a501d22af44c5825515c903a62c980e907f60b8c35a917513b503a646d88d7134e2d2404181710696117c3d981550e3e1b8c28c81df03ae071422840a38132028c4c58bd700522b92051c3430132028c0168b488147189414b8bbe81330d9452c40859f4213541f6856b1cbd00a601680290b5a028c0428fbb053a40540df806c810b00b4051818303ba00a4079858909ce16b408685a70132268c0ac808520322bbc58d8a11209207140fb82ab0f821d6c7f2877707723e8c5fe808f05e22ce204cc3550b12136c2d686392a36185c29790bf01321f043de927d08b6119423182df2186421c3bb902d035a13b42e8928f17fa0ee41e4870d01d2046419e834907061c2495e8889115a0bc446041198efe121c0e684030fbe1c22086c1dd0b1201b41e28341046a1c7c3bb836325ae14bc9fa40f38052028c016810d0306077488d85ad1662546c3e087bd0f86421c81686b70da6056417c848922123e9c57583f70be61154079814d05562832079cb1701e60b445478b2d24fa094ca30410d805a028c01485ad053a060c80a911b00da2cc431c81bf0d35028e1a3802c80eb09841b34029853a060c03a87e50b4e077434a807506aa0a740168183023e18c4051838b021a117430c863907f60bcc3a282570052235410382610e5e1e747218415072603840728241108d043631880a327da18c431c81870d361ef48168a0f119223141c583552032122458c83f70be604649198b370c721a6c3e186d30d6e056407b82ab029a3e9c25d814f021a118c05383cd033214b40c481931dcd04663188639030e1a6c3e186d30d6e1efc3b287c1210e283c46488c50716148c23586610232118c0ac80f7055612ec0a78681014e0f343cc8b368147056409080a315d9048631c845d04ad047e3f2829d03064c7400c830b003204846348c5d023d048679a8de3026a04e47318e8d262e33b2077c1a9095501d60c5818d00161eb4090911b053a4fb40c080ef005a060c0c890790bfa1804301950f03ea01d403681c30106073c6458cd7197208840ab41c3934626344ab85210c72054c4994075853a41e4301911b0c0207d403a85fd05a607cc07281c30846372c67d82e30ac907d62cf8183259e170c1ed86f10d02080418283010ab107ce14e90790bfa1804016818302ae18e40e78951204e259a0e7c52109d2132c0ad815d0582080422488291f9106460c8873914a625cc54683fb06820d6488241c3852636e20c8c9a114de2cbc14981711d55063614e87ad0cca31740c6418b853a4fb424981c3030600647bb40ef853a03bc10b931d20f20b9c090800b0c06543c0b4cf351bc604e467640ef830603bc24987490e1d03be0c18631053a3efc3d6818b02d215dc1ae93ed030200b40778665031b4ff43b540ef8c6218e400580ef040e47148f5418b8c32186c30b8a6a81df15dca87828d050e148499a8153099a0ae45a780ee82d30a747df93ed0f5a06040c186310e6e1a4434a800b0c06543c1e381210822148426582b705723f2427485230846261c1a189a08243497c634812481df13a44c9893312bd02be1a68fd50315027e3aa94e280c7033402c80f101de113c031914e81370fe426e86470add025e25484ab088a52f2036c09700da00b455d406d812e2af404d81cf22222a9c03682ad0cfe44442e587e3013d026e04b8abd00da27bc0b480af01362aec0908aa70b920ab48488ab527c6064455c41218b960e2c04883bf07d604820b4c169012e2af415686fe82d3025c55e809b157601b420e802513de2a9c0488169031a494c6b581611ad106361ba84d882d32a9c4f78091222e35ac25f8d688243358489d8e5a813f02bc1f583bf05ed026e016809793de01b404f8abb012e292c31082ab052e1bf204bc09702422ae404d852300de193c1388679041a066c17281650e82147c18c82da824301b404f8abb0c2a25f415382990df9027e04d806d03062ae4297911b1565026e03690490f821ddc1b0897c812f2ad403685ad12fa07140fb818d054e3fcc824406d80da00b4036818315722adc98e8a4b012e2ad4154820904ce446c559872313dd01b604b8ab503ea2ae431d89ef04722af404d922905561efc85a818d00da3b7c52594ff2321026e0fa8ab9157608e455e82a3012e2ad40f98aa702d227bc3b387bf0eca1f0484387251fca16dc55b812110ba2184048823b00d6532c30a863b096208f405f85ed0a4611ac3308799023213dc04f80b30136358211ec2b90282034426c423b812216dc17d87a1072e0e6429183b90ada474c2f641f383ea2ae411c8abd13de0a8c3b387c10242025c55a8ab707b607cc4be4239812e2ad44f78121031a0ab455b905b155e025c55a86ff0d622a9a0fac1f5156d048655b812103eb2aec04b8ab5081a08e2090c097156a2aec09081f504732af483f87bd205a40720facab703cf0ab49cd4121815e2abc23d86ed01f2388c8278e5c812f2adc11c81e7157a0484525823d015e27bc0fa8ab90c72025c55982e90a4648a43e090c304750ba60fa8ab90c7248cc174409783ea) (ReplayFast.packedGroup 6 0xd4a09dd3a30945039607280c3001201b49d293a302760ac4362413b8186128a072c0c3001201b473140a382ee0932036c00b0119017e2628f7680af060c0a9807900ae017c03680a3293a295a051c58b01461fc452440a38eba08cc3d5406d95ba294c0a1829701ca075202fc18302a6447402f8b9b16162da454f82fb01ca37446c290250625017e2c68341208a1d3c3a687530e3e1ccc368805f077a298c072813b0145017e96e887080af01b47c5874f0ea21c943da8057069629b452d8a67067e29ba02bcaf100be2cec58e8b4100ae1ac2098cf1d1c1e052c6a4412184fa1cfa08fc12509b1045e1ba84d482130a6c01540b1816250f207dc15b02ba030c1bd85ec8023131c00c400f80120a6c08b4009881a030c1018201001e0044435800881e30ad420440ef8c362f72071c00b0929025e0058496800f13240034071858a030c1634063870a223201bc1b306410026061800f0406080400880090cdd004614f8125006e19ea007c2010406030c008800f040601342a78011055e09dc15a82bb0012060c061828b22d21a7c24a826a802309dc004820103060bf41b782a0801308041018651070a002415d82b5009a09dc1bb860300220cac1d5915505110046328820304020e14004827706ee180c026854f056a0aec157828680130804101838504be030c33d830d00120c7c62e812f01f604c2004c0c30022080410183850cf6178c2ec938d01124e443288ed904be00240c1828f00e2025c0318773075206a4222826880c7030c031881a812f125472f4011840608041c2867b0bc6097c004818301860ac400886c70cfa05ac0718f9706d613aa008c20104060e1433d85df061a17640088797034a080c10083850cf60c349c880110f1a177c2ec81f10562178c0448009051a160c04b40118402080c1c2867b061a4e342a786511db2097c0048183018611140978011088a177c2ec81f1074a09fc14281a904d103762d0837e8187030c09180ef243d034e112872a81870afc16082b901864cfc08e80d30e55030e15f82b9023a0ae416082bf0186037444c8e0c81bb4cfc06940c3818603c410e80dc81e3093c12882bf05820ae411b933f0552034c15289eb2476054470240c381e203bc06187ec81e30ae46e28d7705821392077c2b90582030c15f80ef0d3e002c99f80d301e2054411540f18512084c8d282e080e3466403840ef857e0ae4061810901de15840ad80f1005204660158411021b0aa43d24109a62e133a07eccdf02723712077c15b057e0b0407782b90ec503ce0058e6081df4a1c3ec40e988ee152c33d40dd857e00aa06bc0fd01ae0402068c651000219da05ec46f01fd02a6005804f9cc2010698b876a805701040158f331e6a130404c402b8786013c95e802a80a301040548e530786014495e8f33092a01547df849304ba4094345935b254a523489540a99156060c3f0409980aa12540378629003101467298c171e6a4e9c02083c2809f394c7998051019e545c0278f3527020cc202cc4cd2215013e79a80510132013c794844300a2048c08480f0809f010402782f50756016204cc4c11e6501460288f350082394c04c83a309b24e9c1e140999ca6317403780599e66015620b849480a34d7c729404f9e6a10d402c4047805a019a020c04102a2394a020c0cd1066219c362402d84da53f411f401d8996300a00dc2a9054a28aa00ad2bd1035003e14f812505d9001e2668124800b001c016805501d20264273800f07c601e4028815d02b6034402081610616494c00a80050afa21e406e9313066a036a002c02d008205840ae80d107c601e4002910105720afc16082870852079413f8fc8800b0f8c016807902ba034402081610616494c00a85a102b600143d286350bda02ac00e92e106ae10ec9bb82d7003640948d2844b0cb205bc72c8d13009e39441c680bd04f63cdc12c8ee0802b0c2c01687a50b424dbc1bc93172332005c00a81810152224c2758047057a013a020c15d07c60d3c020936f262e01c400b942d26ee02a42f640d187c6132c1a7804126de150c038405180aa02640168007001e0f8c273863501d20fec28a84db00a2115407780d102c2276c5238dbf061616540e28415162651b439a40ef87c616843ba834f1f4212bc0d9814103ca17b4118837f00ba49a49bb4079a4be31a4028400f8f4a015404c84e7092a00643ba800e800f00b402a809909ce001c077849528061e94007c00f18ba397a007c0e91bba53e46df8591001d015609081190306015403c9115175101e608c810d024203a41fd84e70a2a053202ac10d024205c40748055052a3e6c3d886f704120f0202ac11903060434090859509ce03a428a8ba9148e16c402a8b8700f22e8c89192cb083d01e60c184db0b2a2ea42d881c507fe2c4c079878b04120d84291923316e2115c03c40f383060fec08f4055823202649c98121021a03a42ca83fb09ce145426d87a5029a2ea45238055038a3b4437086dd01e6448c08f8b12829b03940b88bd71f3608b429187b104c21ccc0c241218232043427380e90a2a02644ea8589029a4e4c4ed81210eb905364df8119021a03a407281d903061e92090c3fb0f621eac3f5924320ae26d44e790df1e1a266208cc02d021a03a408c8ba90b2252ec3ae411981d204340168119175629149e789d8823f)) (q (ReplayFast.packedGroup 6 0x1b8c3bb816101de2d7c50c8b530ff600bc1b0806b0ffe2d52077c16101ce3dfc3d9877709621954077852908a60d8450440ef81ce05840a08f7f0f6a1b3c3d886f70f66421c14c86550bfa286c9f086eb16ae148c0b5816d01de042453b416b89f616942aa806a82c3039c32681411efe1ecc84386e30532194c32a85fd16c218c450e8b530dd600bc9e5806b0a4605b49c18b588283193400684b102d5039e258864d0caa04a406e80e70c3605040b0810302d7006499841618ca61954086864d0252502c09b40dd8caa0374329810d0c9a04a409b800d0776040a006c2ad23220a6c0068879001e0b04038405f9c4a3d7c7b8401d803a05740ba401d803a017c601415f833e3dda0abc05510510496092837508aa1df40814155855a1582033c33b025a019a014c0290c6501e60148078807f00a401f414d80521e920a2c029073d050e014876e828300a43fc4139805227a209bc029143d04ce0148afa826300a44eb412f80522c3a094c02916d9049e0148b7e823b00a454f411b80522d4208cc029173d044e0148a42822300a45d5410f8052291a086c02916c5040e0148b6881fb00a458540ed805228fa075c029175103a60148b9a81cf00a453d40e5805225da071c02912c5037601489b281b700a44e940d580522d02063c029092d028e01480e280eb00a424c40438052107432580f900ea009406380a301aa11642c5841d16f21ecc84380431c4e413c7304043883a00940058125000e1a9c92a80c31472204447e804281ab00a407c841d1c461af482781371cc1031e84b915f238501d62c580c71f0a2de43d887330eca3124113941f00ea27aa063cc0b1489004e009826a801f0a6c00740bb8546002417c808d0ea6344436a827d029e35240a981350652003c7e78cf8815f445c92984d8814300a424e816101e6028404e931727861daa050c09d02a209f49c4882a813b025c015827d013a21b4a4a84fd0159027694080a0812f0a4407685f8807703a401d405ba83643cc98b805b023d00ee2a6803a811b44ec7304087a276346c13e8d1881031b5c746406d82a24a640fc40698672031403340618052125201ec0c30a36168c2408124801f00f4007800d263a047c0308b8501450186006803d001221e4007811f263a077404386c680ab019402e822300ce0c5408940479aea051467c403d801208340068879051a17b41c4806f26be09049b881b306322c048aa913b06b500b6137826d00cd003601e800d005a01bc02a866e807b0034016803d00da08341f3810f03f21f6411f80c30076056c0dd8d4f250e0a3201ec03d095100b6006820d055a4cc403884ef267209bc087806707b2129a006c1e7001a0fa41ef83e5263a12ac802400d841a011c146800d04da00b49e187d8801b01a41068047051a430403682fd00ce0cac1ec800c808f01a4106806f0b06072c0e482ef008e031c030820500ce05f416e823f048a007c15a80cf23bd011e106857d0aee01a4040808d008e031415b80670226353a023c20d00d2011c01682fc808f15f403485770102023404b805d008d025e0379079050a0dbc1cd408d8672179a023c20d00d2011a040c06901020bf488582c8810301a402e929502be043c038406984de01c403480bb050a09bc11b811b02461cfa034c20d051a09bc11b812306520b3c137823701ce01a2036c20d00da3e44106806d048204b412281b9062101b6093806d06220834864802c80db43240074061837a129202cc1330e7d015e0a48e56802304a40084049818602fa002c00517210046030931700c2545c15e8057018600440f1808d056e0184a8b82bd0bda0704024805903060db4872808100da1e941548729010f025c450811080db14ec2a790e506da060c45084ab015e025c098405980920184a8b82bd0139012600880c3056e414c2f681c100c2545c15e804904f1015e02c876a80230adc15e80612a2e01b40c18011243a0462024c1830231005e3fe8803027200aa008c06d010e0af4008808d00c2545c15b801701aa424499d85c90092057414f800b098e1f8c950805680930af415b80c32216036c95080490aae040c79540db8306038a06ac2bd056e01b403081832a2e00ac08680fc813b0064005876a810f01840a882bd0022060c04682b7018646bc99f80170de603dc043408da66a0182036c01104f1018603080b7057a0adc08e837c802301b415e80110055021e3dc8dfb010e074459f895e810f3bcc70382591d7d004613a81c100ba0af415b80c3262e00a48d780870ac24d2c00887f2810f545c3d2876b26960aa4208406d84ea47e4030c2bd056e047434f837c802f0adc99f818e8013080400480c300da035403082b1057603940468141002e049c9a1928701d63924982809c802f005c03680c32929005e03693a51cbe080c8cc942f010e0d442d0825b00da030c06a801700120234261814106fe4a9497782d90ef612ba030c0d500da08040618061024e036c1918333067615ec09780dd285d04be06a80c300da01849af878481ab01b410080090186039404684d90bc20f8c9d785db05fa03540a180e7029a0804061800901ca023403684d905fa17841f193af0bb6035414d814281ab030c03081ed057604bc06a8069063905360d28784828701b462e8e6081cb3ddc036c0c3001201b410180e5019a) (ReplayFast.packedGroup 6 0x1f043df8455210e1cf421582f5011a03a493186ea811b037c046408fa3da0352046c0fd01d60aa4081864b21f61004081408b80fe01c2044c0eb020616ec200822880ff0ac4061807f112a4af4123883280ff01fc158802b018602240058096811301fc06181f926be030c158888480ff0ac4061888501860ac49d186cd005617e4066809906b501de038802905950006000864d011a530a000d21d000210dc32686a90afa4394848833700ee092a000c08d21224394045807f0002503432686a90b9215f42b8803500520b2c047828f0c06183c339844f065e0222047c291011a44ec03080128117193435485c90afa424404691b324760a1c89d90250c1e022c0308071005a09aa045c67302c6113a044c673089e452c7f0947c810f4c0c333407f80020af482a91b500fe0342042d1991fbd020ea7a8070807f00fc063406585520a944b2402980520aec15880c300ca08642bb93a310020a3c10d8089033d0196030806480af02b49a88056803b00741328001115500ce7a28d6b029638a2016c03302ba0044016846d003900ce60b80330039014650d8a371406026c5074033802209c403782bd0256487c04182b700a20214152812b243e02fc79c8f470d9206c405983250356385c019921f017e03d45fa81ff19bd021605f806f0bda02140438f391e8e1b240d880b3064a06ac40a88191c2e03d40fe408780de477c7ef820d03660c6499a93a1147a0aa4083408580de04ac84893092222195435480d7085a494c2b8822f09f60ed47a38e2b029635b2041c33b025619c4242404580c23982021c271002100fe14282fe807b01c400882c8806b09c4220402784fa00aa007c0271346009c098858b12c22de43d58f81001e0934035904d13b1003e098858b16f21ed435b87ab1f0241240d189d9001e0ab49b58af51329009e0138035007a07dc02182a5038a16c40fb858f0532044482483950f8204bc7f2877703b62e340f785d50232023c01f83b90b8e003c1d9833d205d00f60138a45076e044a01ac083004e00d401582990226044432282a903ee07147fa8395007e04ba01ac083004e00d401e8110806b009c2e5800f010a07142d881f70106163c82682a90c8a1f043af8ff504921b8c7f28325006a06840228b8d011e029c0e380c30b460404078802b01960a4c08a87c48107009c2e5819f0142003c04181c7010b291404f81128107030c2d182b1004a04049d18800808700ac05f80c3056204ec731402780860ab40468085004e00349a780190ec648341724027849a02140078027038a07dc2c7812f1efa1ecc37191fb02da020c14d85bd0ec5009e0fb858f004e27443c44085a6d619541d08083849a02140418019255502160e281f70b1e009c04887870dce0a945c640838b1e04bc58182990d0e3f9c0ed404382260ab42c782990d0e1ed435b8083001e010c5084083811a09349b58af51409016e03781b0801f04a4007863100b6024c126806b855a023202dc37316dd003e094800f053226c2007c12900b6054c049824d06ea002400787f701062efc035950301621704257408389a6397c99e808480b702745b78093049a04a450e80af01062be402d82ab0116021c1ba8e5e8117494c29f82b31a95020e057809d16de28741558093049a04a42e183db03c2002443b811700d60e242f689b1011602dc0ad83ad07fa020c27482b319b902be04e8b6f143a0aac049824d0252002c2578f9d0d961eac09f807d287a463c035409d8126093404693310942002c57c805b0175024e50e80930f561ed435b8f8120922dbc006809d05ca0ab49068762813b00342588019013a18c4156934f15ea2be204ec00d1d99024e0948f7f136102363f186ff001a1aac005808d10563984611809c80f3506ca4a4077a2aa54548a940659d1654847a1405f80be040a006c2ad0019017e07680fd0d4603a2012c1a700ad0036012800d04c2194c32a904f281a065c069400d804a182400686ff0caa413c89d80ad00be0a1c15e8f151a8e052c706405f801a15f414086ad0016024c067802e804b003437f86550c12009402b925506f900f614c802a801b0ab400686530c9a1954030803d00ee413c812940d00be4d142cb8f4080bf08ac0c980650f260c3c02f407786d200f630482ad0c9a00f40cf8288807b01840068655209e5472017c02b0082025a006c655005e003401e89a880b728740488af8807b003432a8609055a1bfc4c7895901220a946ab8025a33644ec147400d805e194c3268655004a09345a58a17054a1e9c5a69331001a0062012c65501ba01ac15686530c9a01dc012921506d2413c9ed8197015e001c03c805b007a034c00884f10b9e0492057c6530caa00940aa836927b6065c15686ff2276413c148921501a6004400940258016195406e806b00ee0ab437f802515ee286c1528091011a3542012c00b0dfe19542fe8025015e02740db882a813b027402b4077855a1704998950307c601dc00580c309b2086c13540dd8b3600bc329864d0caa037408d824d1696285c3eb81b50f6503762cd82ad0ca6193432a86ff01ba039c086813702f204ca073c7f702862efa06ec2ad06aa194c32a86090536037403d820f2a1e0a6404187b8805f039c329864d0caa050401789b1135a26bc38d8958805f039c0a086530caa17f47bf82990f66))) (q (q (ReplayFast.packedGroup 6 0x368da8009000a0adc9e1823702f5002600282b327d90016a068011001a0024021801b01860014000801d006a01c4056867b05224c5c42780610b0e21ec0728979009a25aa004c00905920024008835f0522004c0088009064e02b495e80051ffd004e05980a300250026006801b002200040048029267e008c8c893a3039600940ca80c68047006c01480090022001404793a502fd003600d8011001a00a40389155274603c2006c00d0592004400683290036067c00880db001b006c002803d001a006c06b8070801b0034024401d803a00b2006c0110036008c0a88001000a031405b80ab0066022c00680190a1e195c2889191007212b2024c01b0022008c041801b000a00f614d80191e89008e002832700ee0b2474191f926ae43cc7fe401b803600147a1401b801600147a2401581aa3982008ce57000b004401e810500020014011801b01b205640328599053602ec3ae87b50d6e004401e8e630972115400c82a304221b3c148804904260054a37916d0096038409e404b81be0302024c001000a008c00d8011007a019414d815900520a8c14781cb0292025402e81670dd100f6000802301b2001400d80650b320a6c05d875d0f6a1b3c0ac82910022117c09e807d01c200f40519494807b004415180dd0546128a00ad13f22a6005418d401180220af4011c0010056036414c80648023004401180c3000a0a8c00080710536007400c867b009202ec06c80650a4607dc5eb82a90cf601c451a862b0a720344407808701a5004601180050546000400880710536007400c867b00be02ec06c80650a462f5c15482a51469004615180c3013e464400840238546398c99a803302a2398a002c023000a398c0a880050546008c73193350065001601181f90546008c731800500f600f403780e2807b0a8c251838125324e8c3f481471021001603d802305460024731803d053602b403a82cb03f200140258051283603a2002c12d1cc6070400292ad011201a40598867019101d60118e6302a20a8c0118e63262e4cd48128009014e001c03a804b013a4ddc048403d801201c4164803d013e464203dc0eb01ce008c151807b0d3e057437a407b894600440d7807b006503ae073802305460af473184a3057a0372074c07507d9039e0118e630546038c99a80330046398c151815101c704ec1654025a2aa430404782c28047038c151800b014200947308243004500ee1328043007619ea071c0a10982056c151810101c64cd441540e38982398206fc24f10a90376121808081b30aa406c40dba2aa020206cc2a5021d035e004809f056e53d48c891f880f3131c0058079274e002c06684c70835015e0908056805b00b403840d58016398a065c28f05660a32063c4a9016702cc34140ad9f9e545c1944023815a4af4011907a81770aa415289ea81670e1c1c740b1815e00ac13e8e62815f051483580af052e0a4c07140af92a20a6409c40ab8d92012a053cf411ace052c7124047826a011a034c073227601a404a403f84e20a6c0cd93ed00c6099440e4003807e000a04fc1e30005027607d800280a3014400140098012000a04dc8770005026643c80028127172c16a40918156000a047c5cb0b4502361b680028117172c0b9408985fa000a042c5cb250901be2e5929a80d7172c3d440698fce000a033c5cb0ab5017e2a28002809717b4001400d833e0064037804a80030004033800d055a017c035800d055a1aac2538067801a0ab41d0806b00321aaa02fd1032985014600490a8800b0704033400380a2017c00180010c6248fc3d59057055a01ac006800505f212241fb82e500324d8c576405180d2014202fc0030532017a034c64505524774001405f800a2682028cb43000b001403491e3000501368769080800b00140008630800b0014258862d0cb6013402f847b094e003415680030c3e4aac3578f3d054a014410489e480bf412c156800d07420014258865b0031013600284b10c5a196c156936b08f64d8c07b8f3b054a286c00185cd000b00140458085011201a2002c08d00be022c042800500d2000c30f877d08aa023c08f81f9095e0f441ee83d7009a018c148829b23ee294a047c1532361023604291ed00d1022e002808500d20fec50d848907e24122044cf850c610216035805e80d301a4001406381160b32002c00300c6001486f87510f8648240344005800a018c00191e31619001603180050c620fec001918900d309544ea40058006017c03182150e1600148f6825512e5018e175805f843e000a000c2ad0001000e034806301d6017c9b580fd00060a94076400380060be43a986d5024e05640a7809101d9018e154806280d30a8c15680eb00c71a2406a405580aa01a2001c05f0142017c001846f1282047432881f902ba056c07f801101b2018c860867b0376102a001c05f0c620224075808d093a0aa400181f9018605740ad80db010a3f240478e630c46054408e844b24e20a6c0ab408f9c963c4c0a8827d262e112c1fe84e8810b057406182b700220af477e80851e3e074c66e400380be000c06a80e907f65364821408d81fa022410580ea81130bac02fc08901d6003415690910d52172402f40898112040c31880ed0c9648a43df80f90e7a109406a40898206100434c80f90c96023c08e819b04e203b40b292290112) (ReplayFast.packedGroup 4 0x5a2004c0011cc5000e00280010012398c99a815b05660adc03f802b00064a1c11b804f015e133404d4003800a0adc03f8165033a0acc01580bf000200247318151266a00c4001931705060574132815b001e35ac7748f1b19da38a40b48fc91eea02940f4810b0042074c05683fd010a01540f581fa8013002409180010739002600282b7046e000473191b527b605ea000c0030002001415982b700124f0c11b4009aa2e02a400c400181e60014004816500060adc03f8001003246d482a820d046e032c091910b0132138c05c80668013001415982b7102e000c079801880070024001804480130054001c0030012001401d82b3007e002ca8b802e8013000c0ae815b000a0adc132867b00a6023401d933502a20acc0a98001017a40949ed848d26ea066ca8b802f000e0ebc01587dd029a1f140a140038012001499a828305660adc03f91b520aa063c006819b2a2e004400180130126006c00b83170cf5006e002807f056e0acc1419335001246d40c7800d0336545c0088003002619440a8801b2722113405180408037098c21680af00c23cc2009c65120aa46d481f806b17ea442c00b8c4f0c5600dc33b4003800a00340cd9517056600040098003005d004e99a84ab01610046006819b2a2e00141598011262e05a2008c0010951)) (q (ReplayFast.packedGroup 3 0x47c003933d000a002c14d863c800f00540044005800e0014731902527b6033c00f807300020d6a003c0cd000b00240008e63000a01b413e835b06a602d43624003801209cc0048007000607e403c8e608007002400384c31cc601b40068003267900361f692bd06e1000e00484c31cc6001c0018097004d002600080611eee003473080090cc6003a004ce610012067c9af85f0801f00240ee400d8012057c31e400980c23984004827d000900260008063000200241388f971f9e0162004c00100560024030832d10ce4af40238e8a801321ac730400383f2016c0404001800a0adc15980010006205c00493172a2e) (ReplayFast.packedGroup 1 0x2400180050142002c003904f0002047c00685f1292a4af402b400d800e1b3400480030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27802 : (runProg 6 (evenMask 217) (s27802,get4 s27802 0) p27802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h45 h46 h47 h64 h78 h79 h86 h87 h91 h93 h96 h106 h109 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u45 (R u15 (R u14 Z603 14) 15) 45)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u125 := (R u121 (R u117 (R u93 Z3149 93) 117) 121)
  have good : Claims4 f s27802 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4210 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z1226 96),(R Z5261 u87 87),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z6234 u13 13),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2933 121),(R Z7223 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z243 14),Z4510,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u93 Z1481 93),Z5398,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2292 u106 106),Z6736,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z7458 u47 47),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4658,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1796,Z5742,Z1796,Z1796⟩,⟨Z2611,(R Z6901 u13 13),Z2611,Z2611⟩,⟨Z3577,Z7661,Z3577,Z3577⟩⟩,⟨⟨(R Z915 u86 86),(R Z5131 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1972,Z5849,Z1972,Z1972⟩,⟨(R u117 Z2748 117),(R Z7062 u13 13),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4246 u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1305,(R Z5284 u87 87),Z1305,Z1305⟩,⟨Z2198,Z6342,Z2198,Z2198⟩,⟨(R u57 Z2953 57),(R Z7283 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4549,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1539 96),Z5414,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2435,(R (R Z6775 u13 13) u46 46),Z2435,Z2435⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7511 u64 64) u128 128),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4690,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1834 4),(R Z5768 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2665,(R Z6943 u47 47),Z2665,Z2665⟩,⟨Z3677,(R (R Z7740 u64 64) u128 128),Z3677,Z3677⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5153 u86 86) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2012,Z5867,Z2012,Z2012⟩,⟨(R u117 Z2782 117),Z7097,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4294,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1337,(R Z5309 u87 87),Z1337,Z1337⟩,⟨Z2228,Z6486,Z2228,Z2228⟩,⟨(R u57 Z3010 57),(R (R Z7317 u13 13) u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4571 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1649 96),Z5674,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2484,Z6812,Z2484,Z2484⟩,⟨Z3355,Z7569,Z3355,Z3355⟩⟩,⟨⟨(R (R u14 (R Z677 u13 13) 14) u46 46),Z4720,(R (R u14 (R Z677 u13 13) 14) u46 46),(R (R u14 (R Z677 u13 13) 14) u46 46)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z5784 u106 106),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2700,(R (R Z6981 u64 64) u128 128),Z2700,Z2700⟩,⟨Z3722,(R (R Z7791 u46 46) u47 47),Z3722,Z3722⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5178 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2039,Z6010,Z2039,Z2039⟩,⟨(R u117 Z2834 117),(R Z7141 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4475 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1394,Z5370,Z1394,Z1394⟩,⟨Z2258,(R (R Z6650 u64 64) u128 128),Z2258,Z2258⟩,⟨(R Z3073 u64 64),(R (R (R (R Z7394 u13 13) u46 46) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z440,Z4597,Z440,Z440⟩,⟨Z1726,Z5705,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6861,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3530,(R Z7615 u47 47),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5070 u86 86) u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1947,Z5808,Z1947,Z1947⟩,⟨(R u53 Z2722 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3775,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3775,Z3775⟩⟩,⟨⟨Z1102,(R Z5201 u87 87),Z1102,Z1102⟩,⟨Z2068,Z6130,Z2068,Z2068⟩,⟨Z2901,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2901,Z2901⟩,(R Z4164 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4218 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5268 u87 87) u106 106),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z6266 u13 13),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2938 121),(R (R Z7237 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4515 u106 106),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5402,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R (R (R u45 (R Z2318 u13 13) 45) u46 46) u47 47) u61 61),(R Z6744 u46 46),(R (R (R (R u45 (R Z2318 u13 13) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2318 u13 13) 45) u46 46) u47 47) u61 61)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z7483 u46 46) u47 47),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u4 Z551 4),Z4674,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1808,Z5747,Z1808,Z1808⟩,⟨Z2635,(R Z6914 u47 47),Z2635,Z2635⟩,⟨Z3613,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z924,(R Z5135 u86 86),Z924,Z924⟩,⟨Z1976,Z5855,Z1976,Z1976⟩,⟨(R u53 Z2754 53),(R (R (R Z7067 u13 13) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4266,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1312,(R Z5296 u87 87),Z1312,Z1312⟩,⟨(R Z2214 u47 47),Z6366,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2973 121),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4553 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u27 (R u15 Z1572 15) 27),Z5654,(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z6789 u46 46),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7522,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4698,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u68 Z1848 68),(R Z5772 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2671,(R Z6956 u47 47),Z2671,Z2671⟩,⟨Z3690,(R (R Z7753 u64 64) u128 128),Z3690,Z3690⟩⟩,⟨⟨(R u4 Z987 4),(R Z5158 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2021,Z5871,Z2021,Z2021⟩,⟨Z2806,Z7112,Z2806,Z2806⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4301,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u27 Z1342 27),Z5352,(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2236,Z6514,Z2236,Z2236⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7349 u13 13) u46 46),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z384,(R Z4575 u106 106),Z384,Z384⟩,⟨(R (R u96 Z1656 96) u128 128),Z5678,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2491,Z6823,Z2491,Z2491⟩,⟨Z3382,Z7580,Z3382,Z3382⟩⟩,⟨⟨(R u15 Z713 15),Z4726,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R Z5788 u106 106),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨Z2705,(R Z6997 u46 46),Z2705,Z2705⟩,⟨Z3733,Z7797,Z3733,Z3733⟩⟩,⟨⟨(R u117 (R u93 Z1067 93) 117),(R Z5182 u86 86),(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨Z2050,(R (R Z6026 u64 64) u128 128),Z2050,Z2050⟩,⟨(R u117 Z2846 117),(R Z7148 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3966⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4490,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1410,(R Z5375 u106 106),Z1410,Z1410⟩,⟨Z2267,(R Z6678 u47 47),Z2267,Z2267⟩,⟨Z3086,(R Z7408 u47 47),Z3086,Z3086⟩⟩,⟨⟨(R Z487 u78 78),Z4604,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1750,(R Z5710 u106 106),Z1750,Z1750⟩,⟨Z2576,(R (R Z6878 u46 46) u47 47),Z2576,Z2576⟩,⟨Z3538,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R u65 Z845 65),(R Z5077 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1952,Z5812,Z1952,Z1952⟩,⟨(R u53 Z2728 53),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3782,(R Z7834 u47 47),Z3782,Z3782⟩⟩,⟨⟨Z1135,(R Z5206 u87 87),Z1135,Z1135⟩,⟨Z2076,(R Z6153 u46 46),Z2076,Z2076⟩,⟨Z2908,(R Z7175 u13 13),Z2908,Z2908⟩,(R Z4174 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4233 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5274 u87 87) u106 106),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2157 u46 46),(R Z6286 u13 13),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7256 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u15 Z301 15),Z4529,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1500,Z5406,Z1500,Z1500⟩,⟨(R (R Z2395 u106 106) u109 109),Z6754,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7490,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4679,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1816,Z5751,Z1816,Z1816⟩,⟨Z2647,(R (R Z6928 u13 13) u46 46),Z2647,Z2647⟩,⟨Z3641,(R Z7701 u46 46),Z3641,Z3641⟩⟩,⟨⟨(R Z966 u87 87),(R Z5142 u86 86),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1998 u47 47),Z5859,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2758 53),(R Z7078 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4274 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1319,(R Z5300 u87 87),Z1319,Z1319⟩,⟨Z2219,Z6410,Z2219,Z2219⟩,⟨(R u121 Z2979 121),(R Z7297 u13 13),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4562 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1634 96),(R Z5665 u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2454,Z6795,Z2454,Z2454⟩,⟨Z3317,(R (R Z7538 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4706,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u68 Z1857 68),(R Z5776 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2681,Z6962,Z2681,Z2681⟩,⟨Z3708,(R (R Z7763 u46 46) u47 47),Z3708,Z3708⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5162 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2026,Z5962,Z2026,Z2026⟩,⟨(R u53 Z2810 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4306,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u27 Z1347 27),Z5357,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2240,(R Z6553 u46 46),Z2240,Z2240⟩,⟨(R u121 Z3028 121),(R (R Z7359 u13 13) u47 47),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4581 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1668 1),Z5693,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2501 u128 128),(R Z6835 u46 46),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3458,Z7588,Z3458,Z3458⟩⟩,⟨⟨(R (R u15 (R Z731 u13 13) 15) u47 47),(R (R Z5057 u86 86) u87 87),(R (R u15 (R Z731 u13 13) 15) u47 47),(R (R u15 (R Z731 u13 13) 15) u47 47)⟩,⟨(R u117 Z1907 117),Z5800,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2710,(R Z7005 u46 46),Z2710,Z2710⟩,⟨Z3739,(R Z7805 u47 47),Z3739,Z3739⟩⟩,⟨⟨Z1088,(R Z5187 u86 86),Z1088,Z1088⟩,⟨Z2058,Z6077,Z2058,Z2058⟩,⟨(R Z2880 u64 64),(R Z7154 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4141 u86 86)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4497,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1433 96),(R Z5379 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2275,(R Z6702 u47 47),Z2275,Z2275⟩,⟨Z3098,(R (R Z7433 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4609,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1763 u106 106),(R Z5715 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2585,Z6886,Z2585,Z2585⟩,⟨Z3543,(R (R Z7642 u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨Z882,(R Z5082 u86 86),Z882,Z882⟩,⟨Z1961,Z5816,Z1961,Z1961⟩,⟨(R u117 Z2737 117),Z7040,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3787,(R (R Z7843 u46 46) u47 47),Z3787,Z3787⟩⟩,⟨⟨Z1153,(R Z5249 u87 87),Z1153,Z1153⟩,⟨Z2080,(R (R Z6166 u64 64) u128 128),Z2080,Z2080⟩,⟨(R u57 Z2914 57),Z7197,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4182 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4239 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1296,(R Z5280 u87 87),Z1296,Z1296⟩,⟨(R Z2161 u46 46),Z6310,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2949 57),(R Z7274 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z330 u87 87),Z4538,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u14 Z1520 14),Z5410,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z6768 u13 13),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3211,(R (R Z7500 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z566 4),Z4683,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1827 4),(R Z5757 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2660,Z6936,Z2660,Z2660⟩,⟨Z3651,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3651,Z3651⟩⟩,⟨⟨Z970,(R Z5147 u86 86),Z970,Z970⟩,⟨(R Z2003 u47 47),Z5863,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2762 53),Z7087,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4289,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1329,(R Z5304 u87 87),Z1329,Z1329⟩,⟨Z2223,Z6442,Z2223,Z2223⟩,⟨(R u57 Z3000 57),(R (R Z7303 u13 13) u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4566 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1640 96),(R Z5669 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6803 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3339,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u14 Z669 14),Z4714,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u68 Z1863 68),(R Z5780 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2694,(R (R Z6970 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3715,(R (R Z7786 u64 64) u128 128),Z3715,Z3715⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5174 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2030,Z5986,Z2030,Z2030⟩,⟨(R u53 Z2820 53),(R Z7134 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4470,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u27 Z1358 27),Z5362,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2245,(R (R Z6598 u64 64) u128 128),Z2245,Z2245⟩,⟨(R Z3050 u91 91),(R (R Z7385 u13 13) u47 47),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4586 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1698 65),Z5698,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2506 u128 128),(R (R Z6847 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3491,Z7597,Z3491,Z3491⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R (R Z5064 u86 86) u87 87),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1937,Z5804,Z1937,Z1937⟩,⟨Z2716,Z7010,Z2716,Z2716⟩,⟨Z3759,Z7821,Z3759,Z3759⟩⟩,⟨⟨Z1098,(R Z5191 u86 86),Z1098,Z1098⟩,⟨Z2062,Z6110,Z2062,Z2062⟩,⟨Z2892,(R Z7160 u47 47),Z2892,Z2892⟩,(R Z4146 u86 86)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4505,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1444 u91 91),Z5387,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2287,Z6716,Z2287,Z2287⟩,⟨Z3102,(R Z7449 u46 46),Z3102,Z3102⟩⟩,⟨⟨(R u27 (R u15 Z512 15) 27),Z4614,(R u27 (R u15 Z512 15) 27),(R u27 (R u15 Z512 15) 27)⟩,⟨Z1777,Z5722,Z1777,Z1777⟩,⟨Z2607,(R Z6897 u46 46),Z2607,Z2607⟩,⟨Z3568,(R (R Z7651 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨Z905,(R Z5087 u86 86),Z905,Z905⟩,⟨Z1968,Z5843,Z1968,Z1968⟩,⟨(R u117 Z2742 117),(R Z7053 u13 13),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3801,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3801,Z3801⟩⟩,⟨⟨Z1192,(R Z5254 u87 87),Z1192,Z1192⟩,⟨(R u57 Z2086 57),Z6206,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2928 57),Z7202,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4188 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4213 u87 87) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1228 96),(R Z5264 u87 87),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 (R u45 Z2100 45) 57),(R Z6238 u13 13),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u121 Z2934 121),Z7225,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u14 Z248 14),Z4512,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u93 Z1485 93),Z5399,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2293,Z6739,Z2293,Z2293⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7460 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4662,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1799,Z5744,Z1799,Z1799⟩,⟨Z2613,Z6904,Z2613,Z2613⟩,⟨Z3582,(R Z7663 u46 46),Z3582,Z3582⟩⟩,⟨⟨(R Z916 u86 86),(R Z5132 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1973,Z5850,Z1973,Z1973⟩,⟨(R u117 Z2751 117),(R Z7063 u13 13),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4249 u87 87),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1308,(R Z5292 u87 87),Z1308,Z1308⟩,⟨(R Z2210 u47 47),(R (R Z6346 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2954 57),(R (R Z7286 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4550,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1553,Z5416,Z1553,Z1553⟩,⟨Z2444,(R (R (R Z6778 u13 13) u64 64) u128 128),Z2444,Z2444⟩,⟨(R (R Z3237 u47 47) u61 61),Z7512,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u68 Z583 68),Z4692,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1836 4),(R Z5769 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2666,(R (R Z6945 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3682,(R Z7745 u47 47),Z3682,Z3682⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5154 u86 86) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2013,Z5868,Z2013,Z2013⟩,⟨(R u117 Z2784 117),Z7098,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4297,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1338,(R Z5310 u87 87),Z1338,Z1338⟩,⟨Z2232,(R (R Z6490 u64 64) u128 128),Z2232,Z2232⟩,⟨(R u57 Z3011 57),(R Z7322 u13 13),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4572 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1653 96),Z5675,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2485,(R Z6814 u46 46),Z2485,Z2485⟩,⟨Z3357,(R Z7574 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z4721,(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R u53 Z1883 53),(R Z5785 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2701,Z6983,Z2701,Z2701⟩,⟨Z3725,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3725,Z3725⟩⟩,⟨⟨Z1023,(R Z5179 u86 86),Z1023,Z1023⟩,⟨Z2040,(R Z6014 u46 46),Z2040,Z2040⟩,⟨(R u117 Z2835 117),(R Z7142 u47 47),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4478,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u27 Z1396 27),Z5371,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2259,Z6654,Z2259,Z2259⟩,⟨(R Z3074 u64 64),(R (R (R (R Z7396 u13 13) u47 47) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u14 Z453 14),Z4598,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1729,Z5706,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6862 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3531,(R (R Z7627 u46 46) u47 47),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5071 u86 86) u87 87),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1948 u46 46),Z5809,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2724 53),(R Z7028 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3776,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3776,Z3776⟩⟩,⟨⟨Z1130,(R Z5202 u87 87),Z1130,Z1130⟩,⟨Z2070,Z6142,Z2070,Z2070⟩,⟨Z2904,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2904,Z2904⟩,(R Z4166 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4228 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z5270 u87 87) u106 106),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2138,(R Z6270 u13 13),Z2138,Z2138⟩,⟨(R u121 Z2942 121),(R Z7244 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4520,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5403,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R (R (R u45 (R Z2319 u13 13) 45) u46 46) u47 47) u61 61),(R Z6745 u47 47),(R (R (R (R u45 (R Z2319 u13 13) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2319 u13 13) 45) u46 46) u47 47) u61 61)⟩,⟨Z3201,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u4 Z554 4),Z4676,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1813,Z5748,Z1813,Z1813⟩,⟨Z2637,(R (R Z6916 u64 64) u128 128),Z2637,Z2637⟩,⟨Z3620,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R u27 Z928 27),(R Z5137 u86 86),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨Z1977,Z5856,Z1977,Z1977⟩,⟨(R u53 Z2755 53),Z7069,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4269,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1313,(R Z5297 u87 87),Z1313,Z1313⟩,⟨(R Z2215 u47 47),Z6394,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2974 121),(R (R Z7292 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4554 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u15 Z1573 15),Z5659,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z6790 u47 47),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7528 u47 47),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4701,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u68 Z1851 68),(R Z5773 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2674,Z6957,Z2674,Z2674⟩,⟨Z3691,(R Z7755 u46 46),Z3691,Z3691⟩⟩,⟨⟨(R u4 Z989 4),(R Z5159 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2023,Z5872,Z2023,Z2023⟩,⟨(R u53 Z2807 53),(R Z7114 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4302,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u27 Z1343 27),(R Z5353 u106 106),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2237,(R Z6517 u46 46),Z2237,Z2237⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7350 u13 13) u47 47),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z387,(R Z4577 u106 106),Z387,Z387⟩,⟨(R (R u96 Z1657 96) u128 128),Z5679,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2493,(R (R Z6828 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3451,(R Z7584 u46 46),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z722 15),Z4729,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u53 (R u45 Z1891 45) 53),Z5797,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨Z2706,(R Z6998 u47 47),Z2706,Z2706⟩,⟨Z3735,(R Z7799 u46 46),Z3735,Z3735⟩⟩,⟨⟨(R u117 (R u93 Z1069 93) 117),(R Z5183 u86 86),(R u117 (R u93 Z1069 93) 117),(R u117 (R u93 Z1069 93) 117)⟩,⟨Z2052,Z6030,Z2052,Z2052⟩,⟨Z2859,(R Z7149 u47 47),Z2859,Z2859⟩,Z3970⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4493,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1420 u32 32),(R Z5376 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2268,Z6682,Z2268,Z2268⟩,⟨Z3092,(R (R Z7410 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4605,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1760 u106 106),(R Z5711 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2581,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2581,Z2581⟩,⟨Z3539,(R (R Z7632 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5078 u86 86) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1954,Z5813,Z1954,Z1954⟩,⟨(R u53 Z2731 53),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3783,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3783,Z3783⟩⟩,⟨⟨Z1137,(R Z5207 u87 87),Z1137,Z1137⟩,⟨Z2077,(R Z6154 u46 46),Z2077,Z2077⟩,⟨(R Z2909 u128 128),(R Z7179 u13 13),(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R Z4177 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4234 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5275 u87 87) u106 106),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2158 u46 46),(R (R (R Z6290 u13 13) u64 64) u128 128),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2946,(R Z7261 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z304,Z4530,Z304,Z304⟩,⟨(R u14 Z1517 14),Z5407,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z6760 u46 46),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7491,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4680,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1817,Z5752,Z1817,Z1817⟩,⟨Z2649,(R (R Z6929 u13 13) u47 47),Z2649,Z2649⟩,⟨Z3642,(R Z7702 u47 47),Z3642,Z3642⟩⟩,⟨⟨(R Z967 u91 91),(R Z5144 u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2000,Z5860,Z2000,Z2000⟩,⟨(R u53 Z2759 53),(R Z7079 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4277,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1325,(R Z5301 u87 87),Z1325,Z1325⟩,⟨Z2220,Z6418,Z2220,Z2220⟩,⟨(R u121 Z2981 121),(R Z7298 u13 13),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4563 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1635 96),(R Z5666 u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2472,Z6796,Z2472,Z2472⟩,⟨Z3331,(R (R Z7556 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u14 Z663 14),Z4707,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u68 Z1859 68),(R Z5777 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2690,Z6965,Z2690,Z2690⟩,⟨Z3710,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3710,Z3710⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5163 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2027,(R Z5966 u13 13),Z2027,Z2027⟩,⟨(R u53 Z2817 53),Z7128,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4310,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u27 Z1349 27),Z5359,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2241,Z6562,Z2241,Z2241⟩,⟨(R u121 Z3036 121),(R (R (R Z7361 u13 13) u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4582 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1689 65),Z5694,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2503 u128 128),Z6839,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3465,Z7589,Z3465,Z3465⟩⟩,⟨⟨Z758,(R (R Z5061 u86 86) u87 87),Z758,Z758⟩,⟨(R Z1919 u109 109),Z5801,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2713,(R Z7006 u47 47),Z2713,Z2713⟩,⟨Z3741,(R (R Z7811 u64 64) u128 128),Z3741,Z3741⟩⟩,⟨⟨Z1090,(R Z5188 u86 86),Z1090,Z1090⟩,⟨Z2059,Z6078,Z2059,Z2059⟩,⟨(R Z2881 u64 64),(R Z7155 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4142 u86 86)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4498,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1435,(R Z5380 u106 106),Z1435,Z1435⟩,⟨Z2276,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2276,Z2276⟩,⟨(R Z3099 u128 128),(R (R Z7443 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z493,Z4610,Z493,Z493⟩,⟨(R Z1764 u106 106),(R Z5716 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2598,Z6888,Z2598,Z2598⟩,⟨Z3550,Z7643,Z3550,Z3550⟩⟩,⟨⟨Z885,(R Z5084 u86 86),Z885,Z885⟩,⟨Z1964,Z5838,Z1964,Z1964⟩,⟨(R u117 Z2738 117),Z7048,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3789,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3789,Z3789⟩⟩,⟨⟨Z1155,(R Z5251 u87 87),Z1155,Z1155⟩,⟨Z2081,(R Z6170 u13 13),Z2081,Z2081⟩,⟨(R u57 Z2917 57),(R Z7198 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4185 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4241 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1299,(R Z5281 u87 87),Z1299,Z1299⟩,⟨(R Z2162 u46 46),Z6326,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2950 57),(R Z7275 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z4542,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5411,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6769 u13 13),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7501,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4685,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1828 4),(R Z5758 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2661,Z6937,Z2661,Z2661⟩,⟨Z3671,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3671,Z3671⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5148 u86 86) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2008,Z5864,Z2008,Z2008⟩,⟨(R u53 Z2763 53),(R Z7091 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4290,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1330,(R Z5306 u87 87),Z1330,Z1330⟩,⟨Z2224,(R (R Z6446 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u57 Z3001 57),(R (R Z7304 u13 13) u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4567 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1643 96),(R Z5670 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6805 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3341,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R (R u14 (R Z674 u13 13) 14) u46 46),Z4717,(R (R u14 (R Z674 u13 13) 14) u46 46),(R (R u14 (R Z674 u13 13) 14) u46 46)⟩,⟨(R u68 Z1864 68),(R Z5781 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2697,Z6976,Z2697,Z2697⟩,⟨Z3718,(R Z7787 u46 46),Z3718,Z3718⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5175 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2032,Z5990,Z2032,Z2032⟩,⟨(R u53 Z2821 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4472,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u27 Z1363 27),(R Z5363 u106 106),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2248,(R (R Z6626 u64 64) u128 128),Z2248,Z2248⟩,⟨Z3052,(R (R (R Z7387 u13 13) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z430 65),(R Z4587 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1700 65),Z5701,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6852 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3495,(R Z7601 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z5066 u86 86) u87 87),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1943,Z5805,Z1943,Z1943⟩,⟨Z2717,(R Z7013 u47 47),Z2717,Z2717⟩,⟨Z3761,(R (R Z7822 u64 64) u128 128),Z3761,Z3761⟩⟩,⟨⟨Z1099,(R Z5192 u86 86),Z1099,Z1099⟩,⟨Z2064,Z6122,Z2064,Z2064⟩,⟨Z2895,(R (R Z7162 u64 64) u128 128),Z2895,Z2895⟩,(R (R Z4149 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4506,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u93 Z1474 93),Z5388,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R Z2289 u106 106),Z6718,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3103 u128 128),(R Z7450 u47 47),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z523,Z4618,Z523,Z523⟩,⟨Z1782,Z5723,Z1782,Z1782⟩,⟨Z2608,(R Z6898 u47 47),Z2608,Z2608⟩,⟨Z3570,(R Z7656 u46 46),Z3570,Z3570⟩⟩,⟨⟨(R Z911 u86 86),(R Z5127 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1969,Z5845,Z1969,Z1969⟩,⟨(R u117 Z2744 117),(R Z7055 u13 13),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3803,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3803,Z3803⟩⟩,⟨⟨(R Z1203 u32 32),(R Z5255 u87 87),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 (R u45 Z2089 45) 57),(R Z6222 u47 47),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R (R u57 Z2929 57) u61 61),Z7205,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩,(R Z4190 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4214 u87 87) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1231 u86 86) u87 87),(R Z5265 u87 87),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨(R u121 Z2123 121),(R Z6250 u13 13),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2936 121),(R (R Z7226 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z251,(R Z4513 u106 106),Z251,Z251⟩,⟨(R u93 Z1487 93),Z5400,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2294 u106 106),Z6740,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7467 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z546,Z4670,Z546,Z546⟩,⟨Z1802,Z5745,Z1802,Z1802⟩,⟨Z2623,Z6910,Z2623,Z2623⟩,⟨Z3585,(R (R Z7677 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨Z917,(R Z5133 u86 86),Z917,Z917⟩,⟨Z1974,Z5851,Z1974,Z1974⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7064 u13 13) u46 46),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4250 u87 87),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1310,(R Z5294 u87 87),Z1310,Z1310⟩,⟨(R Z2212 u47 47),Z6350,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2955 57),(R (R Z7287 u46 46) u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4551,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u27 (R u15 Z1570 15) 27),Z5417,(R u27 (R u15 Z1570 15) 27),(R u27 (R u15 Z1570 15) 27)⟩,⟨(R Z2448 u109 109),Z6784,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3257,Z7514,Z3257,Z3257⟩⟩,⟨⟨(R u68 Z586 68),Z4694,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1837 4),(R Z5770 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2667,Z6946,Z2667,Z2667⟩,⟨Z3684,Z7746,Z3684,Z3684⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5155 u86 86) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2014,Z5869,Z2014,Z2014⟩,⟨(R u117 Z2785 117),Z7099,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4298,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1339,(R Z5311 u87 87),Z1339,Z1339⟩,⟨Z2233,Z6493,Z2233,Z2233⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7323 u13 13),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4573 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5676,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2487,Z6818,Z2487,Z2487⟩,⟨Z3359,(R (R Z7577 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z710 15),Z4722,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5786 u106 106),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2703,Z6990,Z2703,Z2703⟩,⟨Z3727,(R (R (R Z7795 u47 47) u64 64) u128 128),Z3727,Z3727⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5180 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2044,(R Z6018 u47 47),Z2044,Z2044⟩,⟨(R u117 Z2843 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4480,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u27 Z1397 27),Z5372,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2261,Z6666,Z2261,Z2261⟩,⟨(R Z3075 u64 64),(R (R (R Z7397 u13 13) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u14 Z459 14),Z4599,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1734,Z5707,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6870 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3534,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5072 u86 86) u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1949 u46 46),Z5810,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2725 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3778,(R (R Z7832 u64 64) u128 128),Z3778,Z3778⟩⟩,⟨⟨Z1132,(R Z5204 u87 87),Z1132,Z1132⟩,⟨Z2072,Z6146,Z2072,Z2072⟩,⟨(R Z2906 u128 128),(R (R Z7172 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R Z4169 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4229 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5271 u87 87) u106 106),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2145,(R Z6274 u13 13),Z2145,Z2145⟩,⟨(R u121 Z2943 121),(R (R Z7247 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4526,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5404,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R (R u45 (R Z2320 u13 13) 45) u46 46) u61 61),(R (R Z6747 u64 64) u128 128),(R (R (R u45 (R Z2320 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2320 u13 13) 45) u46 46) u61 61)⟩,⟨Z3203,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u4 Z555 4),Z4677,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1814,Z5749,Z1814,Z1814⟩,⟨Z2639,(R Z6917 u13 13),Z2639,Z2639⟩,⟨Z3633,(R Z7693 u46 46),Z3633,Z3633⟩⟩,⟨⟨(R u27 Z935 27),(R (R Z5138 u86 86) u106 106),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1984,Z5857,Z1984,Z1984⟩,⟨(R u53 Z2756 53),Z7073,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4270,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1314,(R Z5298 u87 87),Z1314,Z1314⟩,⟨Z2216,(R (R Z6398 u64 64) u128 128),Z2216,Z2216⟩,⟨(R u121 Z2976 121),(R Z7294 u13 13),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4555 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5662,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R Z2452 u79 79),(R (R Z6792 u64 64) u128 128),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7530 u64 64) u128 128),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4702,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u68 Z1853 68),(R Z5774 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2675,(R (R Z6958 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3696,(R Z7760 u47 47),Z3696,Z3696⟩⟩,⟨⟨(R u4 Z990 4),(R Z5160 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2024,Z5954,Z2024,Z2024⟩,⟨(R u53 Z2808 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4303,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u27 Z1344 27),Z5354,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2238,Z6526,Z2238,Z2238⟩,⟨(R u121 Z3026 121),(R (R (R Z7352 u13 13) u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4578 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5691,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2495,Z6831,Z2495,Z2495⟩,⟨Z3454,Z7586,Z3454,Z3454⟩⟩,⟨⟨(R (R u15 (R Z728 u13 13) 15) u47 47),Z4730,(R (R u15 (R Z728 u13 13) 15) u47 47),(R (R u15 (R Z728 u13 13) 15) u47 47)⟩,⟨(R u117 Z1900 117),Z5798,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2707,Z6999,Z2707,Z2707⟩,⟨Z3737,(R Z7800 u47 47),Z3737,Z3737⟩⟩,⟨⟨Z1077,(R Z5184 u86 86),Z1077,Z1077⟩,⟨Z2053,(R Z6038 u13 13),Z2053,Z2053⟩,⟨Z2871,Z7150,Z2871,Z2871⟩,(R (R Z4122 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4494,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1431 96),(R Z5377 u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2273,(R (R Z6686 u64 64) u128 128),Z2273,Z2273⟩,⟨Z3093,(R (R Z7422 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R Z490 u106 106),Z4606,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1761,(R Z5713 u106 106),Z1761,Z1761⟩,⟨Z2582,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2582,Z2582⟩,⟨Z3540,Z7633,Z3540,Z3540⟩⟩,⟨⟨Z864,(R Z5079 u86 86),Z864,Z864⟩,⟨Z1957,Z5814,Z1957,Z1957⟩,⟨(R u53 Z2735 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3784,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3784,Z3784⟩⟩,⟨⟨Z1146,(R Z5247 u87 87),Z1146,Z1146⟩,⟨Z2078,Z6162,Z2078,Z2078⟩,⟨(R Z2910 u128 128),(R (R Z7184 u13 13) u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩,(R Z4178 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4237 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1288,(R (R Z5276 u87 87) u106 106),Z1288,Z1288⟩,⟨(R Z2159 u46 46),Z6302,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2947 57),(R Z7262 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4534,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1518,Z5408,Z1518,Z1518⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z6764 u13 13),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7492,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4681,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1822 4),(R Z5754 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2658,(R (R (R Z6931 u13 13) u64 64) u128 128),Z2658,Z2658⟩,⟨Z3644,(R (R Z7704 u64 64) u128 128),Z3644,Z3644⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z5145 u86 86),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R Z2001 u47 47),Z5861,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2760 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4278,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1326,(R Z5302 u87 87),Z1326,Z1326⟩,⟨Z2221,Z6422,Z2221,Z2221⟩,⟨(R Z2998 u106 106),(R Z7301 u13 13),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4564 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1637 96),(R Z5667 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6800,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3333,(R Z7558 u47 47),Z3333,Z3333⟩⟩,⟨⟨(R u14 Z664 14),Z4708,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u68 Z1860 68),(R Z5778 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2691,(R Z6967 u46 46),Z2691,Z2691⟩,⟨Z3712,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3712,Z3712⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5164 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2028,Z5970,Z2028,Z2028⟩,⟨(R u53 Z2818 53),Z7129,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4312,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u27 Z1352 27),Z5360,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2242,(R (R Z6565 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u121 Z3037 121),(R (R Z7366 u13 13) u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4583 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1692 65),Z5695,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2504 u128 128),(R Z6844 u46 46),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3467,(R Z7593 u46 46),Z3467,Z3467⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R (R Z5062 u86 86) u87 87),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1924,Z5802,Z1924,Z1924⟩,⟨Z2714,Z7007,Z2714,Z2714⟩,⟨Z3756,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3756,Z3756⟩⟩,⟨⟨Z1093,(R Z5189 u86 86),Z1093,Z1093⟩,⟨Z2060,(R (R Z6098 u64 64) u128 128),Z2060,Z2060⟩,⟨(R Z2883 u64 64),(R (R Z7157 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4143 u86 86)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4501,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1438 96),(R Z5381 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2278,(R (R Z6710 u64 64) u128 128),Z2278,Z2278⟩,⟨(R Z3100 u128 128),Z7444,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u27 (R u15 Z499 15) 27),Z4612,(R u27 (R u15 Z499 15) 27),(R u27 (R u15 Z499 15) 27)⟩,⟨Z1765,Z5719,Z1765,Z1765⟩,⟨Z2602,Z6892,Z2602,Z2602⟩,⟨Z3563,(R Z7648 u46 46),Z3563,Z3563⟩⟩,⟨⟨Z888,(R Z5085 u86 86),Z888,Z888⟩,⟨Z1965,Z5841,Z1965,Z1965⟩,⟨(R u117 Z2740 117),(R Z7049 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3799,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3799,Z3799⟩⟩,⟨⟨Z1182,(R Z5252 u87 87),Z1182,Z1182⟩,⟨Z2082,Z6174,Z2082,Z2082⟩,⟨(R u57 Z2921 57),(R Z7199 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4186 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4242 u87 87),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1300,(R Z5282 u87 87),Z1300,Z1300⟩,⟨Z2189,Z6330,Z2189,Z2189⟩,⟨(R u57 Z2951 57),(R Z7280 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z4545,(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5412,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨Z2432,(R Z6773 u13 13),Z2432,Z2432⟩,⟨(R (R Z3233 u61 61) u64 64),Z7506,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4686,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u4 Z1831 4),(R Z5759 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2662,Z6940,Z2662,Z2662⟩,⟨Z3674,(R Z7737 u46 46),Z3674,Z3674⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5150 u86 86) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2010,Z5865,Z2010,Z2010⟩,⟨(R u117 Z2780 117),(R (R Z7094 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4291,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1335,(R Z5307 u87 87),Z1335,Z1335⟩,⟨Z2225,Z6454,Z2225,Z2225⟩,⟨(R u57 Z3002 57),(R (R (R Z7306 u13 13) u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4569 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1644 96),(R Z5671 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2481,Z6808,Z2481,Z2481⟩,⟨Z3351,(R (R Z7566 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R u14 (R Z675 u13 13) 14) u46 46),Z4718,(R (R u14 (R Z675 u13 13) 14) u46 46),(R (R u14 (R Z675 u13 13) 14) u46 46)⟩,⟨Z1871,(R Z5782 u106 106),Z1871,Z1871⟩,⟨Z2698,(R Z6978 u46 46),Z2698,Z2698⟩,⟨Z3719,(R Z7788 u47 47),Z3719,Z3719⟩⟩,⟨⟨(R u68 Z1013 68),(R Z5176 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2033,Z6002,Z2033,Z2033⟩,⟨(R u53 Z2822 53),Z7138,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4473 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u27 Z1364 27),Z5366,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2254,(R Z6642 u47 47),Z2254,Z2254⟩,⟨Z3068,(R (R (R Z7391 u13 13) u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z431 65),(R Z4588 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1706,Z5703,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6853 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3527,Z7603,Z3527,Z3527⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z5067 u86 86) u87 87),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1945 u46 46),Z5806,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2718,(R (R Z7015 u64 64) u128 128),Z2718,Z2718⟩,⟨Z3762,(R Z7824 u47 47),Z3762,Z3762⟩⟩,⟨⟨Z1100,(R Z5196 u87 87),Z1100,Z1100⟩,⟨Z2065,Z6126,Z2065,Z2065⟩,⟨Z2897,(R (R Z7167 u46 46) u47 47),Z2897,Z2897⟩,(R (R Z4150 u86 86) u106 106)⟩⟩,⟨⟨⟨Z228,Z4507,Z228,Z228⟩,⟨(R u93 Z1476 93),Z5389,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R Z2290 u106 106),Z6725,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3104 u128 128),(R (R Z7452 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4619,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1787,Z5735,Z1787,Z1787⟩,⟨Z2609,Z6899,Z2609,Z2609⟩,⟨Z3574,(R Z7657 u47 47),Z3574,Z3574⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z5128 u86 86) u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1970,Z5846,Z1970,Z1970⟩,⟨(R u117 Z2745 117),(R Z7057 u13 13),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3805⟩,⟨⟨(R Z1207 u32 32),(R Z5257 u87 87),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2091 57),Z6226,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2930 121),(R Z7212 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4206 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4217 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1235,(R Z5267 u87 87),Z1235,Z1235⟩,⟨(R u121 Z2125 121),(R Z6254 u13 13),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2937 121),Z7228,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4514 u106 106),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5401,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z6742,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z7478 u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4673,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1805,Z5746,Z1805,Z1805⟩,⟨Z2634,(R Z6913 u46 46),Z2634,Z2634⟩,⟨Z3586,(R Z7683 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R u27 Z922 27),(R Z5134 u86 86),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1975,Z5852,Z1975,Z1975⟩,⟨Z2753,(R (R Z7065 u13 13) u47 47),Z2753,Z2753⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4252 u87 87),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1311,(R Z5295 u87 87),Z1311,Z1311⟩,⟨Z2213,Z6358,Z2213,Z2213⟩,⟨(R u57 Z2956 57),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4552,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u27 Z1571 27),(R Z5653 u106 106),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6787,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7521 u64 64) u128 128),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4696,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1838 4),(R Z5771 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2668,Z6953,Z2668,Z2668⟩,⟨Z3686,(R (R Z7747 u64 64) u128 128),Z3686,Z3686⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5156 u86 86) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2018,Z5870,Z2018,Z2018⟩,⟨(R u117 Z2787 117),Z7100,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4299,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1340,(R Z5312 u87 87),Z1340,Z1340⟩,⟨Z2234,Z6494,Z2234,Z2234⟩,⟨(R u57 Z3013 57),(R (R (R Z7342 u13 13) u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4574 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5677,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2489,Z6821,Z2489,Z2489⟩,⟨Z3373,Z7579,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z711 15),Z4723,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u53 Z1887 53),(R Z5787 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2704,(R (R Z6991 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3729,(R (R Z7796 u64 64) u128 128),Z3729,Z3729⟩⟩,⟨⟨(R u53 Z1039 53),(R Z5181 u86 86),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2047,Z6022,Z2047,Z2047⟩,⟨(R u117 Z2844 117),Z7145,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3930⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4489,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u27 Z1398 27),(R Z5373 u106 106),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2264,(R (R Z6670 u64 64) u128 128),Z2264,Z2264⟩,⟨(R Z3078 u64 64),Z7398,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z469,Z4600,Z469,Z469⟩,⟨Z1744,(R Z5708 u106 106),Z1744,Z1744⟩,⟨Z2560,(R (R Z6873 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3536,(R Z7630 u47 47),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z843 65),(R Z5076 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1950 u46 46),Z5811,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2726 53),(R (R Z7031 u46 46) u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3780,(R Z7833 u46 46),Z3780,Z3780⟩⟩,⟨⟨Z1134,(R Z5205 u87 87),Z1134,Z1134⟩,⟨Z2073,Z6150,Z2073,Z2073⟩,⟨(R Z2907 u128 128),(R Z7173 u13 13),(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R Z4170 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4230 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1270 121),(R (R Z5273 u87 87) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,(R (R Z6278 u13 13) u46 46),Z2151,Z2151⟩,⟨(R u121 Z2944 121),(R Z7253 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z281,Z4528,Z281,Z281⟩,⟨(R (R u93 Z1499 93) u125 125),Z5405,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2388,Z6753,Z2388,Z2388⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7488 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4678,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1815,Z5750,Z1815,Z1815⟩,⟨Z2644,(R Z6923 u13 13),Z2644,Z2644⟩,⟨Z3637,(R (R Z7696 u64 64) u128 128),Z3637,Z3637⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5139 u86 86),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1990,Z5858,Z1990,Z1990⟩,⟨(R u53 Z2757 53),Z7077,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4273 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1316,(R Z5299 u87 87),Z1316,Z1316⟩,⟨Z2217,Z6402,Z2217,Z2217⟩,⟨(R u121 Z2977 121),(R Z7296 u13 13),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4561 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1633 96),(R Z5663 u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6793,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R Z3263 u125 125),(R Z7535 u46 46),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z595,Z4705,Z595,Z595⟩,⟨(R u68 Z1854 68),(R Z5775 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2677,Z6961,Z2677,Z2677⟩,⟨Z3707,(R (R Z7762 u64 64) u128 128),Z3707,Z3707⟩⟩,⟨⟨(R u68 Z999 68),(R Z5161 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2025,Z5958,Z2025,Z2025⟩,⟨(R u53 Z2809 53),(R Z7124 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4305,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u27 Z1346 27),Z5356,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2239,(R (R Z6530 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u121 Z3027 121),(R (R Z7358 u13 13) u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4579 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1663 1),Z5692,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2498,Z6833,Z2498,Z2498⟩,⟨Z3456,(R (R Z7587 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R (R u15 (R Z729 u13 13) 15) u47 47),Z4731,(R (R u15 (R Z729 u13 13) 15) u47 47),(R (R u15 (R Z729 u13 13) 15) u47 47)⟩,⟨(R u117 Z1903 117),Z5799,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2709,(R (R Z7000 u64 64) u128 128),Z2709,Z2709⟩,⟨Z3738,(R Z7804 u46 46),Z3738,Z3738⟩⟩,⟨⟨Z1087,(R Z5186 u86 86),Z1087,Z1087⟩,⟨Z2056,Z6062,Z2056,Z2056⟩,⟨Z2878,(R (R Z7151 u64 64) u128 128),Z2878,Z2878⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4496,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1432 96),(R Z5378 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2274,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2274,Z2274⟩,⟨Z3094,Z7428,Z3094,Z3094⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4608,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1762 u106 106),(R Z5714 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2583,(R (R Z6883 u64 64) u128 128),Z2583,Z2583⟩,⟨Z3542,Z7635,Z3542,Z3542⟩⟩,⟨⟨Z873,(R Z5081 u86 86),Z873,Z873⟩,⟨Z1959,Z5815,Z1959,Z1959⟩,⟨(R (R u53 Z2736 53) u61 61),Z7038,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3786,(R (R Z7842 u64 64) u128 128),Z3786,Z3786⟩⟩,⟨⟨Z1151,(R (R Z5248 u87 87) u106 106),Z1151,Z1151⟩,⟨Z2079,(R (R Z6165 u64 64) u128 128),Z2079,Z2079⟩,⟨(R Z2911 u128 128),(R (R (R Z7187 u13 13) u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩,(R Z4181 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4238 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1290,(R Z5278 u87 87),Z1290,Z1290⟩,⟨Z2160,Z6306,Z2160,Z2160⟩,⟨(R u57 Z2948 57),(R (R Z7264 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z329 u79 79),Z4537,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u14 Z1519 14),Z5409,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z6766 u13 13),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3209 u125 125),Z7494,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u4 Z564 4),Z4682,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1825 4),(R Z5755 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2659,Z6934,Z2659,Z2659⟩,⟨Z3645,(R Z7723 u46 46),Z3645,Z3645⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z5146 u86 86),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z2002 u47 47),Z5862,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2761 53),Z7085,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4286,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1328,(R Z5303 u87 87),Z1328,Z1328⟩,⟨Z2222,Z6425,Z2222,Z2222⟩,⟨Z2999,(R Z7302 u13 13),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z365 68),(R Z4565 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1638 96),(R Z5668 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2476 u46 46) u47 47),(R Z6802 u46 46),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3337,(R (R Z7560 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u14 Z666 14),Z4713,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u68 Z1862 68),(R Z5779 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2693,Z6969,Z2693,Z2693⟩,⟨Z3713,(R Z7779 u47 47),Z3713,Z3713⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5172 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2029,Z5974,Z2029,Z2029⟩,⟨(R u53 Z2819 53),(R Z7133 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4469,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u27 Z1355 27),Z5361,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2243,(R (R Z6566 u64 64) u128 128),Z2243,Z2243⟩,⟨(R u121 Z3039 121),(R (R (R Z7369 u13 13) u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4585 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1694 65),Z5697,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2505 u128 128),(R Z6845 u47 47),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3489,(R (R Z7596 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R (R (R Z5063 u86 86) u87 87) u106 106),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1931,Z5803,Z1931,Z1931⟩,⟨Z2715,(R (R Z7008 u64 64) u128 128),Z2715,Z2715⟩,⟨Z3758,(R (R Z7817 u64 64) u128 128),Z3758,Z3758⟩⟩,⟨⟨Z1097,(R Z5190 u86 86),Z1097,Z1097⟩,⟨Z2061,(R Z6106 u13 13),Z2061,Z2061⟩,⟨Z2891,(R Z7159 u46 46),Z2891,Z2891⟩,(R Z4145 u86 86)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4502,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1439 96),Z5386,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2285,Z6713,Z2285,Z2285⟩,⟨(R Z3101 u128 128),Z7445,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u27 (R u15 Z505 15) 27),Z4613,(R u27 (R u15 Z505 15) 27),(R u27 (R u15 Z505 15) 27)⟩,⟨Z1771,Z5721,Z1771,Z1771⟩,⟨Z2606,Z6895,Z2606,Z2606⟩,⟨Z3566,(R Z7649 u47 47),Z3566,Z3566⟩⟩,⟨⟨Z899,(R Z5086 u86 86),Z899,Z899⟩,⟨Z1966,Z5842,Z1966,Z1966⟩,⟨(R u117 Z2741 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3800,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3800,Z3800⟩⟩,⟨⟨Z1186,(R Z5253 u87 87),Z1186,Z1186⟩,⟨Z2083,Z6194,Z2083,Z2083⟩,⟨(R u57 Z2926 57),(R (R Z7201 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4187 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4245 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1302,(R Z5283 u87 87),Z1302,Z1302⟩,⟨Z2191,(R Z6334 u46 46),Z2191,Z2191⟩,⟨(R u57 Z2952 57),(R (R Z7282 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z334,Z4546,Z334,Z334⟩,⟨(R u93 Z1533 93),Z5413,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2433,(R Z6774 u13 13),Z2433,Z2433⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7508 u46 46),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4689,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1833 4),(R Z5760 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2663,(R Z6942 u46 46),Z2663,Z2663⟩,⟨Z3675,(R Z7738 u47 47),Z3675,Z3675⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5151 u86 86) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2011,Z5866,Z2011,Z2011⟩,⟨(R u117 Z2781 117),Z7096,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4293,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1336,(R Z5308 u87 87),Z1336,Z1336⟩,⟨Z2226,Z6469,Z2226,Z2226⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7310 u13 13),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4570 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1646 96),Z5673,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2482,Z6809,Z2482,Z2482⟩,⟨Z3353,Z7568,Z3353,Z3353⟩⟩,⟨⟨(R (R u14 (R Z676 u13 13) 14) u46 46),Z4719,(R (R u14 (R Z676 u13 13) 14) u46 46),(R (R u14 (R Z676 u13 13) 14) u46 46)⟩,⟨(R u53 Z1874 53),(R Z5783 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2699,Z6980,Z2699,Z2699⟩,⟨Z3721,(R (R Z7790 u64 64) u128 128),Z3721,Z3721⟩⟩,⟨⟨(R u68 Z1015 68),(R Z5177 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2038,Z6006,Z2038,Z2038⟩,⟨(R u117 Z2833 117),Z7139,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4474 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u27 Z1367 27),Z5369,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2256,Z6646,Z2256,Z2256⟩,⟨Z3072,(R (R (R Z7392 u13 13) u46 46) u47 47),Z3072,Z3072⟩⟩,⟨⟨Z436,Z4594,Z436,Z436⟩,⟨Z1712,Z5704,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6855 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3528,(R (R Z7604 u64 64) u128 128),Z3528,Z3528⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5069 u86 86) u87 87),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1946 u46 46),Z5807,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2721 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3763,(R (R Z7827 u46 46) u47 47),Z3763,Z3763⟩⟩,⟨⟨Z1101,(R (R Z5198 u87 87) u106 106),Z1101,Z1101⟩,⟨Z2066,Z6129,Z2066,Z2066⟩,⟨Z2898,(R Z7168 u46 46),Z2898,Z2898⟩,(R (R Z4151 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u14 Z237 14),Z4509,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R u93 Z1479 93),Z5397,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R Z2291 u106 106),(R Z6732 u13 13),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3158,(R Z7457 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R Z543 u91 91),Z4652,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1789,Z5737,Z1789,Z1789⟩,⟨Z2610,(R (R Z6900 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3575,(R (R Z7659 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z914,(R Z5129 u86 86),Z914,Z914⟩,⟨Z1971,Z5848,Z1971,Z1971⟩,⟨(R u117 Z2747 117),(R Z7058 u13 13),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3806⟩,⟨⟨(R Z1208 u32 32),(R (R Z5258 u87 87) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2093 57),(R (R Z6230 u64 64) u128 128),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2932 121),Z7220,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4209 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27802 ok27802)
