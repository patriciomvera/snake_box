import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s28599 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506559) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 139654889193596) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 1022424878693253158) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140753663525040) (lf 792721501656055840) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1646745) (lf 1144026464598868044) (lf 1646745) (lf 1646745)) (node (lf 12685025445) (lf 8043708259921224646714) (lf 12685025445) (lf 12685025445)) (node (lf 1728595) (lf 16846127198) (lf 1728595) (lf 1728595)) (node (lf 17248755897) (lf 828759094768107568) (lf 17248755897) (lf 17248755897))) (node (node (lf 14161191059) (lf 1144013272002838580) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 1144031961552699476) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733373595) (lf 6493974567954688507918) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293453) (lf 891817186132803646) (lf 3293453) (lf 3293453))) (node (node (lf 14698111123) (lf 139650057355316) (lf 14698111123) (lf 14698111123)) (node (lf 16980091061) (lf 124809334915092) (lf 16980091061) (lf 16980091061)) (node (lf 893027) (lf 972858890352525332) (lf 893027) (lf 893027)) (lf 3227975))) (node (node (node (lf 1597575) (lf 13825531982) (lf 1597575) (lf 1597575)) (node (lf 15369412773) (lf 9371873829932193398836) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 1022421581366280248) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 855771896439357472) (lf 2007219) (lf 2007219))) (node (node (lf 7453250302387237781643) (lf 139646433132549) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 9371972912422530613306) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 666609716973174796) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711436586065756268) (lf 891809490222497840) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 810731505810817156) (lf 1135009371282964538) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091735) (lf 9372081014206750490710) (lf 105015777091735) (lf 105015777091735)) (node (lf 8523604047) (lf 1153022669206519822) (lf 8523604047) (lf 8523604047)) (node (lf 3227927) (lf 1153040265150922822) (lf 3227927) (lf 3227927))) (node (node (lf 12684845205) (lf 119859250413626) (lf 12684845205) (lf 12684845205)) (node (lf 139650796011678) (lf 124804636852246) (lf 139650796011678) (lf 139650796011678)) (node (lf 2056431) (lf 990888685111476246) (lf 2056431) (lf 2056431)) (lf 3391835))) (node (node (node (lf 1613957) (lf 918833289090400308) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 7600896327959819272246) (lf 1384489) (lf 1384489)) (node (lf 12249124496039062568972) (lf 15235514556) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7852564565) (lf 846773497975144484) (lf 7852564565) (lf 7852564565))) (node (node (lf 113810124955787) (lf 1080989263955099748) (lf 113810124955787) (lf 113810124955787)) (node (lf 12148170899) (lf 8486484170782192386124) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 1153011673955860492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544365527102) (lf 990900782021263416) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7896026205551422750854) (lf 1144027565653999694) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655861) (lf 103363489062924) (lf 3825655861) (lf 3825655861)) (node (lf 1859747) (lf 78072305664014) (lf 1859747) (lf 1859747)) (lf 3211559)) (node (node (lf 990879889287708812) (lf 117661569302606) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 14161600707) (lf 1130504672277626912) (lf 14161600707) (lf 14161600707)) (node (lf 16980517101) (lf 1153040261929697302) (lf 16980517101) (lf 16980517101)) (lf 3178857))) (node (node (node (lf 335897) (lf 918836583665713159) (lf 335897) (lf 335897)) (node (lf 12416589993) (lf 9371909859828724056118) (lf 12416589993) (lf 12416589993)) (node (lf 130855776895174) (lf 124807723860036) (lf 130855776895174) (lf 130855776895174)) (node (lf 2089207) (lf 846773498109362214) (lf 2089207) (lf 2089207))) (node (node (lf 9731956877) (lf 13691502668) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 8855401038958056620110) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 882782499087351820) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 972886383780364358) (lf 3260675) (lf 3260675))) (node (node (lf 10805780629) (lf 1080989265498603620) (lf 10805780629) (lf 10805780629)) (node (lf 11585104749883086422042) (lf 124807187382286) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 57731273252903) (lf 6789194534027151147028) (lf 57731273252903) (lf 57731273252903)) (lf 3506491)) (node (node (lf 855771900802187414) (lf 138552827412566) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1630279) (lf 137999447556128) (lf 1630279) (lf 1630279)) (node (lf 17114734831) (lf 120956614672410) (lf 17114734831) (lf 17114734831)) (lf 3252619)))) (node (node (node (node (lf 286727) (lf 117658348478550) (lf 286727) (lf 286727)) (node (lf 55528894275619) (lf 7600896326860307644468) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973286983) (lf 124805710594086) (lf 5973286983) (lf 5973286983)) (node (lf 958515) (lf 990893083829141536) (lf 958515) (lf 958515))) (node (node (lf 1006739467) (lf 981897977524863054) (lf 1006739467) (lf 1006739467)) (node (lf 15906349233) (lf 981886979388637242) (lf 15906349233) (lf 15906349233)) (node (lf 5704933395) (lf 17181925596) (lf 5704933395) (lf 5704933395)) (node (lf 135256306548920) (lf 891816092124102704) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 12013756563) (lf 100066162016310) (lf 12013756563) (lf 12013756563)) (node (lf 31339772698647) (lf 1144039658134208596) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020867820175514) (lf 990879888481452046) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3244303) (lf 140752253861950) (lf 3244303) (lf 3244303))) (node (node (lf 102815008776339) (lf 12214501430) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341815) (lf 124804502716436) (lf 4228341815) (lf 4228341815)) (node (lf 909387) (lf 140747421319188) (lf 909387) (lf 909387)) (lf 3375437))) (node (node (node (lf 1335443) (lf 14630469637) (lf 1335443) (lf 1335443)) (node (lf 10846928731713944436742) (lf 9371909858729212428340) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 6107521035) (lf 138001058086968) (lf 6107521035) (lf 6107521035)) (node (lf 2023603) (lf 882793494874718240) (lf 2023603) (lf 2023603))) (node (node (lf 1207006482449645572) (lf 981902375571374166) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16174686377) (lf 7896134317226884448332) (lf 16174686377) (lf 16174686377)) (node (lf 12544308436063486623764) (lf 675616916227932172) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 208915598835820) (lf 120958090985520) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 84023517546404981246148614) (lf 981896879556739148) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642841255) (lf 9372081016405773746266) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364418639) (lf 855762000834707470) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195163) (lf 140750776680518) (lf 3195163) (lf 3195163))) (node (node (lf 14832607387) (lf 138550948364346) (lf 14832607387) (lf 14832607387)) (node (lf 3825606689) (lf 1130491477735243802) (lf 3825606689) (lf 3825606689)) (node (lf 1859755) (lf 855787293360242710) (lf 1859755) (lf 1859755)) (lf 3539291))) (node (node (node (lf 319495) (lf 1144013270325116980) (lf 319495) (lf 319495)) (node (lf 7046766631) (lf 7600977392753112088630) (lf 7046766631) (lf 7046766631)) (node (lf 990904631520952460) (lf 16845865054) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007269) (lf 990893084097576996) (lf 2007269) (lf 2007269))) (node (node (lf 927828394321764486) (lf 1080990363466727526) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12550824099) (lf 9371972922318135263308) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 7969786150348663422988) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153061709118619886) (lf 140752253812792) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 3825410071) (lf 126454441230420) (lf 3825410071) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 1022424876948422668) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 57731139018789) (lf 6789077440436839301140) (lf 57731139018789) (lf 57731139018789)) (lf 3326247)) (node (node (lf 990895282853150860) (lf 138552290541646) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 55530505150531) (lf 1022421579755667488) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906676941) (lf 6493974574551758274586) (lf 15906676941) (lf 15906676941)) (lf 3342697))) (node (node (node (lf 1187975) (lf 1135009369000722439) (lf 1187975) (lf 1187975)) (node (lf 3959775243) (lf 9371981917422762115126) (lf 3959775243) (lf 3959775243)) (node (lf 130855776862350) (lf 1022435875957178438) (lf 130855776862350) (lf 130855776862350)) (node (lf 17114783975) (lf 828753597881057318) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456909) (lf 14631026778) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447573) (lf 8486484171881704013902) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691760790363645214744) (lf 120955675066380) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3547567) (lf 120960776110168) (lf 3547567) (lf 3547567))) (node (node (lf 14563942553) (lf 1135033560538775654) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150620029098) (lf 138003474399246) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135805189808295) (lf 792714904586289172) (lf 135805189808295) (lf 135805189808295)) (lf 3408193)) (node (node (lf 1318945) (lf 131956025983066) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 1022418281489170468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718415) (lf 7231862355198526914592) (lf 17114718415) (lf 17114718415)) (lf 3375485)))) (node (node (node (node (lf 286739) (lf 131951999639664) (lf 286739) (lf 286739)) (node (lf 88255274414891845003001860) (lf 9371783757939645825076) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 124807187660848) (lf 7047028805) (lf 7047028805)) (node (lf 811091) (lf 855787294031331360) (lf 811091) (lf 811091))) (node (node (lf 9597722763) (lf 1144027563506122757) (lf 9597722763) (lf 9597722763)) (node (lf 15906152589) (lf 8855401027962940342330) (lf 15906152589) (lf 15906152589)) (node (lf 14698602707) (lf 17181925470) (lf 14698602707) (lf 14698602707)) (node (lf 1040507) (lf 103365905023024) (lf 1040507) (lf 1040507))) (node (node (lf 46732801122323) (lf 1135007172259708982) (lf 46732801122323) (lf 46732801122323)) (node (lf 93694038668630720082395158) (lf 1144052852273938516) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16980353243) (lf 747675609777618958) (lf 16980353243) (lf 16980353243)) (node (lf 3178773) (lf 891820484667686980) (lf 3178773) (lf 3178773))) (node (node (lf 120409073901723) (lf 126456051843126) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911309471) (lf 1022407285433204758) (lf 105015911309471) (lf 105015911309471)) (node (lf 614443) (lf 7969714098252183502870) (lf 614443) (lf 614443)) (lf 3375445))) (node (node (node (lf 1089541) (lf 15435874309) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 9371927873127721943092) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758980235) (lf 107764756799556) (lf 13758980235) (lf 13758980235)) (node (lf 1859795) (lf 1153040262600785952) (lf 1859795) (lf 1859795))) (node (node (lf 1187981) (lf 1135024762902249558) (lf 1187981) (lf 1187981)) (node (lf 3691421747) (lf 8855365009061525962828) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721043) (lf 6051252709085342334988) (lf 52232775721043) (lf 52232775721043)) (node (lf 9445872513900345131228) (lf 120958897029176) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100615985488019) (lf 1135019266887614540) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 9372081023002843512934) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520355442720) (lf 1153029266276384782) (lf 193520355442720) (lf 193520355442720)) (node (lf 3359011) (lf 140752254074968) (lf 3359011) (lf 3359011))) (node (node (lf 12684894349) (lf 117661435084876) (lf 12684894349) (lf 12684894349)) (node (lf 175925618933792) (lf 124809334964250) (lf 175925618933792) (lf 175925618933792)) (node (lf 9224444023323630321834) (lf 103364160110614) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3490145))) (node (node (node (lf 1368199) (lf 981884783385329718) (lf 1368199) (lf 1368199)) (node (lf 3825606697) (lf 9371864823832450269238) (lf 3825606697) (lf 3825606697)) (node (lf 1062970472097415308) (lf 17181409403) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16443547829) (lf 140750106165284) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288473615) (lf 1135039056553410672) (lf 3288473615) (lf 3288473615)) (node (lf 29140480991253) (lf 9372081008709192351820) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 846777894411108364) (lf 118211661586583) (lf 118211661586583)) (node (lf 1148555360443678910) (lf 891817192441036862) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5972893717) (lf 981902377114878038) (lf 5972893717) (lf 5972893717)) (node (lf 12416639145) (lf 138003474382860) (lf 12416639145) (lf 12416639145)) (node (lf 1099008066820260036) (lf 6493974571253223391252) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3408183)) (node (node (lf 88521357582479) (lf 15301640276) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681115941660810297348) (lf 1130512368859136032) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941709) (lf 1153011674895384602) (lf 1941709) (lf 1941709)) (lf 3457393))) (node (node (node (lf 1187973) (lf 112159246417996) (lf 1187973) (lf 1187973)) (node (lf 12550758563) (lf 7600977394952135344186) (lf 12550758563) (lf 12550758563)) (node (lf 647241) (lf 138001997611078) (lf 647241) (lf 647241)) (node (lf 16577781943) (lf 891803991993270310) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 16912728188) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 9298185947122674466894) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 140746884448268) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 14765490280) (lf 3227913) (lf 3227913))) (node (node (lf 50031738707979) (lf 100067638165556) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227823600260169882) (lf 1022405086275698708) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870067985174806694) (lf 1153022669609173012) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457347)) (node (node (lf 10805829777) (lf 131956697071716) (lf 10805829777) (lf 10805829777)) (node (lf 118211393151171) (lf 1022425978070679588) (lf 118211393151171) (lf 118211393151171)) (node (lf 13577312605488510992432) (lf 7305658338692754096160) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 12483354682) (lf 1335429) (lf 1335429)) (node (lf 15369281699) (lf 9298077846437966217268) (lf 15369281699) (lf 15369281699)) (node (lf 13490512069) (lf 124809335144496) (lf 13490512069) (lf 13490512069)) (node (lf 2023669) (lf 103364831281184) (lf 2023669) (lf 2023669))) (node (node (lf 11476787339) (lf 125353251864660) (lf 11476787339) (lf 11476787339)) (node (lf 1062946280492531852) (lf 9298140900131284402234) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14698569875) (lf 6051198665889813790732) (lf 14698569875) (lf 14698569875)) (node (lf 2089211) (lf 7305793455477668479024) (lf 2089211) (lf 2089211))) (node (node (lf 83418980840614172431630340) (lf 102265185271866) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091763) (lf 8486529212276024311894) (lf 105015777091763) (lf 105015777091763)) (node (lf 6376087631) (lf 1153018271159943182) (lf 6376087631) (lf 6376087631)) (node (lf 3293461) (lf 140752253911108) (lf 3293461) (lf 3293461))) (node (node (lf 10805797005) (lf 112162668904506) (lf 10805797005) (lf 10805797005)) (node (lf 105015844192414) (lf 1022424877619511318) (lf 105015844192414) (lf 105015844192414)) (node (lf 2056429) (lf 738672808569372694) (lf 2056429) (lf 2056429)) (lf 3408215))) (node (node (node (lf 565253) (lf 16912523388) (lf 565253) (lf 565253)) (node (lf 1035920284480454790) (lf 9298239976024551850036) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504387) (lf 118759873077336) (lf 14698504387) (lf 14698504387)) (node (lf 2007157) (lf 140748226543648) (lf 2007157) (lf 2007157))) (node (node (lf 9961593089371192508422) (lf 1080983766396960858) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3959873587) (lf 1144026463994544204) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 7969714092754625363980) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 990896383974686776) (lf 2089087) (lf 2089087))) (node (node (lf 6715326495144419672198) (lf 981897979068366926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 1022398488668962828) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 811043) (lf 1153040261392826382) (lf 811043) (lf 811043)) (node (lf 3227941) (lf 17181671518) (lf 3227941) (lf 3227941))) (node (node (lf 14832279693) (lf 131955086458956) (lf 14832279693) (lf 14832279693)) (node (lf 13356277955) (lf 1022407286104293408) (lf 13356277955) (lf 13356277955)) (node (lf 8389501029) (lf 882787996645490710) (lf 8389501029) (lf 8389501029)) (lf 3457381))) (node (node (node (lf 335877) (lf 1135007170716205110) (lf 335877) (lf 335877)) (node (lf 11879653543) (lf 9371873831031705026614) (lf 11879653543) (lf 11879653543)) (node (lf 6375989263) (lf 140752723623998) (lf 6375989263) (lf 6375989263)) (node (lf 8523800631) (lf 120957285761060) (lf 8523800631) (lf 8523800631))) (node (node (lf 139277) (lf 1144052852877934716) (lf 139277) (lf 139277)) (node (lf 11363716797751741530132) (lf 1144027563506171982) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1108004270019068054) (lf 103363489021964) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304291885296) (lf 104466221957182) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 10268893333) (lf 1035947771666677850) (lf 10268893333) (lf 10268893333)) (node (lf 833265998702641304) (lf 140752723214348) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1892455) (lf 720657310548230164) (lf 1892455) (lf 1892455)) (lf 3359035)) (node (node (lf 105014032031895) (lf 119861129461846) (lf 105014032031895) (lf 105014032031895)) (node (lf 8412634141899923931268) (lf 138003474546720) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584211023) (lf 103364428627994) (lf 7584211023) (lf 7584211023)) (lf 3424627))) (node (node (node (lf 1253521) (lf 1080976069815566412) (lf 1253521) (lf 1253521)) (node (lf 11879669901) (lf 9298077849736501100602) (lf 11879669901) (lf 11879669901)) (node (lf 925773) (lf 124809066037336) (lf 925773) (lf 925773)) (node (lf 16577667257) (lf 140752253665318) (lf 16577667257) (lf 16577667257))) (node (node (lf 3422773267) (lf 981883685417205812) (lf 3422773267) (lf 3422773267)) (node (lf 9002839869819446395028) (lf 9298239990318203011150) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696389844702937114) (lf 6124994650483552600078) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3178765) (lf 17181409384) (lf 3178765) (lf 3178765))) (node (node (lf 10671579275) (lf 12080283700) (lf 10671579275) (lf 10671579275)) (node (lf 1548475) (lf 103364025933844) (lf 1548475) (lf 1548475)) (node (lf 13282128667113555558440) (lf 140750106034196) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3293509)) (node (node (lf 87650737709102135901454371) (lf 138553901154406) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7896134315035445444742) (lf 140752723410980) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1153054011731837104) (lf 846773497706709024) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3383707))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 9297978767246163886132) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 1022425978204897318) (lf 1646665) (lf 1646665)) (node (lf 974965) (lf 792721502327144480) (lf 974965) (lf 974965))) (node (node (lf 1646761) (lf 113258758045774) (lf 1646761) (lf 1646761)) (node (lf 11879620749) (lf 8855364999165921312826) (lf 11879620749) (lf 11879620749)) (node (lf 5839167571) (lf 15235514472) (lf 5839167571) (lf 5839167571)) (node (lf 140753999134936) (lf 828759095439196208) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 10403111059) (lf 837769596852715574) (lf 10403111059) (lf 10403111059)) (node (lf 31339772796951) (lf 1080983764853276756) (lf 31339772796951) (lf 31339772796951)) (node (lf 120410684874907) (lf 6789122473134578204686) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 990910678028714046) (lf 3326221) (lf 3326221))) (node (node (lf 12550627467) (lf 102266795671606) (lf 12550627467) (lf 12550627467)) (node (lf 16980091061) (lf 138003474448404) (lf 16980091061) (lf 16980091061)) (node (lf 893003) (lf 140752253517844) (lf 893003) (lf 893003)) (lf 3260743))) (node (node (node (lf 1204363) (lf 1089620) (lf 1204363) (lf 1204363)) (node (lf 8412526037914533249156) (lf 1135006070466052148) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107537483) (lf 1022424879901212728) (lf 6107537483) (lf 6107537483)) (node (lf 2056439) (lf 855771897110446112) (lf 2056439) (lf 2056439))) (node (node (lf 1155085) (lf 139646903238740) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 9298239979323086733370) (lf 7583703081) (lf 7583703081)) (node (lf 64327403610133) (lf 1153002877862707212) (lf 64327403610133) (lf 64327403610133)) (node (lf 208915598884980) (lf 1153030368069730352) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1237015) (lf 1144016570537721914) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 8486529214475047567450) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909938767) (lf 103363623239694) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277079) (lf 120959567380550) (lf 3277079) (lf 3277079))) (node (node (lf 14832328853) (lf 125356808634426) (lf 14832328853) (lf 14832328853)) (node (lf 4228325425) (lf 137998776385558) (lf 4228325425) (lf 4228325425)) (node (lf 1958091) (lf 792716004097916950) (lf 1958091) (lf 1958091)) (lf 3440987))) (node (node (node (lf 1105927) (lf 1026919677798285319) (lf 1105927) (lf 1105927)) (node (lf 2751782949) (lf 8855274924974350483510) (lf 2751782949) (lf 2751782949)) (node (lf 121509793849541) (lf 16846127292) (lf 121509793849541) (lf 121509793849541)) (node (lf 7852564533) (lf 7969786163542802956324) (lf 7852564533) (lf 7852564533))) (node (node (lf 711647915559436422) (lf 1144039658604183652) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12550856883) (lf 8855419052257054507084) (lf 12550856883) (lf 12550856883)) (node (lf 103366625961301253300994070) (lf 6494001588452941152268) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 115457101795695841518534718) (lf 891813887597920312) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1253401) (lf 117658348077140) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 124807187365900) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876069) (lf 140747018584078) (lf 1876069) (lf 1876069)) (lf 3227943)) (node (node (lf 990895282853200020) (lf 119860592590926) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 14161633475) (lf 103364831240224) (lf 14161633475) (lf 14161633475)) (node (lf 16175177933) (lf 140752253534230) (lf 16175177933) (lf 16175177933)) (lf 3211625))) (node (node (node (lf 598041) (lf 1035930177802911802) (lf 598041) (lf 598041)) (node (lf 828759099802173604) (lf 8855419040162426601526) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 113813011087502) (lf 138001863393348) (lf 113813011087502) (lf 113813011087502)) (node (lf 2023655) (lf 990888686185218086) (lf 2023655) (lf 2023655))) (node (node (lf 10805715087) (lf 13825720398) (lf 10805715087) (lf 10805715087)) (node (lf 103915996995749) (lf 9298122896727891165262) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973401685) (lf 1153029266142167052) (lf 5973401685) (lf 5973401685)) (node (lf 3326211) (lf 120959568150598) (lf 3326211) (lf 3326211))) (node (node (lf 12416393365) (lf 1135032461027147876) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559987) (lf 138001326915598) (lf 105016045559987) (lf 105016045559987)) (node (lf 108203214782563847118798918) (lf 846773496901402644) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522875)) (node (node (lf 855771900802187406) (lf 139652339056726) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 56630687948871) (lf 140752723378208) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194319) (lf 140752253567002) (lf 16175194319) (lf 16175194319)) (lf 3449251)))) (node (node (node (node (lf 155659) (lf 119857371365381) (lf 155659) (lf 155659)) (node (lf 55528894308389) (lf 8043618184630142189620) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047028807) (lf 137999850127398) (lf 7047028807) (lf 7047028807)) (node (lf 974947) (lf 828750298675085344) (lf 974947) (lf 974947))) (node (node (lf 1812045835) (lf 1035941173053407310) (lf 1812045835) (lf 1812045835)) (node (lf 15906250893) (lf 1080966172667183162) (lf 15906250893) (lf 15906250893)) (node (lf 6107619411) (lf 15234564190) (lf 6107619411) (lf 6107619411)) (node (lf 140753998905528) (lf 972880885416919088) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 14161240211) (lf 981884784928833590) (lf 14161240211) (lf 14161240211)) (node (lf 65424767508503) (lf 1144040757645852756) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224362949183415074970) (lf 1153009475066789902) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260687) (lf 140750239809598) (lf 3260687) (lf 3260687))) (node (node (lf 120407194820755) (lf 117659958689846) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341883) (lf 140752723279892) (lf 8523341883) (lf 8523341883)) (node (lf 909355) (lf 6493947550754970746902) (lf 909355) (lf 909355)) (lf 3457357))) (node (node (node (lf 1597587) (lf 14630821978) (lf 1597587) (lf 1597587)) (node (lf 10847144904496058220550) (lf 8412697181293080428596) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893214411) (lf 124806918635576) (lf 13893214411) (lf 13893214411)) (node (lf 2056419) (lf 1153029267484344352) (lf 2056419) (lf 2056419))) (node (node (lf 1207006482650996740) (lf 1026938371845161046) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 16174686353) (lf 8043708269816829296716) (lf 16174686353) (lf 16174686353)) (node (lf 12544308434414017740820) (lf 1153003977374351372) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141304224653501) (lf 120958091067440) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10256777044238889312262) (lf 1026932875830526028) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015642841239) (lf 9371981942711529554020) (lf 105015642841239) (lf 105015642841239)) (node (lf 778329) (lf 1153025967741452302) (lf 778329) (lf 778329)) (node (lf 3244315) (lf 140750776762438) (lf 3244315) (lf 3244315))) (node (node (lf 10805747853) (lf 139650460008506) (lf 10805747853) (lf 10805747853)) (node (lf 175926021652528) (lf 103364428587034) (lf 175926021652528) (lf 175926021652528)) (node (lf 2056395) (lf 891816090379272214) (lf 2056395) (lf 2056395)) (lf 3318163))) (node (node (node (lf 581639) (lf 918834388602028086) (lf 581639) (lf 581639)) (node (lf 3288670245) (lf 8043699250522946633782) (lf 3288670245) (lf 3288670245)) (node (lf 1062962225558880396) (lf 12617318499) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007221) (lf 828752498369429540) (lf 2007221) (lf 2007221))) (node (node (lf 927828394254614662) (lf 1144040757645852677) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12550824083) (lf 9371981929517390020684) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 990888684440387596) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445881521099734106302) (lf 101162049847352) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5972893719) (lf 131951999451220) (lf 5972893719) (lf 5972893719)) (node (lf 101717107974313) (lf 1022425976460066828) (lf 101717107974313) (lf 101717107974313)) (node (lf 107598678076773038304280644) (lf 7010438369321756573716) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309873)) (node (node (lf 88521357615255) (lf 139651802185806) (lf 88521357615255) (lf 88521357615255)) (node (lf 55531042021443) (lf 1022424878290599968) (lf 55531042021443) (lf 55531042021443)) (node (lf 1941733) (lf 7969714100451206758426) (lf 1941733) (lf 1941733)) (lf 3359083))) (node (node (node (lf 1253511) (lf 1144016568389681157) (lf 1253511) (lf 1253511)) (node (lf 1400995) (lf 9298239977124063477814) (lf 1400995) (lf 1400995)) (node (lf 1071970524325265550) (lf 124809335324742) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114783959) (lf 855787294433984550) (lf 17114783959) (lf 17114783959))) (node (node (lf 11879587985) (lf 15302115428) (lf 11879587985) (lf 11879587985)) (node (lf 101716973625493) (lf 8855419053356566134862) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384969) (lf 120955675148300) (lf 14564384969) (lf 14564384969)) (node (lf 3383707) (lf 118759873036376) (lf 3383707) (lf 3383707))) (node (node (lf 14564139161) (lf 1135039058096914544) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029082) (lf 137998239514638) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108016365720846534) (lf 7010591491709087449108) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3522881)) (node (node (lf 270361) (lf 138553095848026) (lf 270361) (lf 270361)) (node (lf 98531217821735768226848774) (lf 103365099675684) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1144046262788341966) (lf 990882088712699936) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3391869)))) (node (node (node (node (lf 548899) (lf 12080685108) (lf 548899) (lf 548899)) (node (lf 10773348927599102173188) (lf 8412634130898297126964) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 729161) (lf 103365905178672) (lf 729161) (lf 729161)) (node (lf 811059) (lf 972880884343177248) (lf 811059) (lf 811059))) (node (node (lf 10403029131) (lf 1144027564110495822) (lf 10403029131) (lf 10403029131)) (node (lf 15906349197) (lf 9371909862027747311674) (lf 15906349197) (lf 15906349197)) (node (lf 14430134467) (lf 17181728872) (lf 14430134467) (lf 14430134467)) (node (lf 1007707) (lf 140750106263600) (lf 1007707) (lf 1007707))) (node (node (lf 46732801155093) (lf 1144014371514466358) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 8855419057754612645974) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353229) (lf 1153012773601722382) (lf 16980353229) (lf 16980353229)) (node (lf 3195157) (lf 972885277960503364) (lf 3195157) (lf 3195157))) (node (node (lf 120409073868947) (lf 131953610063926) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866551) (lf 1022418280549646358) (lf 140200551866551) (lf 140200551866551)) (node (lf 109412288176133264657432618) (lf 990879889018322966) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424597))) (node (node (node (lf 106501) (lf 15436128358) (lf 106501) (lf 106501)) (node (lf 100616656707747) (lf 8486529193584326639668) (lf 100616656707747) (lf 100616656707747)) (node (lf 13893198019) (lf 124807724630084) (lf 13893198019) (lf 13893198019)) (node (lf 1859763) (lf 120957017243680) (lf 1859763) (lf 1859763))) (node (node (lf 13758505101) (lf 1144031962157006934) (lf 13758505101) (lf 13758505101)) (node (lf 3959857203) (lf 9371873843126332932172) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 6493974566855176880140) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445872513900345131196) (lf 103366441812024) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118208171532435) (lf 1144026466142371916) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 9372081028500401651824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 827491) (lf 990900779202691086) (lf 827491) (lf 827491)) (node (lf 3457315) (lf 118754235891800) (lf 3457315) (lf 3457315))) (node (node (lf 14832377997) (lf 119860458373196) (lf 14832377997) (lf 14832377997)) (node (lf 1597507) (lf 138003474497562) (lf 1597507) (lf 1597507)) (node (lf 1941613) (lf 140750106050582) (lf 1941613) (lf 1941613)) (lf 3514795))) (node (node (node (lf 1630343) (lf 1026920779524898870) (lf 1630343) (lf 1630343)) (node (lf 7046832169) (lf 7896134305132256542774) (lf 7046832169) (lf 7046832169)) (node (lf 1695823) (lf 17181925564) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 990896382632509476) (lf 2023543) (lf 2023543))) (node (node (lf 139279) (lf 1144046255673950320) (lf 139279) (lf 139279)) (node (lf 31339638464533) (lf 963883575726997582) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 7010591487311040937996) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249067261) (lf 972881985733853246) (lf 17249067261) (lf 17249067261))) (node (node (lf 3825475609) (lf 1080981568917209174) (lf 3825475609) (lf 3825475609)) (node (lf 12416639129) (lf 124803965763596) (lf 12416639129) (lf 12416639129)) (node (lf 1099008066820260004) (lf 6789122476433113088020) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424567)) (node (node (lf 105014166282391) (lf 16107044948) (lf 105014166282391) (lf 105014166282391)) (node (lf 125907840311491) (lf 1022435873407041568) (lf 125907840311491) (lf 125907840311491)) (node (lf 1957999) (lf 6789194537325686030362) (lf 1957999) (lf 1957999)) (lf 3482023))) (node (node (node (lf 1253509) (lf 963882479503720524) (lf 1253509) (lf 1253509)) (node (lf 12550758539) (lf 918836584202731578) (lf 12550758539) (lf 12550758539)) (node (lf 7583948873) (lf 124807858159686) (lf 7583948873) (lf 7583948873)) (node (lf 16577650871) (lf 1153030367398641702) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 17046945918) (lf 1812111379) (lf 1812111379)) (node (lf 6936804533563976614036) (lf 9371972923417646891086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232909905947) (lf 666610816484802574) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260681) (lf 17181671612) (lf 3260681) (lf 3260681))) (node (node (lf 1270046982567772170) (lf 102266661453876) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12685107381) (lf 1130491477332590612) (lf 12685107381) (lf 12685107381)) (node (lf 62129454243941) (lf 855787293226024980) (lf 62129454243941) (lf 62129454243941)) (lf 3178821)) (node (node (lf 88521290481808) (lf 138553766936676) (lf 88521290481808) (lf 88521290481808)) (node (lf 127007486173379) (lf 1022435873675477028) (lf 127007486173379) (lf 127007486173379)) (node (lf 141303419363505) (lf 747685505382268960) (lf 141303419363505) (lf 141303419363505)) (lf 3506557)))) (node (node (node (node (lf 1138823) (lf 13691297868) (lf 1138823) (lf 1138823)) (node (lf 125906229436579) (lf 9371864822732938641460) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270279) (lf 140752723509296) (lf 14564270279) (lf 14564270279)) (node (lf 2056437) (lf 140750106132512) (lf 2056437) (lf 2056437))) (node (node (lf 13624270987) (lf 125351037140999) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877965000844) (lf 9371927876426256826426) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 981902380672499858) (lf 6493920523659648335884) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056411) (lf 882802290967740464) (lf 2056411) (lf 2056411))) (node (node (lf 10268876947) (lf 963872585442574394) (lf 10268876947) (lf 10268876947)) (node (lf 101717107957927) (lf 9298185951520720978006) (lf 101717107957927) (lf 101717107957927)) (node (lf 8523604059) (lf 846777894545326094) (lf 8523604059) (lf 8523604059)) (node (lf 3326229) (lf 140750642462788) (lf 3326229) (lf 3326229))) (node (node (lf 12684894363) (lf 113262180548666) (lf 12684894363) (lf 12684894363)) (node (lf 139650796044470) (lf 1022425977131155478) (lf 139650796044470) (lf 139650796044470)) (node (lf 1941707) (lf 7305658333195195957270) (lf 1941707) (lf 1941707)) (lf 3424599))) (node (node (node (lf 1155205) (lf 17046741118) (lf 1155205) (lf 1155205)) (node (lf 8486322021408760414342) (lf 9372026952319524274228) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698504331) (lf 124809066807384) (lf 14698504331) (lf 14698504331)) (node (lf 8389566565) (lf 140748226625568) (lf 8389566565) (lf 8389566565))) (node (node (lf 1216014781417381894) (lf 1135026961925505114) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 12282405043) (lf 8855401037858544992332) (lf 12282405043) (lf 12282405043)) (node (lf 65427317907527) (lf 990879888347234316) (lf 65427317907527) (lf 65427317907527)) (node (lf 14093884496544902529118) (lf 855785090578890808) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7895918115861830975622) (lf 1035941174596911182) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 1022399588180606988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876195) (lf 120955809284110) (lf 1876195) (lf 1876195)) (node (lf 3260709) (lf 17181671528) (lf 3260709) (lf 3260709))) (node (node (lf 14832607381) (lf 138552156323916) (lf 14832607381) (lf 14832607381)) (node (lf 13624713411) (lf 1022408385615937568) (lf 13624713411) (lf 13624713411)) (node (lf 7315693645) (lf 990900779739562006) (lf 7315693645) (lf 7315693645)) (lf 3506533))) (node (node (node (lf 204817) (lf 1144014369836744758) (lf 204817) (lf 204817)) (node (lf 12416524455) (lf 1080963973643927606) (lf 12416524455) (lf 12416524455)) (node (lf 52232104501263) (lf 1022425980218163268) (lf 52232104501263) (lf 52232104501263)) (node (lf 7986798679) (lf 140752253648932) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288604689) (lf 12080889908) (lf 3288604689) (lf 3288604689)) (node (lf 11363716796102272647188) (lf 8043744299713359953998) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9076770979996205891734) (lf 103363489103884) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162371) (lf 140750240579646) (lf 3162371) (lf 3162371))) (node (node (lf 10805780631) (lf 1080983767940464730) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 1022405085873045518) (lf 1531963) (lf 1531963)) (node (lf 65428391796839) (lf 720657311219318804) (lf 65428391796839) (lf 65428391796839)) (lf 3391803)) (node (node (lf 105014032031887) (lf 125358687682646) (lf 105014032031887) (lf 105014032031887)) (node (lf 1026930679425286276) (lf 124805307940896) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8523735143) (lf 140750106083354) (lf 8523735143) (lf 8523735143)) (lf 3473779))) (node (node (node (lf 1384593) (lf 1135019265344110668) (lf 1384593) (lf 1384593)) (node (lf 12684976293) (lf 9371864826031473524794) (lf 12684976293) (lf 12684976293)) (node (lf 925769) (lf 138003205570648) (lf 925769) (lf 925769)) (node (lf 17248985305) (lf 140748629196838) (lf 17248985305) (lf 17248985305))) (node (node (lf 10134659219) (lf 1035926880945750068) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 9372026966613175435342) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765696388194831515674) (lf 846759202847375374) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195149) (lf 990899682912272446) (lf 3195149) (lf 3195149))) (node (node (lf 12550660251) (lf 125356405981236) (lf 12550660251) (lf 12550660251)) (node (lf 16980091067) (lf 124807187431444) (lf 16980091067) (lf 16980091067)) (node (lf 13282160193960348811304) (lf 990896381558767636) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3342661)) (node (node (lf 11208532131) (lf 139653412798566) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 1022418281623388198) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507124990128) (lf 7305703374689027883040) (lf 132507124990128) (lf 132507124990128)) (lf 3408255))))) (node (node (node (node (node (lf 90119) (lf 1294469) (lf 90119) (lf 90119)) (node (lf 8338730055520019054755) (lf 9371765743541136310324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 1022435873809694758) (lf 4899528773) (lf 4899528773)) (node (lf 958563) (lf 1153018272367902752) (lf 958563) (lf 958563))) (node (node (lf 7379454317793767374980) (lf 963883579015348302) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15906250917) (lf 9298086856935755857978) (lf 15906250917) (lf 15906250917)) (node (lf 6107603027) (lf 16846127208) (lf 6107603027) (lf 6107603027)) (node (lf 140753999134904) (lf 855787295105073200) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 12013723795) (lf 918834390145531958) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930791) (lf 1135026961187029076) (lf 34638441930791) (lf 34638441930791)) (node (lf 1126020867820241098) (lf 7010483402019495477262) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3162383) (lf 972881979425620030) (lf 3162383) (lf 3162383))) (node (node (lf 14698111115) (lf 112162400469046) (lf 14698111115) (lf 14698111115)) (node (lf 2072765) (lf 124804502634516) (lf 2072765) (lf 2072765)) (node (lf 892971) (lf 81370840547348) (lf 892971) (lf 892971)) (lf 3293511))) (node (node (node (lf 1335435) (lf 14362386518) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 1144013269855010868) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 124809335210040) (lf 6107553867) (lf 6107553867)) (node (lf 2023651) (lf 1153025968949411872) (lf 2023651) (lf 2023651))) (node (node (lf 1206973497100812292) (lf 139646433132551) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7583703057) (lf 9372026955618059157562) (lf 7583703057) (lf 7583703057)) (node (lf 64327135043605) (lf 6493929530858903093260) (lf 64327135043605) (lf 64327135043605)) (node (lf 208915598884972) (lf 990910677089189936) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10256632912558071889926) (lf 927853684028194892) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107859607) (lf 9298239996915272777818) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451415) (lf 140750105985038) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326231) (lf 140752253927494) (lf 3326231) (lf 3326231))) (node (node (lf 12684845197) (lf 126456320278586) (lf 12684845197) (lf 12684845197)) (node (lf 4228325409) (lf 124804636934166) (lf 4228325409) (lf 4228325409)) (node (lf 1958059) (lf 990893083158052886) (lf 1958059) (lf 1958059)) (lf 3473755))) (node (node (node (lf 122887) (lf 1026919680147488820) (lf 122887) (lf 122887)) (node (lf 3288670247) (lf 9297996782744185028662) (lf 3288670247) (lf 3288670247)) (node (lf 121509793800333) (lf 12617277534) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852433461) (lf 990888686051000356) (lf 7852433461) (lf 7852433461))) (node (node (lf 7600770206283894702214) (lf 1144039658134208519) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12282388643) (lf 9298140910026889052236) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 6789194529629104635916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304358953151) (lf 120958627856440) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1677910037) (lf 119857371365460) (lf 1677910037) (lf 1677910037)) (node (lf 3825639465) (lf 138001326899212) (lf 3825639465) (lf 3825639465)) (node (lf 59930430971973) (lf 140747018665998) (lf 59930430971973) (lf 59930430971973)) (lf 3260711)) (node (node (lf 990895282853200012) (lf 126457662455886) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 8338874188302428700867) (lf 124807187529760) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1974509) (lf 82470352175126) (lf 1974509) (lf 1974509)) (lf 3228009))) (node (node (node (lf 79791760605869320014184452) (lf 1080966174076698682) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 9371927874227233570870) (lf 1400875) (lf 1400875)) (node (lf 1071970524325265550) (lf 124807723941956) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023639) (lf 792724800862027814) (lf 2023639) (lf 2023639))) (node (node (lf 11879456911) (lf 1294420) (lf 11879456911) (lf 11879456911)) (node (lf 99517816152213) (lf 9371909873022863589454) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401625) (lf 990910674673270796) (lf 5973401625) (lf 5973401625)) (node (lf 3416479) (lf 108864268386374) (lf 3416479) (lf 3416479))) (node (node (lf 14563877013) (lf 1144039660281905252) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559963) (lf 1022424877082640398) (lf 105016045559963) (lf 105016045559963)) (node (lf 108203214782563297027211302) (lf 7010555462912068419604) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3350935)) (node (node (lf 855771900802154638) (lf 125358956118106) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 98530627489893313900199942) (lf 140754333990944) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114718439) (lf 140747823890458) (lf 17114718439) (lf 17114718439)) (lf 3187075)))) (node (node (node (node (lf 286731) (lf 119857371365383) (lf 286731) (lf 286731)) (node (lf 10773132748219717271556) (lf 8855274923874838855732) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 598085) (lf 124805710676006) (lf 598085) (lf 598085)) (node (lf 974931) (lf 828750299346173984) (lf 974931) (lf 974931))) (node (node (lf 2885787659) (lf 1080977169327194190) (lf 2885787659) (lf 2885787659)) (node (lf 12684927117) (lf 1135009369000935482) (lf 12684927117) (lf 12684927117)) (node (lf 6107586627) (lf 16845176926) (lf 6107586627) (lf 6107586627)) (node (lf 140753864687800) (lf 120958896963632) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 7748434236364146507923) (lf 1035927980457377846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 1135039055815114836) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126020317460381850) (lf 1153011674090078222) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293455) (lf 140750239891518) (lf 3293455) (lf 3293455))) (node (node (lf 102815008776331) (lf 119858981978166) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341879) (lf 1022405086409916438) (lf 8523341879) (lf 8523341879)) (node (lf 811083) (lf 6493974572352735019030) (lf 811083) (lf 811083)) (lf 3244369))) (node (node (node (lf 1597603) (lf 14630838362) (lf 1597603) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 8486484157588052852788) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980291) (lf 104466221916222) (lf 13758980291) (lf 13758980291)) (node (lf 2056403) (lf 891800694129475616) (lf 2056403) (lf 2056403))) (node (node (lf 1155211) (lf 1035945571099918422) (lf 1155211) (lf 1155211)) (node (lf 131953274978448) (lf 8412643151291691417676) (lf 131953274978448) (lf 131953274978448)) (node (lf 12544308436063486509076) (lf 693631314737446924) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 141304224522429) (lf 140752253747248) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 118207768879251) (lf 1035940075085283404) (lf 118207768879251) (lf 118207768879251)) (node (lf 100617327796375) (lf 9298240002412830916708) (lf 100617327796375) (lf 100617327796375)) (node (lf 778273) (lf 7305793436785970806798) (lf 778273) (lf 778273)) (node (lf 3277083) (lf 120960775340120) (lf 3277083) (lf 3277083))) (node (node (lf 12684894357) (lf 113263388508236) (lf 12684894357) (lf 12684894357)) (node (lf 175926021652512) (lf 124807187480602) (lf 175926021652512) (lf 175926021652512)) (node (lf 2056363) (lf 972880883672088598) (lf 2056363) (lf 2056363)) (lf 3375457))) (node (node (node (lf 1171591) (lf 927841587856785462) (lf 1171591) (lf 1171591)) (node (lf 3825541157) (lf 8412634131997808754742) (lf 3825541157) (lf 3825541157)) (node (lf 1062970472097464460) (lf 15235252328) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16980549861) (lf 855787294299766820) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187857) (lf 1144040758115811430) (lf 1187857) (lf 1187857)) (node (lf 6863008549520194945170) (lf 9298239989218691383372) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441649815) (lf 792710506539778060) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153061709118619838) (lf 140749837156408) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 2214797333) (lf 138549069316180) (lf 2214797333) (lf 2214797333)) (node (lf 101717107974297) (lf 1022435872064864268) (lf 101717107974297) (lf 101717107974297)) (node (lf 107598678076773038304280612) (lf 7969669061156398088212) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424565)) (node (node (lf 88521357615247) (lf 14362001492) (lf 88521357615247) (lf 88521357615247)) (node (lf 55531042086981) (lf 1130511269347491872) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980484301) (lf 720660609083113498) (lf 16980484301) (lf 16980484301)) (lf 3285391))) (node (node (node (lf 1384583) (lf 1144016568389681159) (lf 1384583) (lf 1384583)) (node (lf 1532075) (lf 9372026953419035902006) (lf 1532075) (lf 1532075)) (node (lf 647245) (lf 138003474858054) (lf 647245) (lf 647245)) (node (lf 17114783927) (lf 103365233934374) (lf 17114783927) (lf 17114783927))) (node (node (lf 792721505079378060) (lf 15436333158) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 134702591025317) (lf 9298140911126400680014) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384921) (lf 140752253452300) (lf 14564384921) (lf 14564384921)) (node (lf 3178761) (lf 140751985410136) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 1144046257351671920) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 140752723230734) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1108016365720846502) (lf 990893083023835156) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3547567)) (node (node (lf 270353) (lf 139652607492186) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 124807187562532) (lf 118211393167559) (lf 118211393167559)) (node (lf 1974385) (lf 738678306127511584) (lf 1974385) (lf 1974385)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214902838) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342749859) (lf 8486421107193269551156) (lf 11342749859) (lf 11342749859)) (node (lf 860233) (lf 138001327194160) (lf 860233) (lf 860233)) (node (lf 679987) (lf 120958896832544) (lf 679987) (lf 679987))) (node (node (lf 13624254603) (lf 117656804573268) (lf 13624254603) (lf 13624254603)) (node (lf 846773498378748044) (lf 8412697184591615311930) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14430134419) (lf 5903597691702104670220) (lf 14430134419) (lf 14430134419)) (node (lf 1007675) (lf 990896383437815856) (lf 1007675) (lf 1007675))) (node (node (lf 10182836929063844724740) (lf 918836589168787514) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407855638) (lf 9298140915524447191126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553297944780) (lf 846773496498749454) (lf 138553297944780) (lf 138553297944780)) (node (lf 3227925) (lf 972885278631592004) (lf 3227925) (lf 3227925))) (node (node (lf 8043618172539877081226) (lf 138550679928886) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551866527) (lf 103364160151574) (lf 140200551866527) (lf 140200551866527)) (node (lf 1958125) (lf 720658410059857942) (lf 1958125) (lf 1958125)) (lf 3473749))) (node (node (node (lf 172037) (lf 16107217008) (lf 172037) (lf 172037)) (node (lf 127005875298467) (lf 9298185932829023305780) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698537163) (lf 108864268427334) (lf 14698537163) (lf 14698537163)) (node (lf 1728691) (lf 120957017325600) (lf 1728691) (lf 1728691))) (node (node (lf 1679501) (lf 1026940570868416602) (lf 1679501) (lf 1679501)) (node (lf 3557187619) (lf 1026932871938080844) (lf 3557187619) (lf 3557187619)) (node (lf 65427317923927) (lf 6789122472035066576908) (lf 65427317923927) (lf 65427317923927)) (node (lf 9445872513899808129212) (lf 103366441893944) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118209782145171) (lf 113260301549646) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 16845865059) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843875) (lf 1153030365788028942) (lf 843875) (lf 843875)) (node (lf 3178789) (lf 140751984640088) (lf 3178789) (lf 3178789))) (node (node (lf 14832607393) (lf 125358016593996) (lf 14832607393) (lf 14832607393)) (node (lf 4765294659) (lf 137999044821018) (lf 4765294659) (lf 4765294659)) (node (lf 7584194661) (lf 855766398881218582) (lf 7584194661) (lf 7584194661)) (lf 3375461))) (node (node (node (lf 204807) (lf 1035927978779656246) (lf 204807) (lf 204807)) (node (lf 7046897705) (lf 8043708257722201391158) (lf 7046897705) (lf 7046897705)) (node (lf 6375989319) (lf 1022424880303865918) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 1153029267752779812) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 1144046255808168048) (lf 2214731789) (lf 2214731789)) (node (lf 64325255864341) (lf 1080977167783460942) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108004270019068102) (lf 828739303558807564) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17249067249) (lf 120959031279678) (lf 17249067249) (lf 17249067249))) (node (node (lf 5972959257) (lf 1144031963700510806) (lf 5972959257) (lf 5972959257)) (node (lf 12416622761) (lf 137998105296908) (lf 12416622761) (lf 12416622761)) (node (lf 1099004218327990436) (lf 7969714097152671875092) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3309881)) (node (node (lf 105014166282383) (lf 16912449620) (lf 105014166282383) (lf 105014166282383)) (node (lf 125907840344261) (lf 1130522264463933472) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584211047) (lf 846773497304055834) (lf 7584211047) (lf 7584211047)) (lf 3359091))) (node (node (node (lf 1384581) (lf 981896878013235276) (lf 1384581) (lf 1384581)) (node (lf 11879669925) (lf 8043699252721969889338) (lf 11879669925) (lf 11879669925)) (node (lf 925775) (lf 124809335472216) (lf 925775) (lf 925775)) (node (lf 17249001689) (lf 972868785957175334) (lf 17249001689) (lf 17249001689))) (node (node (lf 5570207763) (lf 927840489888661556) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759972) (lf 8855473096552094679118) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765696389844703002698) (lf 1153002877996924942) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293449) (lf 12617318494) (lf 3293449) (lf 3293449))) (node (node (lf 1270064574753816586) (lf 112162266251316) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12685107381) (lf 1022407285298987028) (lf 12685107381) (lf 12685107381)) (node (lf 62129454243913) (lf 120958896734228) (lf 62129454243913) (lf 62129454243913)) (lf 3195205)) (node (node (lf 1335331) (lf 139653278580836) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 124809335046180) (lf 127008023044291) (lf 127008023044291)) (node (lf 141303419347121) (lf 1153012774809681952) (lf 141303419347121) (lf 141303419347121)) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 13825515598) (lf 1204359) (lf 1204359)) (node (lf 12148088997) (lf 8043708256622689763380) (lf 12148088997) (lf 12148088997)) (node (lf 14564270277) (lf 103366441852984) (lf 14564270277) (lf 14564270277)) (node (lf 2007267) (lf 7969849211738563002400) (lf 2007267) (lf 2007267))) (node (node (lf 11476885643) (lf 131950455947348) (lf 11476885643) (lf 11476885643)) (node (lf 1062952877562298508) (lf 8855464078357723643962) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 48933972369429) (lf 846758103201513484) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056379) (lf 7969885249331675054128) (lf 2056379) (lf 2056379))) (node (node (lf 12147925139) (lf 981886983952089146) (lf 12147925139) (lf 12147925139)) (node (lf 101717107957911) (lf 9371972927815693402198) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376054863) (lf 990893082621181966) (lf 6376054863) (lf 6376054863)) (node (lf 3162391) (lf 140750642544708) (lf 3162391) (lf 3162391))) (node (node (lf 14832378011) (lf 12482936890) (lf 14832378011) (lf 14832378011)) (node (lf 1144019321196298398) (lf 1022435872735952918) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1941675) (lf 747680007824130070) (lf 1941675) (lf 1941675)) (lf 3211609))) (node (node (node (lf 1220741) (lf 17046757502) (lf 1220741) (lf 1220741)) (node (lf 1035927981128999046) (lf 9372080995515052818484) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1679437) (lf 138003206340696) (lf 1679437) (lf 1679437)) (node (lf 8389566549) (lf 747687705076613156) (lf 8389566549) (lf 8389566549))) (node (node (lf 87420906365067) (lf 1144034161180262490) (lf 87420906365067) (lf 87420906365067)) (node (lf 12550840499) (lf 9371909871923351961676) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 1153009474932572172) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902529086) (lf 855785091249979448) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7896026202252887867526) (lf 1080977170870698062) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 1022405085738827788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892579) (lf 120955809366030) (lf 1892579) (lf 1892579)) (node (lf 3309861) (lf 17180721246) (lf 3309861) (lf 3309861))) (node (node (lf 14832607373) (lf 139651667968076) (lf 14832607373) (lf 14832607373)) (node (lf 14161584323) (lf 1022413883174158368) (lf 14161584323) (lf 14161584323)) (node (lf 8389501005) (lf 891795195900248086) (lf 8389501005) (lf 8389501005)) (lf 3408231))) (node (node (node (lf 335889) (lf 1144014369970962486) (lf 335889) (lf 335889)) (node (lf 11879653541) (lf 1144014369366638646) (lf 11879653541) (lf 11879653541)) (node (lf 113813078204559) (lf 1022435875822960708) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986798647) (lf 140748494979108) (lf 7986798647) (lf 7986798647))) (node (node (lf 270353) (lf 12215107638) (lf 270353) (lf 270353)) (node (lf 103916265447603) (lf 8412679181188222074958) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108004270018969750) (lf 140750105968652) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3195139) (lf 120959433932868) (lf 3195139) (lf 3195139))) (node (node (lf 12416393367) (lf 1135026963469008986) (lf 12416393367) (lf 12416393367)) (node (lf 11585104751532957909034) (lf 1130491476929937422) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 61029942616103) (lf 1153009475469443092) (lf 61029942616103) (lf 61029942616103)) (lf 3440955)) (node (node (lf 105014031999119) (lf 126458199326806) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026932878448541828) (lf 137999447474208) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8523735119) (lf 990899680496353306) (lf 8523735119) (lf 8523735119)) (lf 3506547))) (node (node (node (lf 1646737) (lf 1144026463994478597) (lf 1646737) (lf 1646737)) (node (lf 11476967565) (lf 927843783457488954) (lf 11476967565) (lf 11476967565)) (node (lf 925713) (lf 124809066119256) (lf 925713) (lf 925713)) (node (lf 17248985273) (lf 846777896827027504) (lf 17248985273) (lf 17248985273))) (node (node (lf 10403094675) (lf 1080962877219536948) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 9372081009808703979598) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510733439179) (lf 675618015739559950) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244301) (lf 882809986878046270) (lf 3244301) (lf 3244301))) (node (node (lf 14698143899) (lf 131953475846196) (lf 14698143899) (lf 14698143899)) (node (lf 16980091067) (lf 1022424877485293588) (lf 16980091067) (lf 16980091067)) (node (lf 13282160193960214593576) (lf 1153029266679037972) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3162439)) (node (node (lf 12013838499) (lf 138554572243056) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 103365233893414) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153054011731837104) (lf 7969786161343779700768) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3441023))))) (node (node (node (node (node (lf 155655) (lf 113260301967438) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 7527109350565335220276) (lf 1351717) (lf 1351717)) (node (lf 598087) (lf 124809335062566) (lf 598087) (lf 598087)) (node (lf 958547) (lf 846777895753285664) (lf 958547) (lf 958547))) (node (node (lf 1138699) (lf 981897974504865797) (lf 1138699) (lf 1138699)) (node (lf 12685025421) (lf 9371873833230728282170) (lf 12685025421) (lf 12685025421)) (node (lf 5704933443) (lf 17181728988) (lf 5704933443) (lf 5704933443)) (node (lf 1153056760913395896) (lf 882808892869345328) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14161207443) (lf 927841589400289334) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930775) (lf 1080989262411497556) (lf 34638441930775) (lf 34638441930775)) (node (lf 1126020867820241050) (lf 7305631307199385174030) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3211535) (lf 1153040264614051902) (lf 3211535) (lf 3211535))) (node (node (lf 14698373275) (lf 113261912113206) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 137998642167828) (lf 1564735) (lf 1564735)) (node (lf 909411) (lf 140747421237268) (lf 909411) (lf 909411)) (lf 3342663))) (node (node (node (lf 1597579) (lf 14362402902) (lf 1597579) (lf 1597579)) (node (lf 56628540153895) (lf 8043744285419708792884) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107521091) (lf 138003474743352) (lf 6107521091) (lf 6107521091)) (node (lf 2023635) (lf 990899680899006496) (lf 2023635) (lf 2023635))) (node (node (lf 9887797105876965343236) (lf 139647037456468) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1369155862660448272) (lf 9372080998813587701818) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 12544308436063486623812) (lf 990874390789013516) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1711436586065756268) (lf 972874282844225584) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10256777027746147745798) (lf 112160789921868) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135802102669463) (lf 9372026973210245202010) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364451407) (lf 7305766415188206534670) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162395) (lf 108858631241798) (lf 3162395) (lf 3162395))) (node (node (lf 14832328845) (lf 131953878499386) (lf 14832328845) (lf 14832328845)) (node (lf 4228259873) (lf 1022405086678351898) (lf 4228259873) (lf 4228259873)) (node (lf 1859787) (lf 828744801116946454) (lf 1859787) (lf 1859787)) (lf 3490139))) (node (node (node (lf 188423) (lf 1080962875676033076) (lf 188423) (lf 188423)) (node (lf 3825541159) (lf 9371783759039157452854) (lf 3825541159) (lf 3825541159)) (node (lf 1062970472097464516) (lf 15235252318) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2072821) (lf 792723701350400036) (lf 2072821) (lf 2072821))) (node (node (lf 927820697673220230) (lf 1144039658738401380) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12282388627) (lf 9371927886321861476428) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 846773496364531724) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304358887615) (lf 120958627938360) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2214797335) (lf 125354929586260) (lf 2214797335) (lf 2214797335)) (node (lf 3825639449) (lf 1022421578413490188) (lf 3825639449) (lf 3825639449)) (node (lf 59930430971941) (lf 5903633724897170210836) (lf 59930430971941) (lf 59930430971941)) (lf 3309863)) (node (node (lf 990895282450497676) (lf 131955220676686) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1613893) (lf 138001327063072) (lf 1613893) (lf 1613893)) (node (lf 16980484325) (lf 140747555454998) (lf 16980484325) (lf 16980484325)) (lf 3309929))) (node (node (node (lf 1106053) (lf 1135009369000722437) (lf 1106053) (lf 1106053)) (node (lf 3959775267) (lf 9371972910223507357750) (lf 3959775267) (lf 3959775267)) (node (lf 130855776895118) (lf 140752723673156) (lf 130855776895118) (lf 130855776895118)) (node (lf 2023607) (lf 828753597209968678) (lf 2023607) (lf 2023607))) (node (node (lf 10805715085) (lf 14362591318) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447589) (lf 8412697195586731589710) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973385241) (lf 972854491634925580) (lf 5973385241) (lf 5973385241)) (node (lf 3514795) (lf 140750777450566) (lf 3514795) (lf 3514795))) (node (node (lf 12416458905) (lf 1080990365010231398) (lf 12416458905) (lf 12416458905)) (node (lf 105015911276699) (lf 124809334865934) (lf 105015911276699) (lf 105015911276699)) (node (lf 131407143297191) (lf 990888684977258516) (lf 131407143297191) (lf 131407143297191)) (lf 3375425)) (node (node (lf 855771350710796430) (lf 126458467762266) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 98531217785703672605851654) (lf 1022408385884373028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911055) (lf 6493992592248802672672) (lf 16040911055) (lf 16040911055)) (lf 3219847)))) (node (node (node (node (lf 548875) (lf 131951999623280) (lf 548875) (lf 548875)) (node (lf 10773348921001831055364) (lf 9297996781644673400884) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973286981) (lf 103365904982064) (lf 5973286981) (lf 5973286981)) (node (lf 974899) (lf 1153022670414479392) (lf 974899) (lf 974899))) (node (node (lf 1812062219) (lf 1135020364855738446) (lf 1812062219) (lf 1812062219)) (node (lf 15906349221) (lf 1144016568389894202) (lf 15906349221) (lf 15906349221)) (node (lf 6107586579) (lf 17181728862) (lf 6107586579) (lf 6107586579)) (node (lf 1024123) (lf 103365904941104) (lf 1024123) (lf 1024123))) (node (node (lf 1220629) (lf 1080963976731164726) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 1144046255204073556) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832853197) (lf 7305658328797149446158) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 990900782826569796) (lf 3326223) (lf 3326223))) (node (node (lf 120407194820747) (lf 125356540198966) (lf 120407194820747) (lf 120407194820747)) (node (lf 69823216705591) (lf 1130491477466808342) (lf 69823216705591) (lf 69823216705591)) (node (lf 811051) (lf 6789122477532624715798) (lf 811051) (lf 811051)) (lf 3260753))) (node (node (node (lf 7158066364012550996100) (lf 15301910628) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912192706764806) (lf 9298140896832749518900) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14698520779) (lf 124807321976894) (lf 14698520779) (lf 14698520779)) (node (lf 2056371) (lf 990910676015448096) (lf 2056371) (lf 2056371))) (node (node (lf 13758472331) (lf 1080981567373705302) (lf 13758472331) (lf 13758472331)) (node (lf 1466419) (lf 8486430127586663841868) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1153006176397639692) (lf 1761367) (lf 1761367)) (node (lf 139104127525053) (lf 140749300285488) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 118209782161559) (lf 1080976071359070284) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 9372081021903331885156) (lf 105015642742935) (lf 105015642742935)) (node (lf 729121) (lf 882783598598979598) (lf 729121) (lf 729121)) (node (lf 3293467) (lf 120960775422040) (lf 3293467) (lf 3293467))) (node (node (lf 14832378005) (lf 13690896460) (lf 14832378005) (lf 14832378005)) (node (lf 175926021586976) (lf 1022424877887946778) (lf 175926021586976) (lf 175926021586976)) (node (lf 1663147) (lf 120958896750614) (lf 1663147) (lf 1663147)) (lf 3408225))) (node (node (node (lf 1237127) (lf 100064618512438) (lf 1237127) (lf 1237127)) (node (lf 7046766629) (lf 8486421108292781178934) (lf 7046766629) (lf 7046766629)) (node (lf 8707854107422429315212) (lf 17181728956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980549813) (lf 120958896865316) (lf 16980549813) (lf 16980549813))) (node (node (lf 1140973581) (lf 1144040757645852679) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 9372026965513663807564) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 1153018271025725452) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153061709118554302) (lf 882809993186279486) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 3825410069) (lf 139648580960340) (lf 3825410069) (lf 3825410069)) (node (lf 12416639157) (lf 124809334849548) (lf 12416639157) (lf 12416639157)) (node (lf 107598678076771388835266596) (lf 1153003977911222292) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522869)) (node (node (lf 105014166282395) (lf 14630469716) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926681079912863791333380) (lf 1022425977802244128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2072813) (lf 1153009475872096282) (lf 2072813) (lf 2072813)) (lf 3408241))) (node (node (node (lf 1646727) (lf 927853682484691020) (lf 1646727) (lf 1646727)) (node (lf 1400971) (lf 9372080996614564446262) (lf 1400971) (lf 1400971)) (node (lf 7583948877) (lf 124807858077766) (lf 7583948877) (lf 7583948877)) (node (lf 16577781975) (lf 140750106181670) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 16107421808) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 9371927887421373104206) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311374549144) (lf 140746884366348) (lf 119311374549144) (lf 119311374549144)) (node (lf 3211529) (lf 14765490270) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707987) (lf 1144052854421438588) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224218816401005428890) (lf 140754333843470) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1108012517094375590) (lf 828743702276407316) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359043)) (node (node (lf 10805829785) (lf 126459138850916) (lf 10805829785) (lf 10805829785)) (node (lf 127007486189767) (lf 1022424878559035428) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584161841) (lf 1153011675298037792) (lf 7584161841) (lf 7584161841)) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 12483338298) (lf 1204357) (lf 1204357)) (node (lf 12148056227) (lf 8855355988668131672116) (lf 12148056227) (lf 12148056227)) (node (lf 7047159881) (lf 1022424879364341808) (lf 7047159881) (lf 7047159881)) (node (lf 111830139851395718072385586) (lf 103364831199264) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403045515) (lf 119855827861588) (lf 10403045515) (lf 10403045515)) (node (lf 1062952877965000868) (lf 8855419042361449857082) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 14698569923) (lf 5903624713299868942348) (lf 14698569923) (lf 14698569923)) (node (lf 2072827) (lf 855780692532379696) (lf 2072827) (lf 2072827))) (node (node (lf 10182981044251920580612) (lf 927843788423544890) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730988573316399126) (lf 9371927891819419615318) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6376087639) (lf 990888684574605326) (lf 6376087639) (lf 6376087639)) (node (lf 3277077) (lf 120959433162820) (lf 3277077) (lf 3277077))) (node (node (lf 10805797013) (lf 139650191573046) (lf 10805797013) (lf 10805797013)) (node (lf 140200551833759) (lf 124807187447830) (lf 140200551833759) (lf 140200551833759)) (node (lf 1941731) (lf 720658410730946582) (lf 1941731) (lf 1941731)) (lf 3490133))) (node (node (node (lf 303109) (lf 16107044871) (lf 303109) (lf 303109)) (node (lf 819747502366670982) (lf 9371972909123995729972) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893197963) (lf 124807858847814) (lf 13893197963) (lf 13893197963)) (node (lf 9224480056518695862450) (lf 140752253616160) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1215980696489771014) (lf 1035947770123173978) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3557187603) (lf 1080976068271833164) (lf 3557187603) (lf 3557187603)) (node (lf 52232775720983) (lf 7010483400919983849484) (lf 52232775720983) (lf 52232775720983)) (node (lf 9335178535360133824700) (lf 140750106329144) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118209782210711) (lf 963883580558852174) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 124809066274904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 811075) (lf 972855591146553358) (lf 811075) (lf 811075)) (node (lf 3195173) (lf 14764802142) (lf 3195173) (lf 3195173))) (node (node (lf 12684796045) (lf 126457528238156) (lf 12684796045) (lf 12684796045)) (node (lf 97322144410151951708749891) (lf 140752723329050) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8389533805) (lf 990899680227917846) (lf 8389533805) (lf 8389533805)) (lf 3424613))) (node (node (node (lf 204805) (lf 1035927978913873974) (lf 204805) (lf 204805)) (node (lf 11342766245) (lf 9298086854736732602422) (lf 11342766245) (lf 11342766245)) (node (lf 5302181903) (lf 124807321206846) (lf 5302181903) (lf 5302181903)) (node (lf 8523800663) (lf 972867685774458916) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 1144052852273938439) (lf 3288473613) (lf 3288473613)) (node (lf 11363716797751741530148) (lf 1135020364117213262) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 972895731106496662) (lf 1153022669072302092) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17249050865) (lf 104466221875262) (lf 17249050865) (lf 17249050865))) (node (node (lf 5973155865) (lf 1026940572411920474) (lf 5973155865) (lf 5973155865)) (node (lf 12416622745) (lf 124803965845516) (lf 12416622745) (lf 12416622745)) (node (lf 9003074083391570215076) (lf 990879888884105236) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326265)) (node (node (lf 87421577519247) (lf 17046683732) (lf 87421577519247) (lf 87421577519247)) (node (lf 918844288368394372) (lf 124809335013408) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8523751535) (lf 990888685379911706) (lf 8523751535) (lf 8523751535)) (lf 3391859))) (node (node (node (lf 1646725) (lf 1080976068271767559) (lf 1646725) (lf 1646725)) (node (lf 12685025451) (lf 8855355991966666555450) (lf 12685025451) (lf 12685025451)) (node (lf 630857) (lf 138003475005528) (lf 630857) (lf 630857)) (node (lf 17249001657) (lf 120957419896870) (lf 17249001657) (lf 17249001657))) (node (node (lf 1812127763) (lf 98966650388532) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759956) (lf 9298194954321929224270) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765696389844703002650) (lf 5903633721598635327502) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326217) (lf 17181409374) (lf 3326217) (lf 3326217))) (node (node (lf 10671579283) (lf 113261777895476) (lf 10671579283) (lf 10671579283)) (node (lf 139100906021045) (lf 1022408384810631188) (lf 139100906021045) (lf 139100906021045)) (node (lf 62129454227497) (lf 103364025974804) (lf 62129454227497) (lf 62129454227497)) (lf 3227973)) (node (node (lf 2617548835) (lf 131956831289446) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 124805576458276) (lf 127008023109831) (lf 127008023109831)) (node (lf 140753663541484) (lf 6789194540624220913696) (lf 140753663541484) (lf 140753663541484)) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 13825064967) (lf 1335431) (lf 1335431)) (node (lf 15369314469) (lf 9298086853637220974644) (lf 15369314469) (lf 15369314469)) (node (lf 118760746303684) (lf 124807187726392) (lf 118760746303684) (lf 118760746303684)) (node (lf 2007251) (lf 990896382364074016) (lf 2007251) (lf 2007251))) (node (node (lf 13624369291) (lf 138547525812308) (lf 13624369291) (lf 13624369291)) (node (lf 1062952877964951692) (lf 9298185936127558189114) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 46734814781461) (lf 7231790286609372577804) (lf 46734814781461) (lf 46734814781461)) (node (lf 1711436586065756268) (lf 990900781484392496) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12147957909) (lf 1080966175754420282) (lf 12147957909) (lf 12147957909)) (node (lf 105015777091751) (lf 9372026971011221946454) (lf 105015777091751) (lf 105015777091751)) (node (lf 8523604055) (lf 828740403070435342) (lf 8523604055) (lf 8523604055)) (node (lf 3211543) (lf 972886377472131142) (lf 3211543) (lf 3211543))) (node (node (lf 10403094669) (lf 117660227125306) (lf 10403094669) (lf 10403094669)) (node (lf 139650796044446) (lf 124809334931478) (lf 139650796044446) (lf 139650796044446)) (node (lf 1958115) (lf 846773497035620374) (lf 1958115) (lf 1958115)) (lf 3359067))) (node (node (node (lf 1351813) (lf 819754097288069172) (lf 1351813) (lf 1351813)) (node (lf 1035927981061849222) (lf 7527109351664846848054) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5167947789) (lf 14765490275) (lf 5167947789) (lf 5167947789)) (node (lf 8389566517) (lf 6789194542823244169252) (lf 8389566517) (lf 8389566517))) (node (node (lf 113810124972175) (lf 1080989262411497479) (lf 113810124972175) (lf 113810124972175)) (node (lf 12148170915) (lf 8412697194487219961932) (lf 12148170915) (lf 12148170915)) (node (lf 65426780905495) (lf 738667311011233804) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093884496544902398014) (lf 1153025970560024632) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7896026205551489900678) (lf 1135020366399242318) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1515577) (lf 1130491476795719692) (lf 1515577) (lf 1515577)) (node (lf 1859779) (lf 140752253468686) (lf 1859779) (lf 1859779)) (lf 3162407)) (node (node (lf 846764701211852940) (lf 13825114190) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 13624729795) (lf 1022418281220735008) (lf 13624729795) (lf 13624729795)) (node (lf 16175177957) (lf 972859989864153110) (lf 16175177957) (lf 16175177957)) (lf 3457383))) (node (node (node (lf 598033) (lf 918836583665713157) (lf 598033) (lf 598033)) (node (lf 12416524453) (lf 8486466144289054965814) (lf 12416524453) (lf 12416524453)) (node (lf 131405532684431) (lf 124809335308356) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986667575) (lf 6789194543922755797030) (lf 7986667575) (lf 7986667575))) (node (node (lf 401425) (lf 12483543098) (lf 401425) (lf 401425)) (node (lf 101716973740197) (lf 8486466157483194499150) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108003719927611542) (lf 990896381021896716) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227907) (lf 140750643232836) (lf 3227907) (lf 3227907))) (node (node (lf 14563877015) (lf 1144034162723766362) (lf 14563877015) (lf 14563877015)) (node (lf 11585104751532957909018) (lf 103363623280654) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 65427989127239) (lf 1153011674492731412) (lf 65427989127239) (lf 65427989127239)) (lf 3473723)) (node (node (lf 720663361889681550) (lf 131955757547606) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1026932878649892996) (lf 124805308022816) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16175194343) (lf 1153029267081691162) (lf 16175194343) (lf 16175194343)) (lf 3539315))) (node (node (node (lf 1384601) (lf 1144026463994478599) (lf 1384601) (lf 1384601)) (node (lf 12684976269) (lf 7896134307331279798330) (lf 12684976269) (lf 12684976269)) (node (lf 12396716463577138528272) (lf 15235514462) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16443449529) (lf 990893084902883376) (lf 16443449529) (lf 16443449529))) (node (node (lf 12013707411) (lf 1135006072748081204) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1135024762163740756) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 1153003977508569102) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260685) (lf 1153029269497610302) (lf 3260685) (lf 3260685))) (node (node (lf 12550627475) (lf 138550545711156) (lf 12550627475) (lf 12550627475)) (node (lf 1548469) (lf 1022435872601735188) (lf 1548469) (lf 1548469)) (node (lf 909421) (lf 891794096388620308) (lf 909421) (lf 909421)) (lf 3211591)) (node (node (lf 11476983971) (lf 139654083887216) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 124807187578918) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 140753663541424) (lf 990888685782564896) (lf 140753663541424) (lf 140753663541424)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p28599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x233684788cc9d9f3b3c76c4eff9e1a152477f50a78cce423c2dc863f1faa20ec852d00721470e2c40b4ecf8a923b3a7eac2c304da3f52850c5250d75362641c90a30a92423415083870b7200f431f868f214236227c3cf870eb1428e84682a1070e16e401e80410c7e1a3c6be90a18d420b4c84fc7f50dd20eaa466d08b119942762638636a1370b3431b50978c96425a84cc2b106820c4a84bc03d007e0aec1a782f8a12b090c6065075a0ea0192849c06520ea02aa848c03b007e09b4841508f8bc21b2a846c03b007e17e42d28298a117177c2fb50898bbe15b2843c661204942162f185f68aa314ec3248550a1070de414e50818fa61ee283fc6990d3a0e6a378c7e10de201923c6c78d00c9415e0329057041941f631d85b90a660be4103854d0d421ede3db87e30fdd41ee0ae8084a0f313340f2471d8fca1c7282fc16720bd1f5e3f687d70c2d1bce37980648e271f9c389507780ca029483ac6fb0ddd41ce0788126a0df1a6483790718a2e146428d8ae4a0df1a6c34c906d95b62c5c28e8aee95b7147c2908adaa0d7057c09c506987162802833c38914dd419632a865d14dd280e15982b914051d4e3f187529923190c3ecc7e30fb2185a382c7e50e0929161c5838d14891bee3f386fa97cb32445f25063826e0ce2830c16920bf03ac042505d81620a6a648c52d1921416e1e384a6a0b3019410790578e6e1bba379c6f3022e1f3438b478d8de21f843c650558b4217da39cc7e10e71414e46188c70109414634c869d073d413e1558084a09b05ac042469f9e9a18f42c1869ea09712441e083f8a0731a6c28485070b4640e2824c17b1eab0de47aa504785960b247fa47638ec61db43d44f7b8d2a0e3c3d8479f9ef61e7a360c6930a361b02822c0eb03e51e6e3f1879aa0871db43b147bf8fa61efa820c17d03c13f3e34a838f1f9d1b061c586c0a07f0fdc2b546bd8fee1d6434886bd0c1e0d7281ec7af0a6140ee7be87e8a073189c36850378b3216541cb8f3ea06b1a541c48fcea067122c28b84f4a0631fb43d7502f8caa176c35d502d8b4e18c4285502b8856111a814c69d1e8a0dbc7a382c905963fe2393c7e50e4d3f0e7e180649e8b1a742d7827104e63d123aac7ab0ea9409e2eb86baa04b178436450238b8a10d480550218cd61b2280fc68f0cae1afa7fbc69d0c6a0b241658ff70a191b9637287ea9fc71a4c21185bd1fc540360bd900ca037174480d501d84da0de480dc0b5053540663fc879ea02f1a4436050158bba1b02809c5e10d9d40461d787eb0fda1da23d8c6590d7d1b9e37387b08283040c0a0500f89c61312806c69d05860e441b544dd8d3a0e5436844d789ba189c26b500b8bc616c2804c437086600ba803c6910d3e40167eb90038d2219542ed86bc8acb14d42b24fe788563f9a3e5c5bd0d5318f435446eb84ae154a2c9c6eb0f96164a800c5930fd21fe43e54fff8a7a150411c47a78dce1e9a7f2c69d1fc93ff629386911ff61a7c3f486eb0f3e1fdc3b54ffb8a4e10942ee86910c06181c35d8f7909e91e863f687a09ff310ec7fbc439005d3fd6218842d005d3fce35d8f799ef21e827f8c37b0b9e0a5a7f7c60d0d753fb629f8541005d3fae32b85290d751e2e3e9878a9fd306240c6802e8f9f17c43f587ed0f9d3f9e2e88f9e9fcb0df435b4fe38ff61b943d087f70dd61fa434f860709e93f862eb8fdf8d221af27eec53b0b963e7a7edc673026e0cda7ecc0b505313f5e7e487f69fab0de41b44fd381d20ab27e8c0b505393f3e15c835c9f9b1244339813709bd1aee34886ba9f971e7c7e4c7f90fd13f1e07d81209f8b014411b4fc38f9a1bca7e0c3b907f53efe01f825703f6088a17ec32106b10bce179862105f93ef60288259046d3eee24885069f73040407f863680b3017402c808b01493ede15e83689f6b04e4339813a9f670aec19b4fb19f6237dc12a8e029f6309441298e0c9f5f00f40b180849f5b14f42b385b09f57192c17b4fa980a60efc21583f89f4f014413582389f4b3e7c2d8869b03293e8e12c8257052d3e8620a840d1c513e7e34e826d0b613e7621585b09f370c7c1cc4f9984a6093c6f34f97885e16c27cac5ef1c753e4e1ac8f918c960bea7c7c19703360bea7c6c1ab03620bea39bc7e70e6d3e2612b8f889f17059c0f94f8980a207ec11d4001801e0014000806507ca1bb43bec7e50ef93e1e37586a78fd21a9a7c2cf850d4e1fa437587590faa0d742c786169f0b16042c2861706ba1f643f1875c9f0701e42774f818906138c2604f7f8316063c0174f5189221a6c7a8850d08720fea7bec7f90eb13dee3fc87ac9ef31b943fd4f439e8614327bbc3f1005d3dd61a083ac9ee704dc26c4f71857a0bea256c5330b760f3425682d30a9d3dbe34b85cf070a191c3594f6d8a7615427b5c7210fc21c227b4c69b02fa3d423b5c6910bba109435d860d09e91ba6374876a9ecf3d243d64f658d4a16141ae4f6387a600ba7b0c69b092210d42824f5f8d363d427aec6910d7e1b04301857f0d413d6e3fd875b8fda1d6a7acc2b306b93d5e348879f0f421bac37287e90ff61a7c2bf86ba9eab09b41b64f5385860e827a8c4351e9f12442864f4d8d26121427a4f4b8772106432483da8ecf1d9c7a4c7f90fed3d1e285863506dd3d162858f43892e12640174f41877e100279fc66d0da1) (ReplayFast.packedGroup 6 0x109427a4fd1894e1dec3d14f878b7a401a7c2c4910a093dce1e6854a9ecb19847a8c5e90d91118e2d184629e8f0ee41fe4f438f4e13d277fc4231e991fe601990928fcf1a3c83e47e58d1e3e123f1c68f1ec912b632184ac8fc3013485b47df8a7640c234fc68f0d3d1f7634d8f428fb7014c7a847d58d3a3d1a3b5c5270ed51f4e3398f728fa319947c347cd808e41ca3e4c26120bd1f1e3488efe8f671a4c81942fd82ba0bf23d8c5d11fa11e3e34887b08a9714cc2a54115806a04522b1c5350ac5083e01b820e842300dc108420d806e08321e7c039079d0f4601c83d0815300cc05440a580660292053c033014d02ae01980aa8253011c0944127808e049a095c047025504960238124823300d408c40b7808a02da05cc045017102ee02280ba84570124115422d809208b2114c049045108c60248230842700dc109422f809208ba08bc035022d0f9e02583e687d3012c1f443e580960f921f5c04b07d51afe34886be8e631fe439846f78ff21bda37ac7f90de91b863e686e08e8b1f343a2473b8f9a1cea37fc7cd0dfd1c2e3e6870a8f071f343c747818f9a1e0a36fc7e10dbd1dde3f087768e871f843a147218fc21c8238ac7e10e291db63f087808e9f1db43a747978f661e5a1dbc7d3076d07e63e981f88f271f4c3e8474d8fc61d323bdc7e30f251d963b2877a8f571d943e447878eca1e1a3bac7ab0f8d1d2e3d5874a8e8f1eac3a3473d8f561cf236ec7e70db91dc63f387748e531f9c39446db8fca1b6a39fc7e50e7d185e3ef86168edf1f7430b47338fb6185a398c7d50c2d0ede3b883b68def1dbc1db41f98e6607e237ac73103f1019637b80648ddf1bd403246ed8dde0192371c6ed00c9005637180148dc31b8400a46df8dbe005236ec6dd002942f61e685bb0c821104051829d040e153a80ac69120290d7634a835c86bf1a541af43618d2a0d82352c68f0d491b0e34886c289f31a4c27c44f58d2613d227bc69309ed13ee34984fa8a9b14cc2a6454f8a66153a835c04f20d540762e8901ca097014c8254f558d3a3d52824c69d2091404e34c9012a04b1a6481250218d3240827dac04f1f6942ee12b8fc48dd714ec3754fc7807a3f1a7e0c0531f813fc61368ff08283013c0a04feb8bba3faa7a7c69b1e9d3eee34d8fba9f6f1a747db423980a208e211dc051047508fe028823e87fb014c1fe440180a610021fdc05307f50fe602983f887ff014c1ff4f4180a63d02366c6990d991b2e34c86ca8d9f1a6436746c98d321b22368c6990da13cfe34c8f3e847b014411e45098d361422283c69b0a0d0dc634e83708a1b1a6c28645058d361412285c69b0a1508162a08204878b14fc1e240c7809a031a065c04d019515c629e85708277013c09d413d809e04f209fc04f027d032602680c88187013406140c5809a0312090c03d024104e602781388aa714ec2a945558a7615522b7c53d0add15b629e856c8ad714f42b54223807e088a1ecc04107b10f5e02083d687bb01041ee43db80820f6a1efc04107bd0da634e836886d71a741b5436d8d3a0db21b7c69d06dd155e29d85568d6f1a5c35b46b58d2e1ad2359c6970d651ac634b86b0a11b1a3c846401f807e007a85cc5bf0aa140b634d902c9fff01447ff4f4b80823d2a36dc6db002942de0618099216b026c2d850b380ca045438986eea1630ff429f83c10c6d42be31b810d215142b62d4827304e218dc855c493092a00ba854c5a90b4e02847f650a79cc239f41848d9ea14b386c75b83a91d25423e30e86250d054236349869515313c36324853b0aa61a1412f8f0ca11319942f1903f8a7a40fa843c05309ad40c62a085a904460a627eacecd075238e272ac3531ca93f26290851f15c53e1e1a9812f0671389e2ed89f89bd7389c2a48dea8d1b148428d8aec8d171a2c30c868c9eb310dc06080a09e1b1a0c342816b06b13c062f18ebf8856119a72ac3510109007e036801f044535fe67984571afd34a669484571e0136263478f869abf3d243da47eba0621faa3fbc7f90fee400a353c63b0b721a3c35347c58c7616e4350c68f0d410d1629e834480cf39446bc82d31d6d00c682a8067212200c431287590f8a423c41d90a318b11f16312902507351d6684b881280634244033853d107201042a8905500621f143ac4853884a3d3211bc03b007e0a72033c8390082154482a88530eb24244033801900ea428c4099097046e0d144178833119b16e431d900690c7197c7c24853907201042a88067003201d40188237068a214c6c447678ece0eb23e2c6b900e60b3c03a8359073618fc85187c506823afa42ac72702e5214e31f882f102a20cc3f6c5b9071a401a3e2c85310aa16e48034759a10e20ea351c68f0d450d163319088806301042a880311b12424441781e9107216e431f868f007600fc85190a50d421fa43f587f90fda1d643b483af05420a641a282651eb2218a3dcc2770b6100c60208551006220ba1a2c5df0bf100c641c88cd2122362485185b90a6618fc347803d007600c401f80410bda42946f78e551abe3304350814d01aa1fc43f587d30fda1ee43b4854d0822423415083ab068a15ec3e287c70fc21eac37e86f5014a00140324d89907617842fb48cd907241546c488cc9dff122c29284f6919b199c8538fd511991af67e486bc919b010446690a31dfd)) (q (ReplayFast.packedGroup 6 0x370633086cd03a60a947b28729220e01f41ff807909de3702394c6610d92168c3668f65054a44840b481f3039e074c0ea8728a40f1c1c657c6fb01491ca6903847508fa11e439481b3036a349490591c5195d482e8d1808f0e0e1bec0538cdc8e5311e423e84751a7e370c6f1808f017203dc383872902ea441428b8aa8a40f37946a1847508fa11e48d1808f0e0e1bec0538cef03663ce2890cf65054a44842959206a2433cd423a89c109c626fa790c50f2241370623a852b138237047904ebf8bd23afa904c5950b461132903ceed036a3cc26e0c4bd1b8148163b2871aa3f747ec28b851d138547ee4ec8519138147d60798726854b0a948fa82a12042168c2d2859520fa11d423c89ad016a47ec882520383620a628fec5ef1e790a968fa8f9523ea0a94151907d03d614b477b847508f211ec40f87f91e7206f467751f588fa11d423c91fd220e41f48fa90210b4616942ca9203220a41f44d652038bda480c07581b503660ab412e829ca40717b423d9203055a0904130825d04b2383c71d8def1bea07dc0249205029e35740dd81b90539481601b86ed0ff21cdc65e820f016a15cc557520381d20394900ccbd238a342a8ffc20f041a15cc1a0822ca3fb47d481085a50b2a381475681b31d5a47ee0da829aa36f16dc8db51f5a3ea47de2968eaea3eb07b42f691f5055a090412c852d23ed47e620586f0a3ef07b40f58e7b08f211ec02487f91dee0a1c67751f581d203942968cef1a8611d423c91c4a3e7020c15651f18b6e47be31f86a0a3670aec8d951ed8b3616bc14b51eb8b9e193e32786b68677093401b804702923f0a199c33b0c520cca8f4c15101e212e409451e78ba2113a115c73f045547960848636a3c703c408b51e183fa088a8efc115001602928eec5c90e7b19242a94327864e0c7431b47018e7a1c028edc099018d476638f91d78e26045a8eac0f123a7045c38891d18e3a1f328e7c22d0e7e1cd28e6c73d0e31471604491c4a397172c2d8827d0aa5472608a918d024d471e04480b8a38b02e48e0d1c10e0d470e07b8175024e1c8439551c18df6029a393c08b014a05d439386f8818b024407080c4a37f18cc3128338a37b182c3098f5b9fbe3d6c1ae51bb886a14327bbd0ab233a13540998f76a373097411151b78f9e1a828dac2b106820b5a8d9c667066946c60758f8a96bb03740698b5ca35f124426c51ad8a3627628d5c48b09062c12709ceeb0a5a384a8d4c57f1fbd469e307835ca34b14ac62451a3811e02e2680c0dd01a634028d0cc69180a158463e505181ca41443f0519f8dde1dd42be519da15613628cdc63509b13d1e20c8f46a33307dc10651978c7e28aa1b6c26d06d9465624184a8a327056c09f51918bce08d42b8518f822a4636389871ea3171d3416c51898562450255dc46d157532d61698cb4a30f093c7e151598b7645628c2c0790559460e2118440a303173c1bd86b2a2ff195c35f517d8b7a1a928bdc103027545e6306858909e928e61a78a38862b0d041588314a2ef0d3c8b5517584da0de41b451738c061a828b8ca8308da29da365c66d07261b2a8b7c5cf0d6545b61618636a07f179c337903ea2d70aec7d551698f4e459e3f991658c7a1a8a8b1c64f0d6545861628238a2bf1614350515d85760d3c17a515b890a13da8acc3cd0a9d455e11082faa27f0e8489f4fb786ea3eda89fc375227d455612e82aca2a740242d851518d423f5c35f514f8cde18da885c5e722154436324910ca29b163427a514b8cc21b328a4c091005d451e158863f2281283615c8a0ca28b056409c51438442154a8a0c5350cba1f6289fc2bd06d544f631f86a2a277160435051398e621fa2807c483201d28361588a0ca26f16bc14d435f85720d7a89ac15f027d44ce3a78616a263096c11e512f8b0e1aea896c2bd05ed437e1bc90dea2570a3c2d8512982b604e2893c7130dd944961108554a24717241ed50bf8c7a42fc7e58efea24310bc882511f8b9e0e1435b4f678cae138c35f8f670a6144761368368a23710bc287850aa2330af431b47eb8c7a138c35187eb0a611e363c6847ea22f18ec35051158a261ada889c26d1f6d444610b8296a21f121487e510d8cc61baa885c3f708c11eb631e865709c61eb42985109877a0f5a883c6690bca1b22882c5d1016a11327abcf5709ea160c2c491038d423f5c35d51018c8a1f6287ec63d0d3e3d5c27a87fb21f91eb63d787ad0dca3d2487fc6a10afe1aea87ec5890d7543de3d384f68dd715ac2b785950dd643dc7e250fb9fae1a8287cc7970fe543de0fd8552a1eb0ee41fc50f3a0760d7a878c16306b143be1008fc4a1db1e8427a50eb8c960d62358c5c70c9a1ac2874c7e108c90f562e483d51ed9439e3eb87faa19b171c86650e5879a4352871c097018543860ae8138a0bf191c82f50df84da0dba81ec4e30d3e40f286ec37506dd436e1308358a1b3424c27c50d785660d7a065c09701953f567ea8eae9ee716ec7b950d59fa23bfa34fc7a10dca1a7a869c3cd09c6120c32084a6a1a31b7438350cf81e204a438e86e2a19b19347b650cb812e0312864c42b08c1431e21187b28f3f1e7c29850c58a96430e25387bb8f2e1eea860c5110d6142fe2de86a0a16f3f2c35150939f961a8283ec5e9204141ce28985cd0d69417e2e685130d6140ce21184f4a063) (ReplayFast.packedGroup 6 0x84a57ac2830b5208dc31886330a7a150482c826115ea014411d8325256d41669528c1e95eb0a0c82c401f8b5208dc312859f0b4e18c4319853b0a82187414d8297034e02b40dc92b525664a34111801f0d12020c03f8fed09de0434266846115ea2ffa959c6330c3a0bdc19f92b2a583173c30e83850d6e16a496081b305364b0407585cf070a187435b86b30dae4b142d481b3053a087415652c58b5206cc961c29d254e0a6a960c38517894afe21f80d901554af60a292bb81e2049295cc54917d94ade0868feca54710542068c64a12b4a8c84a8bf6a0b34a646268bed16f630cc5ff92a3082a05342a4804903ee037482c52b58b5208dc31886330a7614f42a0861d00a23e8c11d8fbf1fda0bdc192810ca5674a6429e8541189a304460f8bad16f630cc12980db04be4a340a680f308220b3c08a87171f8601240238bff172e4ac6192823aa55f1c5c08b52ad81c2024406152ab81aa4aa604580a4a54f14ec2a091b8a54b2dec1698beca547093c1248be6a54300e401b8beea53f07dc82b4c378ac230da94ec6f10dda1bf48efc71323bd4a6e22283dca53300d401c8b7c988f03941564af58a7a31346088c47186e17bc57a529785d64a3294ac091018d4a4e2f78e3a97b74a445e9852b17b54a46297852d18f14a3e391812695eb11542b08af4983317bc60c4b6f80e22dba946c53b0a82344a945c54917954a260a38126a50f012c0238b9aa50702fc233527d97ae14bc63a50c58b760f3486252798a2e450e24584f69a8b14ec29f83da9a731dd43774d3197ee2e241698c2a9a5714ec29e8b09161e15cc5854d2183a20cda5f4cbe90a92308a0c7cbd7184a0ea460c418b831e062c7f64d1384be088a686c6430a920b5a67fcc6f18f212e45d04cf584b208e25b7c07b01d6039c3ef4181830a06040174b6d8bd23cfa44dc6512285042604f810903290cc6023833119fd210e7df85698b963db2268c15f099a04f2198c3310c9601246898569064a3484198804b1a6a3f1c67a8f4b0c9234c47df84d11a8915a60258d350ad2133469c852b1a851a1e1dc83da8ad30cc40248d131a8a15a469c88430102020c09e802901f61a1c11d48438ad234e46a28843250604f2421c331009634d401580fb07fa1a1e67a804b1a6a012468985670c32192c7a5864924f234c468684a10a92226a2b4c04b1a6a01246898d450662057c09e80fb0c963d2c33f864919ea34c46908fbf09a33434169854910850cc60248d13009634d45b78b6d09a2057c266841b066204f401592250ad20ff2198c331064a1a12269c43508cd13462698d0b0092344c0258d350d0e49f40248d13009634d45b78b6d1a5600ac01481050476134404183fc9a57056c0248d13009634d45b78b6d027a04e426881d3040234ac11d825904b634641d18d208d0f01243438d12a503178c15644d3809634d45b78b6d250e1344940804b1a6a012493e8d1289a313442698636a50f01246899287009634d4196820124fa08ea943c25904b64a1668c83a91a414a060248d130d0e4a04941c15d0d151a1e19883250d0d4a0609e80290d1649fe12d823aa4fb15a43414fc782b23f1a93dc63f0c7625ea93ccfbf0ad90da6164827106d149de23c927588ea26b2939c5c907a6155a938c5d1053949be074844aa4db19dc33e8636a053061c2879028a4d7038c8714ff78c6a3fda139c5af04e209cc3ee50fd890a149c87e52698cb23f7a933c42f0a0949960148222a303191c8c052638cce0cda300c65709163d5a2ffc6010b2a17fa930c15b0275497e350925d9f9640c292dc2b10cbe1cc292cc0291f893fde286843b1fed495e24884d4a4ab0fdc33784d4a143195c850516d8cce45b2929c5cb053545b634e916ca4a3410c4018fdea49f08e419a524d9fbe162c1ae524b85860da2924c5e1204144ce8da82b12265491e88483d707721352922d0810f49490e81892418f4e1fcc352523f8d3219b491ec2bb0c6d48ee0fd8fc4a47318a417a52378582047417b5235853e0a6c10b826f005d48ce2b9854aa463189c3444fb38cce0d3c7d9522f830e48b6248911aa287172c8a1522b82760e5c09e412d8052008c096919ca4530b4c1065227827a489608381050c6d488e1f2870f8f0e1c3a910c025243f038c90ec1d10185483e90786e2a437057c266813a823303c408c52198b2a168c225445188a2166c2245217857e0b141ac5215859209c41b75213843248462e585529f3b0f6c1eb85c91f39483e38e8124a41b00cc06c86e2a40b16742d7844c8e4b0bac09044698f0e1c92231c46308d136f602580471b7947f62f286d09c771bbc3a582a6854b38ec1528f35a3fa3aba39ac52f1e690a961528729810601f42f682ac845708ac39a42a58e5238ec1528e390bda14bc79a91fd240a3aba71dce3b0e5214b47ca520b91c614744734ea39d46116c68c4e3b88ea11e471d5205a30a13ba71dc729054a17b471d852d1c0a03a42958e3124030ab4890c08300fe13ba71dc47d0e52448471d852d2401461603f9184a3ff049400882289c771ca471d91c18a5a32f271dc0e50bda0ab4130825904ba090439480ab0dfa14b471d8def1bea383c39c874303ee47fa890c7290a5a38126e0d205022d1ca67b2847511c61984366872901c611e423a80e7019a073c6e08de519de350c04791c12345))) (q (q (ReplayFast.packedGroup 6 0x34548d1845307f2106c8f4c52f1d15474e09480fb1b3e0c2c6fc8147008e398406e80590dc6471c74480fd1baa304c663801d002e03848e98e8b02ca477e20d8084a3a70c2c98351c7825203ec6cf80ef061637e40a3871d0f3a049a859c08f25a9398620a8e90982700cc06e8147008e128e37686fb2555127633c867f1f710c2e97a812886070bfc97e412982520c2c0ad91c71d16358c24e84a11d0e0c0c02580451d12345420c80e323bd0c0e6b181290206375418591c71d1612741818e91082e4c0401a805900561bb437d84a300fa039c97d8cc70acb10f497944a39ac6008c09481031baa0c2c8e38e8b093a12847438e8d26023a4420b8059060600d4371870502b6007400b8085036610646638e8901164b5490e8d14893b04a4185815b06063a448e38e8b082e4c046b1805901de007400b86f3022e012c02280050e2e3a2468a86ff01c6021420c8e87259e4c12185d1c7260e3a2a181c0dd01b24c146fc4129a38e3a2c9808d6301de367c0948e8709420a7c8e941299b3e471c745829f260e4c147308e890832367c0238e91238e3a2c20b93011ac600d402c80ef005604a473e816723be033407186ed0de6345437d930e82533a2420c8417006a0164077802b1826303c27484a3093a0f6c2a1804701b24834377871d0eea04a42bc857d06060c2418585d50ac939866cf80471d22471c74584172602358c02c8e6123d21c7474681b3241a331a730cd631d224c048e38e8b1b3e011c20b803500b200a417f92fd2166331c7308d1508ae034c1f590a78f0e0192730c0291d220bfc97e8d9f238e3a2c20b93011ac603bc92c8e61214e4c2c1868e8506b2075416780c5022a114c388877d07d5496617f9258a16700a417f8fc5216547468e886e2a1670bfc6cf80471d22471c74584172602358c01a805901de429c9858359059e036485952fd8ab2158497e530fa5f6022496bc43d014d471e8e38df90a5a3a3a965ce9323af19ec33a9224a38f4c047488d6300b2007400b8169082a4c3c6cf804725ae3a248eb92cb010a331c06680e3241a34543828457238d475e20e8e8723ae00d402c91f90dfa3a340d9819d198e375404592cea5af4c3c6cf80471d2210540b4930100b2007400b841b2596021466380cd01c6483468a870501124b5c747530f82d24c3c744841b26231334277530f8206375474881692602358c01a8059003a005c015930f1d0e10749658085198e033404591f90dfa029c21e83d6a61f012c0818dd5082a00d402c9303198e4c3604580d920ea4b3a980cd63028a05440a78d9f1d1639f46088c150cf24c02985c15b02ce429a14fc4b71d1d0a5614a859d053d4c169818cc684fb09f42d851d7a3ae4c0e0d98e8ca3af0364663479d897a3a3a234c46907d1016602c93051cf913a627491d70f39016602c824100523a44124930280b30164720824f1d2101663338c1518220b1c02c86370052090416f86490445016617f810b1baa016497fd2ff1d154c262b48222a5ff1a04749405980c24bfc6cf80ef024a1c7c37d8e8d00b24c1e2978df880b301640d98cc6a5ff4bfc9828e7d064a39841248e90a60b095474852ff84824c1473e815d25fe0d62982c2410052091c981cfc51cc14c0633f9224a5ff3a4497f81071822305412782551c8239f433182dea5ff09040148e910492095473092b11cf94bf611d8e60a5f712841eb8e86a5f30ee420c83d6a5ef107427752f5835e3a32967c0d9259d4bce04580a6a5e319ac96452ef880e0f9295dc16901c607ca8ecc14523b24aea976c25b06b14bae067843f25d311648e2517b839645ea973c41d01094b9604480cf01714b8e912813aa0271b5480952e188360fe296fc4bd07c90c8e07d81dd02750c6619183190c6d1b3e2f486cea3f3012c8fc51df802e007404242ed83fa0b3216fc2ed05be18da3dec6fb23bd0b7603c807b06320b741ac45658fae1ef42b252dd888a0f5a177c2df04450b8609082e105de18da96dc3b91e8e0fe496cc5e70ad94b5e22c80b8a5ab115c05c46f3806a1bca969c1db21c54b4604492cf887e029a966c15f22f54b2e01d80e701094b262f486d0a58f0e5c7e251eb870247aa962c3bd07b9117622e845f0b611c06054870123314b0e07982d302294b06024840b0ac21bbc3a3822ca56f00b401483db0102048295ac07d00f60f6c959c02d04454a96081906a9f0701f47c151d5848607dc1084bed828a4752227c5c3089d2bd611c8025018d240e7d18238910330441d48c1e9083025c7f647198b524b0a109c34f2519007e96085cf0c3a0e1435986d30dae16a411b86b70c6614ec29f851307ba007c109829d254e097442081a305d6047486f8719188e42a4423c04f00a246fa38cc25d0b4e16a438c8881108e3fb2440c88108f2235238cc1e90b4e16a438c88471fda013c02681de908f311c0504719873a1c6461748418c66187417b868125211d5638c89230712244a38cc38b071a240a109c53b0a7e0f7400f85a9046e18c4319861d034e02b40dc828305f62bd410987551fda1c640864755908e11e4420471996f605340278fed01de045438b873b212a2ffc8cc8bec842718cc29d853f07ba16a411b86310a7a15040288fa304763fb417f80ef021a0c945bd814d022a1c5c38c873b0eaa2fb4109824d0691084e6158be9049e) (ReplayFast.packedGroup 6 0x426a3ddc7bb0a9d4576325915ca703043c254537f874a37fa9bec4a70f2e1dba9bdc4910c6d4de6163802ea6ef16441b0537587b611428f1c5cd23c54dce1d48e188ec71d8c9a8537184ca40d29b7c65b0fb14c8e15f9322a6db1794334856ca6d710741eb532384d64c8a9b4c59b0b5e0a729b3c03f00760a529b2c0b3015e030a9b1c42b08994d860158194a2af042c0ca46518ca2455a7cbc5c31f2d4d7e0cf829ca6bb085c14e535b833e0bac14a5359858645d2889c37322254d5e1398ff706dd4d5628385090c6a16bc1b7421b8ca2086a9a9c3710b4a16bc36886270a194d462429350a17b42043c590bca6a3108c27d534f8b2a168c223534d87760f729a5c41d07b54d26331856c843717247b6821b0aa54d1e1dd83d6a68b154c2aa8419077217241eb51d3882a474a9a1c16502414d062d1850ca67f15cc59850e98b4a16a42d790e8a67b121427d533b8786126a99cd24b0b4a3cfa99bc693090a1f5a7b1c17b266d086e10d8f62a66f0b0c1c88370a66b0e3493450eda142122c29290ed0ff54cce2e285fca473186491c511184d64442998c0fb02754cbe32c8f491efa3f7c2c59034a65b16e431d854c9ff310bc28442c18c6a0b047fc850ca6574c940c093298a0e142424c843b005d4c9e11a8204a64b125c21c8504a3cf10bc05a91e6a647085c102532187420e6c98fc17b263b0af486f53058b8a09b414b46cb8d961694982531b8d421fa47be838b0cb240d42c590faa6071fa42c59302a63312443e9531784da492a938c2c306dd46e62e8927123720a6a86cc42321b14c560be850ca1f743ec7ef53138dc21cb40ba52e98586437a04fc5ab013d13a60a884e88e03090c38052c184924b02170c16305c1490e28c9242a39714ec8e54f678a3e3d9a856c69d215942c602990b09f9f19647e7527386fe49ca096c0d525d101ce039812ca37b161c8de503d8a2e40f286ac48521a9439632090e48fbf165c3ef53078bca4c1a934c5d724d14bf620492fca587053c96150b381a642ca987c0d7014d4b6e20c92daa5a3034c9684af581ca2bd2985c14d022d471606791c4a453093491446f78a6e1bda0fcc53903f11bd629c86f4876f14dc1db52ff82be4bfa8f1c38323c50bbe12f82ee8647056419152dd883a4b728ccc24323312dbe2cb8b6e8e33165c38c472582c61c928d9c34f2365464633891909a03037c68047cd828a1f32198c04506611a1e20c8686a52b038494a4b6d872e2db2928c41d1a8947f633491fca24b194489250f5883243d282ac59920a942ee0fd90ba9f8310647e04fcf871e49447e753078cd215aa04fc10b013e0652982c393249549661609258a08f3fd4823817f06dd1ad61c286b4a3d319848f441ef83e207bc04253039efa0d72939c65104421ec4939826f04d600bc160811d05f5458e217850f0a110e061c091628ec71d8c1b04f5b8afe16147ad53018ce215c2826c26120994bfe267813c86070f5c18183daa5fb12cc22a83e4a5f719bc2b752f5808e052c378420f83ee083a8edc0e5216b031c8ed90b4a5df198c2b552e78b8a17ea96fc0e521c54b5637d8d14a59f16542d28296a597199426f52ab813e02742d85289887a4be292cc2bf005d48ce2f1842b0b8616c20c9c193005d47a636a9024a2331a7488c51e5857e0b0480451e38a26193a8ecd0df1f3e47460c1817f1fd9471e2e18f010fc303943f051239006405a865c21904093c7e891844c8893112422685c90d0d3a2e3f890810a9d3a262da92329cc3038c86540a184de02826eacd3708ae3c7a6cfc5df0bf5305607891d89823073c284479d881a0ed422a92de853f05148f1427d87ae4be41dd84608007304460a80031b3e09f49658e8a84fb14ac7474129852209f202cc6fb25e5000e6088c15000605140a4814b1ac639f424e8e8a80070a7c74580030cea3a4a001c129095e000c041802b1d221e7473082571c823a2409484af053e3a2c8e38e910f3a000c01580831cc2095c8e8805f23ca375472083fd0ab239f402c8c11182a15e43e1871323d23ee49618d62a3d3471c14f8e8b0246187c310867b021a4bd485251e598223054085867b1d25474e69c8578a3a33a4420a80030056020c09484af0f3a398412b8e41006e0ff42ac8e91008e016437787750af23a262a1854907b63a1a3cec1290f3a3a228e3c29f25fd39861fc92d907f9042e08591e4853f0a7c0944d158112033c0534129825205140a4814b1ac639f47458c1518221272181c5c90aa504a61818d6302524bd46fc4cc7876a4bba185c45525dd0c0e01a804700b20c0c1858e611f850c2e06c8cc702524c0c6fc4129808e01640a381291baa03f46b1803501ba39848e843038e461f32094c047028e03bc94487230e3e1bec001808300b200ac06e8e8d002e3a1c96e8cc70aca0f5a00bc039081a3f0a001c30b1bf204a407d8d9f01fa375402c8e611826331c8e380391d0e000c07091e9003a005c0b292e68007471c0018e91025239841858df901ba03ec6cf814701fa375407780291a2a474c74490b308ae1c243b6872107ce0c0c09251d3a38e00e4743802b08320f5c8e380391d0e016409480fd1baa03ec6cf830b1bf239846098cc7088a3a328e3c02b025239841858df901ba03ec6cf814701fa3754023805901de1b8c382871d024e12bc8e38e8923a6)) (q (ReplayFast.packedGroup 6 0x4d9621585e31e0211849b2868728b9528624194a0a94b05f488d54a3890a0f342554ecf83b206fa726cecf1c99528627184a6a93f0f3478b4f7b8cb23dea926c657249952762eb9016a4bf121492f5421a8421aa2a4dc4850a32497aa4bd4970da14ff632c93fca9334d0479f549782fa4d02a4ac5b70d513f2e9a88fcb0f95215642a8710a9270e2c7ef94919fae459235dc5dd0a4e1aeaa40c4252901439654f90e514f134e669c857aa91f3bfc9229158a91b143c7b0548b8bd21182a44c461290f106c1fe54858cca1a22a41c5bd0c1a180c8499032a0bb171482e5157a556455aa40c5dd21d943062e086d70c8e43027a8c6610da63d42a3fc51f0cae409a07cc0f9056a109e213842928cd51f60be91baa8f712f479254798a36443aa3bc2b10c8a1f5aa3ac51b28e7405c34f87faa8e305a4042841b08c551be1f68462a53f198436851ff84864a7a3a1c7210e8647faa36c089016d4a0624e81208fc303943f09281019151ae09f81390cca48927a2c41d00820134072904c8fab1f542888f44a8d304840df54678dc21cb40b953c3a78645d2a32c48b0a4640c28afc75b0dca457c81a422b848608aa9d3c411274d3e5e34d8f968c03146c300407380d601caa31c5bf1b3d14a632b8528a1431a6c85051598c824562a2ec5c327c93dce3208f72a64f0b1499342ef83fa0bba3eac51106fa061c1b7862128ba1f52a30c04d08c5483e024920e8de70534379545f93c227e41f189c8a7b3173c35a5345a1764d1258bc48509062c5a2e3c5c727b151762cd86b6a8b702d414a5459a0324f4a8e4c145239151260be81dea39303c48e450f3a1e61a8a337c66f2891515e28d8b02a8ab146c59246178ea6185a1ecc3b907b102fe05f80eca2a7178c8a943178092011c18b54538f0e0f9a7bdc2b90d2a146c2428f7aa8a311d423c8aaca88b148480a51bda88a149c8de544f86fe25faa26cfdf2006177457b544b8a3640ca115c1f704560842a24c3f709bd511e80189f6a88b177429386c28a53177429486c2a7fb0ae41c793fca887166c2d185f8850b09d414285b0a88317744e4543f81fa4d0a9bec533079a4df2a1cc5c91fea50e4017525384da494a0acc159027950e61e98446a827504c810514f9eb643ea2c0c4850b01428629e914e803b0074a1c4d899b120d722c0d0a10b02161c87d543d83720a52a1dc5b70d4150e60358120a22b173488a51398a6644e43e2518b87e20f127b6d18b0fdd1bae7b692f90dd5453e248914ea29b1fbc3f487d9203245327f5cfd71fd550de3ad86e522be0d72a1ac15d02794a960be92a49ef73deca0187fd0b0e1f629aac37d26a94a9633783f724aa4a9426f51a982fa3d3a850c68f0fae1f643fd87ef23511f1e3e38f792141500e34986bb0ffa500c3fd53bb8ce24eeaa19c2b305b5193e1c1864ea8631f643d184f49f0b502c2d18f84a85f3d840ce8f5ea85b169414d52678a1e499aa15c5c5053150a631a937908721432a13c7ef0ef612a28d4d1a90d4106160c2843b0a1950962e2829aa8473f1c0df51e78a1e479aa10cfcb22b5507e1ee841e95eb096457a541d8586506e0c390dea6f30b149bc541982fa3eeaa0bd34d258a1432a0ac5af087210ec11b802ea3d714448f554138b463d3aa08c66b0c6d503e1718636a73b0e5c9ce45058a0a06a428647678ece400a9aac1870a224d52a06c1871ebd502e33586d0a663056499854098c521b427f9cff31dfd501e3d38efea7874f0c86f54058a4e214aa01c7d928031e848a653ff8bc617ea2c7c6910b1d4ff67ad931aa7671a543ad93b2a49b149488751bd9ef240c230bc75d2379163e2c786170fb2410c8dec7fd2499163e2c791bca7f707940f08097018d4fe626c84d709260fea9fbc29d03f6240a9face371d920ea475653f3836a314a9f8c42f0a1e3e12366c66b0d9947ce03e91f2a7df19b41cb86cca7db0dd48144f45830e3d129a9c39503224d4a9d9d3b30fad4fae33584dca7d3120c43153e782fa458a9f2c42b08954f8e2159104a7c30dfc15e826d23b21ec410b90469e7f0e5c79f531786f64c5a3cfc5190f3e4f4a8c7c0f1028a463a9efc37b22394f760b481f2869b0aec08f834d05ed4f6e20e83dea7b3010401f8556a7af05b408781e9037d4f561ca9048a7a7146442950e5890a43929e8c397026e07929e7c42f08994f363f793cb8ef6129a9e4c16302414f1e09a84950219418e33990628e9f1a8c3a787f4a78b18b43189232a78705ec1d053c181b24a72431c68f07120ae443142c185824efe2d38636a77b199432582bd215a4372160c2bf05814eee2f3856aa773496431b53b78c7a1a3c9dac48326dd4ece2c7861306b94ec636d86f8a75f46d41d5820705420a629d6c665235d4eae25a87d8a753199c325834f0d113a5674a8e7ea74f15241e752318c3e48c286ec2bd21b94e9620a86f0a7474c847db45638ae619742b153a1a642444a9cfc6210c521a229cec17d20714e6e1a082d88ae301440298570a73316bc14c474584521d143915397810608e2506ca0d22814e5606d8e3aa6ff061c98e4e95a6fe3a529c9cf4708c14e460fd8238a4af19ac92b538f830e4d529c6c5c91ed9463e8c78124a71703cc08a5389806a00e425553879336267c9c2d03f13494ce61c99338a6df14d49b75383886a142284dc02b005a) (ReplayFast.packedGroup 6 0x15d42cf859700ee0a1c2fd407780ee31325abca01178a165c2d482130aea01dc14e8299267e2d5c5fb909525161a0463e8bf102aa05445ef81ad17112fc603b8c7d08260364606804900662f1419f94c30ff218fc2de9502978b2fc48ec8881178a06f40c74bc5978a4764901c5a90b2e0a628ecc077189a0de42ba8bc5107653f25f8c53d0a822fc467a8bf1237e211c312859f0b4e16a43198597066a074c901839f046e4762901d1bf03a6066c974839e97e32f145f885970b520a5a5f8cbc517e1414e03d807f03e52f1601f88470aea167c2cb85fb254e0a045e24bf18b52165c9014077a0a615d4312861d2a0e1a24423859f0b2e17ec8df815f00ee493c827925117e1413e01f825d209d2fc62cf85970aea17ec2f6853d0a8233d45f492a3237e0bfc3128633066a34845f8524f8a7a14fc26683fc9a4303aca8540778c4a541c30e86890b3e165c2ba85fb237e057c82985ed05fe14f42a0807700fa020c20184eb083a106c9278cf52a1634845f88be89a4314f42a08cf5237e211c31286330c3a4a9c140828305ee03ec998832329b242a25f8c255254234840a98be700924b045f880dd0ac234e2960c54903ee316c06e92c097cf2f9c2a48c00a49f1894319853d0a82493a829c6250c3a541c3448a010c6614ec29e854120a6020c2758b09163a493c2cf85970aea17ec8df8123054214f429d8b2b0cb60e1c8b287ef0fea1e6c374900f2a1f14b41d75053aa0e14ec2ba86250c3a1a242cf85970bf646fc0af9052aa1b14f42a08cf4a0a70aa41559052a9fb211c312863305520a1c7ff94fd0669541e2cb85750b3e541c2fd509fa13e1f12a83c53b13ea15d4500928b0d020cfc2dc863b2a070a8435087f50dd24a441d851d1a3a20dba945c59f0b2e17da8dfc53d0a8233d48df4d21a5162ee25e2d3a9069e187431286330a7a150417b82f502ca348412e8283178a0aac11c80fb010a0cd427583232a064cc2690c6330c3a0bdc4408d21246e06ac0cb90a8aa03167c2cb85faa9fb18942d486330b2e0a6499f82a906720e7ca7e813103ba42a299fc5a90b2e0a641548ffe9a574cfc5974b6f8a8214fca8348c385660b5a2bad5092a02324c84789ff0a7a14eca868b2b0aea0d3c51b88c71186084c5fc824f09c2007c59791f10c7e1fbc3bd8b6f1caa13ac58e8d2b09064edc16884a896df14ec46280cd16de2f8c0f584790ff202c45ac550d84262fe42a4925118cd542e0e981f2aa13007c36c50af8c4a18c4319862b0c3a074c0e790aeaa0f06048164d2182d2038c312863303e60754690550586fa269260dc5ef18355406312861d003e5402a81c1d92151540636c8684a9fb1894319853d0a8208e419a94d9073d2f162d485970a7a1504a7e488191022f1260ccc19190553fe1ba82f4a9fb240c8df54fb97ea152462f54f98b4e14ec2cb853f089a0f72251cbcb16922ebc06a814d094521060818840a603179c1fb93009c9f0b4c72754f78b6e3ff2a7ace370a5a3ce2a79cead1e120e9c71b54ef82f653baa78c5cb0e7953be1c882c304da0dc27b6cf6d0d4153b617483589a7734ec22b8f22a8f751ec6e1546180a65182a75cf2908ae350a965c053009e124496554e98cd61244a5454e18bd25382a73d02f13495396037806b09dd538e2f18053009a538621584648cd317943348570a92f106c2305329a64a3dfc994509988361344266802b07f12a4612d8fc491a7147c28d8b12902319641c6909883232a444088191292e234aa54c04f00a6137aa4bc96d0a42503449e48d3902206444b6851f12a506465488811295223540c888d3292d52a654881910a3e14844ef8f5f138d434686880b895232044552851f0a422a4448f8f6915054d4e33982c50c6d20469a98811101d4d16324934490230e544d3480f923e20444078187292f0de49ab5353a6a6525ca54818729b952a6a54851d12a552a649e92c9086a189ca545497923e4d4e9a98661292d4d4e9a0862709224b24548851d15054d060c893530c5218d49a054df88b247128a2c0fb2289477e02991dea6fb19049be54dd9e9e168ca0552a589224a92a6dcedd1aea12847745453a8a60192a6cc33503b20ce2850cfcd21423d3c21d9428a9af0acc31f8d88a773192c34d85a708764ee217dc1af05f54efe34d93bf0a190b06325869b092219ac1608f4e8b1f120c32b858ea9ab19543615001890a4402309c437018211aa308c5330b7240043e2460b8c22181430586130fc94c6e31d931aa9a70e3c93451178b76445aa68c7a710021ea482194aca99f192c85d8fc504b60bd2049c093005d4dee34d937aa99b1854306860726070e2c8a7cf5b229e4c0c35054cb8c9600fc01e82f8a99305ec86e54c7923a145c48d53458cd2179498393450ad9531648593d3120d530e02491fea8b70dfca2d5341a6821b427ecc5d11fb152fea5f8446a98316e492f54bf837a112aa5bd4b71ee552f612c82ac9cc307347304fcda6323f3420d87daa977148428f8a7ea973148454054b78f6e1f2a7bcc5e308c11aee9e98f790d7552d61f88460a96717744cd54b18bae274aa57c38d0f1d52b61c591a6a9573f5c80b51958b721aa28c8c4e3232919be1c69003134904d633783f72216464409a9008a34f405c35f858b234d52a60c3850ca94f1f143f7877b090a0f3485f852b094d)))) (q (q (q (ReplayFast.packedGroup 6 0x2d2242ed2a9175e067462f44a389462d9442e8b49011204fc42d8cae8aeb03cc2ba44a3894621761438c32894700d41098c0110b621745f78243254601244658c33094606a462f485d809a04fc37d803f251a0a0c1678b490f7a4aa40a28baf10822e6242dc0d901ba2d245e585f9836230ca109c25b1ffd04fe38f813f10b62fda09fc10f006a30040248213027e2e640a2885d25461bb406c8b490c66037c06e8c171796098414181b102ce3e4a114c4af0f9904fe109870702ba08a462a813f182e17e455c8b4914ce2d940ee80c3004604e255cc13f182e09840ae8213021e18cc14182871f25299e38380cf28d917e629e853f00fa03940748b6516924b94229845716f504fe1148c55027e033406b80db01a22d245e58b650122074c061413f980208a462a815d042600d42cf8c650bf221240a68151179631740e98681027e40841d042298452305c1d38bcb119730cc0da8c5e918b17bc63248a383a207ca114cc6704c205741098c01009200d43f38c6506b21a041248c5d02a21bb4319861d01ba03645e58b4905063e32109cc010e820bfc6328249045207dc1098bee90bb0924632485b864a0bfc95e8b989093012412486ec8fcf31942fcc40316ee102c9278c5a85ef18cc30e828105ee4a9a2bac14d022912b60bc8fec83130e344c1407780ee0e1c2ba88f280ef0624627818900ee31640c6c379073506260c680770312216c42e8bc500ee0e6c617418d80ee062429e8a690a76299c2fc857314da167c2cb818d050217ea0c6c07703121f9c502853d14d214ec53385f90ae629b436b8a6f00ee062429e8a690a76299c2b98a6d0c4a063430e868909c21f143f7877b0fe242042cf85a70b2e17ec150909f24a252fc52884ad14b91f9e0c485f90c4a063430e868924a20634319861d05f201dc29d8a67037653ea2fcc077031217e400f8a6e8bf301dc0c4853b14ce31343e287f121024cb410385f900ee14ec533818d0c66187469887e7140917e60dd8c8281fb0d0484f403d807a150429f809701fa00ba0c4c5f906f206222fcc077031206341cd8c2106820dfc4c04189985e062403b839a8313063460f85f900ee06241a088491789062631985a906de307c2fc853d0c3a532c17a82f703123e2445145f9809e01442fc48a3a28a17e65cb830917fd139e312861d24a21a0a11bc08101060d620c6c237031a01dc273808101060d6429d853f23c60f7211bc07717ee14f411b8b31031a139c20c9251234218943188b1109c61354590454b8bf22f3a273cd45031908de0c69251211e063429d8687046d0bee20a841318f908de36c82fb2a020a8413082370a96139c634454b8816102463e42378a7a14ec595863b0b721b642f6807717ee08dc84a818d078e0cfc3e287f10fea4204374854b0af61eac451853d0a762cac03b8a690b52427c1c383891f6e2692451c8cf11960cfc1ac814300ca07b41d842fb8db201dc5fb91a109ce0bec03b8bf7046e06342cf85a70c6614ec2cb853f0c3a17ec1308d4501020d641ee844d0a5e3e342fc42fb8b3e165c36c818d0bf6098403b8bf71a8a02041ac82370c66187429785f9036a0bea3a7c53b0a7e143c1ee45f9977615845ef457d887a0f72273c52b18dd08de0c69251211e007c9468207031a0f1c36c8357046e2804174c5b90c760b9e74587c4846f14ec12f928d05ce063403b8bf70a7a231c5958237083230dc626418d9572063416cc2e72519063655c818d067e01dc2cf853b0b2e2fcc53384e7021e0ba461d8a3704c20ac42fc86d7165e18fc3a782d889cf2e243408b8900ee14ec5f98a670a7a2cac4628bf7212a4a8455c88a3031a17b45848b77180a139c59b8b7f094a127c63a86ad165e45942be87ef0f86450439b82b116e9139e25084e71702467c0f681b516e130165bb8b7d18ba054462f919f03da06d45e54b778822105c62e4b759fd22dd48ea8c0509422dda7f4cbef23aa300261dc16329d92fde29e854124fd2fce5c486311572228c61d85a7174a141428a94fa974b169c2cb94be96f70fec62d4ab995724a5c55c8ba517e206e40d5927c95732e944518ab916f62fda5bacbf309422dd25fbc53b16124ae46194ab9974a228c03b853d1f124a341678fe905064a8c4eb85a70b2e112c8e88bf715722df25fbd2991572300462e8049049205449e04ab997ee0f3455c51d196922d342508b389fd3167c2cb85fb03192fde29d8b7b16112ae65bd8ab8974b1a045c4d28b0319228e649868118ca01dc63e8b891146020462694ed23b12e262d4859704be098414b8c7d18ca16a42cb826104be0a648e881b71711228e6328c7d081e00e40c685ed00ee14f42a0823b181a01247f4883d189a2e941ac94ed059e0b9c5c48bf702a212848ff88a3019a02125d2c049081e00e419f80770a7614f40a1816702c605745ef8b89174a12845848b0b14ba2c44113830d272a427a11bc5970b5208dc2cf808505564b9a8eccb8923a312844eb4fe9992630ee36b818c986f30dc5ff418d831a007c94682e70db2313a0c6d50903192fe66498c670a922fe20c6c53b1926319c5fc854913e906260c4818d1fd92fc62d4859705392dee61d8c3309422dea5e2c5a90c6647422fec59f0b2e17f25abc1d51f1515d603b85a90c66150429f883b132e20f41c489ab1fd20dc203bc01f16ae) (ReplayFast.packedGroup 6 0xf66932812081371ef4654809b1b7a17442e28dc507b220dc3a7887687b3026c2e585d11b7a0f646dc809b0b8a37142e887bd19521d3c21f88768f7b026c6de85d1052217142e58d991b8a1d3c3de88be906f106421f8db88f7b15246dc845f88320f6204dc04519fa026c07080e500f601246ce845f1f8a42ec0ff829888bf011467e809b01c636540728da30092367422f831f0acf0ea46d3445f808a33f404d80e31b2a03946d183a71b69026e6e2874f106e01246ce8dbd1746011467e809b08be159c2fd474f8e9e17bc6d1409b818e009c012809901363eb49cb83fa8e9f17b40248d9d008a33f412c8c468acf01246ce8dbd17462e843a7856704ee36c23a7c2891b61159e22e8af50ace476a39cd229027f4734961410d88b2115c788405f80be037408681ab03722f5a086c05f021a066406e87390e9d043602f80dd0c6218cc086813f0e9e18c4319810d00be034c09f81b316cd1d3e0698b5a8e73017c01d80cd0c6218cc026813f021a12b4871413f8076150429f813e8c57128460a4371800a0f1c2a48be717d20c245c8405f81b2017c39c8b4b0c4a167c2d386310a7a14fc31584d90f7a106c1fd846700a6037459e86250b3e16a431985410a7e07540e68b3701822d1c1b886d1005e428c03b462b96a61894319862b0a7a1874858841b0a562d3202fc0dd167a1d3c02f8b528fcf1c74093405f8e722d2c59d80dd167a017c06686250c621f9c9ee84d88fcf2ce40788005078e1894319862b0a7a1874858841b23a22d3425b84e88e732cec3de8b53097a2ce40788005076a115439c47bd81ba2cf43a7c1af169d11a623487cc8e8b12dc093405d80be01743ba85788e73016c02f8739024d1cee3a281248e731c8c3c083e4807b102c7e14005800a494401e470181ca4b4a01ed2910079016602c86ec8dff15f455c92868afb012c0248c0289cf008c09880c285f7299c635403d800a00f427382fb0afa06aca7c457d8082167c2d3853b0d0e53e45a4846101890bee01e800524a2139c0ce81b3035e1d3c6a280810106106417d80e3009a0104312859f0b52150429f88cb03e600bc0ea81d11eb24a1c36885f91ffe1cec60487e718f22e846458c57170a0924186803301b2054486744e7807a1bfc5b381b516c100f627386ff000a2d6c5ef87bd1772093c01b853d0a8210542be925117a61c045de8b0901be00f439c92f5171a210412d92b090832eec8cc82cf1f8d00f601e8ba70dfa2f5c29d853f25360f7459e843d01164c3a380c53f0e02036459e853b25362f5a380c7bd177254345dd80e50afa49445e9803d17be10541278037009a01042d486330a8214fc3808b3d012200bc07780fb171a052c907830d05fe0c245e48bbf04c230ec156836f0daa0e6a380cbbb00922e9c5ef84151772093c01b853b0a7e022c38086ed0df64b5c1ee4701974e022c5dd925117a6052c5c6885d087a3f1c16787008afb2f7c20a8b7116ca2cf406c8b750afa053c0a88bbf1e8a2f4a2bec7bd177254345dd804917be093c01b80410a7614fc37686fb10822e9c2be92f2908354345dd80e5009a150429f8097108200bc5c680ef241e0c349698bc896eb2d943de920296cb013429f85410082024401780e10c6218cc94a80c316ca12b40864b658b3e169c29e813327252c26312861d09c21a223dec7bd1611231602587f88f7b2f7c29d853f04be4a3494b82cf16e249445e98151118a4a6c01a8415167a03643de88491ffe2eea462c5a711892d262a0853f009a02445a444e789ce00125a4c02f166f18c431981d1039a0432465c04d0c6218cc0f98b3703a204323a7c74f20591bfe002853d1196114c7e086fe966f07cc256c1770959232e00288cb016a2172465c8cb10b92c269288adb8c4a1874344470d8e8e1c3255cc32517ed299e63a84b9173d232e928843d238a1f9a462d10510bb14ec29f83dc90b7306c64947e7969a14ac5a9473b80ee1894318853d1f82137c8388ada8dff116422b8c6e8bf333fc2fc84b3096e2e6a2fccc69097a2e72251c15b22f5024e02781030125083620d924e83af1894318804f00a6136a09fc04d229100160028c5e807b013401e40d7803e1452002cc61000a2df429681af1795004637d92a8800b001409f8c23021e09441268c1705ee2fba002c13f1846053c0028b9901e2035c5a481d7022a216c00841d7827e308c1698bef051a30ca06bc005173203c4023813f1846053c087803501b2004408a82d317de0bdc2fc8c168023011c09f8c23029e00d438b92a31f85001609f8c23029e00d43f380050e2e128c06b8b65008a1bb439b81d717de0b4c08a80110419024e2a0853f0076024a0ebc4a30fce035c5b2813f021e0bdc60b80451846053c01a929318c9035e25180050e2e1f9c027813f1846053c01a853b03ae305c37f8bef007e21045d780f3022a0b3c7df8c3318023194146884916921bec06b46ff800a1c5c25187e7027e308c0a7803505a60454003801120ad075e09f8c23021e0bdc5f792c3175e075c96f44a3819a034c06c80dd16ca2d245e5821381224872002c85b006a1f9c09f8c23029e3f0c00480050e761bfc0878c5f245202945f78b4905ee06cc0de888081af035c954413f806a084c600804910b6128c60b8245027e2f2c0a685f9918a4a8c71d413f827e216c37d885d0bf2)) (q (ReplayFast.packedGroup 6 0x146ca4e8db913ee405435f878f0cae39564c989c70ae2277a091c123201d379ea3a857f0d5136f66de87f322ca146c400949d1b721d848d386bf202e195c72a8de7134939562788e5506f6389a72ace550ba614f47f34dbd8fe6459428d88011b721d848d39015202e52cc6de89c49d17510480b4e5586fa14526dec51b293a1afc80b865706fa36f26f3d4b3133e42244d34dbda882278484489fc9b73176ca6a445f88be4b149ed84d49b6b0e142ab4d9984ae4e426cacf6b25c934c613780ad02f23d622b8c6710bce15c49808235026a301421b910a826b19c42f385710269194628c851b13950dce1b9931d04da0af432885cb04424d7a634c5bf0bf502be0578c689a5f19d466f4caf8c7e32ba696c25f06b133fe1c58fdf0ff61d6c67ec6e50fc71a8c30487e299eb0e348de4cf1871a400a66fcfb9268532be01b80352865329e24293888f6f16e43e287b7006e00e431d854e992f0c248c744ad847a08fc041802d07f5006600c84ac992700648574b6f80322dba160c0190581324600c93b883df00640f74c8b8032477a63ec019214131e600c9328826b006409a4c6f803251c23eac0190fa931ae00c915298d30064a1c4c6780324d5a632c01926f1318600c8f7e98bf0064a144c5d80324ef262dc01927d9316600c93e08437006410d4c5780324caa62ac019208d30ee00c91e4986f00649394c3380324962611c0192099308600c902884e700641394181803206020c5c0190315307e00c9234983700647fb4c1780323dda604c0192339301600c90aa9807006485647df80321f7a600c01921512ffe00c8e5497ef006483047c980321f225f9c01920112fbe00c8ff497d300647f647dd80321f72017c019005d021600c8084839f065c0e74be7887e329a0e7d1e9039e066c8bb83a08c5f1a64a0842c9803218bc16582c904da454a2c5c5850b1652ac3504bdf892e12442004bd38bca08e2092c14902492f2e32094a697931a4c80046118d1e18425e2c03729852ef632094c0977718f492f4b778c7a526a5b8c63b16ed064e2d68b70813b02740c943e580960f925dcc5b926352ebe31f88c296af038c5ab4ba78b4615b25d0c54126a52e76215928297371904a5147ad8a3e1eb25ccc64b1f1d22660a28898902f0af440b43778c960dda5cbc39526812e46249918a858f0b1c9e3434d8c960d325c4c64b22592e16325911896ff192c91b4b7d8c9648fa17ac64b05e9026e023809a96f707349354b778d1e44e25bac69322992dc62ce90e896cb178c8e34b619a8a3e725a9c59b28292d2e1bf935a91ab0e34997409f8b4e027a44cc0f10229219621f881c801f051407884bd001e4a3a41dc6e50eb60acc8f7858506b920e632b9302906b191c7f246b78c8e1ada419d0b911a9136e33284da905f3bfc9228f7283270064138819290570cac31b41f783ee1ce217cc64b05f120960718f8a8f03148428c895e87cb102c402405980660162007c70b0f0202e400783e4904700cc06c86ee866f199c34443338666458419b481d81aa4bca40dc0350066325a40bc64b29fd205600c86290c6a52a48c5802e90270574875946a900b00dc8c3437786ee3dc239ec5830d49171e00c904d0d0916062df873c80eb33d419c40718032013c83d4041860e4af201fccdf087e3bea01dc63d21264cf2018c5950b4a0a7200cc019006201c403a82ad00760dfc9b3403b8b02206c03880750b8e0ab401d803f008217443ac82988b03160440e85c708de20d23acc5af0895160600c88050b0220e43ac8823054217a4409803b007e137440a881723e21fa47be903504ca0a642e884791035137633084dc9047160441c88130eb247c43fa86e910460eac1a08805102b2db440a48238bd20e1c94f47598b8e20d231cc2d31bcd171e0188019803220ea018c5810daa00c22c0c07100ea0e149b38557055904360868d2f08aa34b22abc5c10c8e1b5c35940198aae20d400c88390b8e20bc020858110461b5c76f83cd20e6206a2c0c019070a20e22abc07100ea17b4156801910720e149b34019803217b441288650aae1d6440b801923e21fa47be82b3104a17442f68071007600fc03a90a306ba099441945578c7220942ab80411046205c40a82b90cb20e3c2c091e7105518e641280190bda21922abc6390c7a18ec2ab889890cb01c401d803f00ea17441368833855a0a62412c82510ca006440d88230f961fa47a493351029209640d8823102e1f2c3f48f491696204c85182b30032208c31e85b7200e163c419882508de40fc40e4b4b8032205ca6990971029006600c88228fdb177c97740318b8a00c200cc835003220543f6909722ca1fa47be8f490c7a428c8018817102620cc8d382b30b1e2094844852110392196a7788048fdb17148484019803218f40388075055a4ff45a58864803318f403a801905fe3f141a28833008242e43f6882e969b170c2254b4b86f24d9a533c2b114cd2d267eb943a968f116c8e24b3b826e0cca2abc03f008217242ab46b58b821ad259cc51b29a2512a59bc811044a0d12584c5d70b6e440a55cccf1087e3c72533c5331921232e2db86a4917f16f486c487783523d7a42ec63d27d1210633591ae906f0224067920728d91ef632090c48d6b1b5c35a464d8ce6192c15d937a8b8f19342e3474f80a2013c31a86270679) (ReplayFast.packedGroup 6 0x6053852d05aa029c00080b917ca1a6c34b8b8701ba14bc63d8c81083605940d18af503722ed428a84ef16aa1a0421e84cd191a30a440e809b0f1b054c76586fc85ab029c05c8be505aa14b4297868118f50b5605382d50a5a30a216ac0a70a5a0b522bdc51713c50b5616a80a7029a00d400080dd0a5e31ec640841b189206f40d48b55176a15ec37e84ef02be323404d8eca8af7219472a928918c50b560538001095e14b42978c7b190213345d18c4901e205340de81a916aa2ed404581272386472438f82d50df61c4c4328e5521aa045a053c00101722f945ea8bd90af6029c06c8b3f037a2f1a311ca271fd915ee20d81430af64c445c7457b82921a045e040a788362f740538b8f099a057c27740a7814e106c2bd8623082a2f82311c04704522dcc0dc81a309de2cfc5d484af241a03dc3f34229808e00d4371871d045213ba2bdc047014e1a6c34c869702ca2dcc01a84ed0a2a2f84837843d082a114c5b1878c800302e42bd80010a5a2f62000cb450b561684230869b0d3215ec7eb84af01722f942968bd108aa188c44880a700021a045e0814f16e606ec5e340a78d022f8412a8bc080031154203804b0a5a000437686e3110e1bec3be8479014e0c2c6638b3f07664b745e6489196ba036494a8b3e910f101c025869b0d2e43143c646238d361a64443851b112115ee5a285ab0b42118405c8be50d361a64311869717ba31c406e8c81215e1a0461481530ad6323412a8515087a2bd42bd8b638bda1b6257ac03500662e1c0dc8b548af7101c02586ef0f1a1dd422b857b16d6158457a8c0a968b16ac2d08461017218b431184d520de2f742978c7a817302e434d86990b5616845b1852b1fae2da40b48b4496d331dc0da8c3c96c702e45b18b5118f642a46404b6399021a6c2d585990d2e14540d9844a96a305a497b4b45a92e13ba05ccc89215a42ac2d58599215e41140e881cb168a310c0d881ad089a430c6408b83190a2d445b48bb3099a1a0406c808b08b202e46368c27208e1c225a2c69b0d2e06d40d98c49168a2d8ca6f90c5887a1452861c69b0d2e1454640852b18ed42be34c85a10b321a5c2fd86d8a15b188c31684df09b2106ca5486990b42166434b8c890db217ec1548bf699134fcc64450ab8c5a188c0ad816909b142a60da91a48ca319444f650a393420e3c4c650a19536427e1c48a64a12f1a3428d8a5594aa23545405093881a4c32848c5970b4e112a5eacbdd0a562f52387c45721661c3c663508f80221c1a734c0d90dc61bc438286fd25ca11b40534e658c960b9431b4df1809601246f84e5f9cca397c12982451cd1397e7328e5f04923a0a732c24704aa0944732508b83f63ef2190c32128693b2e12a93a49bcb3a042f78eca905713244154dcf9b9e379283dc407001f1154007507399da10fc78c4d35a9d6116422a8d348b0f161ca01506d8c7e3e1a830c53b0b9616c282bc64b281d413632b851f0d7d411e12a8035029e47e2816c51509364cec0dc83bd089540a613b828908b9402622b90b30e1e0f9a75cc03525391c0e20283b508ae4b441f387870e0513a625c80f109d1394e0b484ee90730acc31f88389af7394c75c82d31af508ee100823a9b9f14b46e750019b8e0c3473d4a0585660ae45024a5f8cb2195432b8a5e9fff2a4c28b8a9a9fef03940424ff5994233541698cbe938b13849e545d98bb217544e24a278a36147c5134fed9462145c5144fe98c82191451b454d8c8215327f2d17114e311e423a8a7092a325444af851712a9254628f851b12a13f7e33286829c5738ac65e92eb1a150c4e32c8312926f24dc4a0851d12a924de290851f126d3f5e838906c9f8b16441ae4fad805600b41664f9d8a42146c49c4f938a9210448cf4a47948e0ac450845838b06181c27a4f8f8c7e4ff27c6cbc90f453dfe248862e9eef192c1a786849ee70acc1ae4c91887232427b8c07906b13dae536847914a13d6e242948f0a560f348619158902b117c40a48d5871a196415c88d51eb61fa4352458f8c8a0acc2c740138ac215ec3e0877d0e7e0f9c009822c995710fc6554ca3887e328a7acccbd087e38aa7a2c5bd2482431a5a4cb4928fd3c7613590ca9e230ef41ed4e8b84c2097c14a4e5581b24bca713c36f242a18cc1658c6a9bcf144488f413589223d7c09a92a48b0f16242c394309b7b01440fd8c569b7314ec32486368f1f15fc28d90f68e8715fc28d94068e77146c2bf86bf202e1e9c8bc400d85760bd2005c2450e861c2405b800b001a1cea3b0c16525ed1d1607b87448177116405d46c3873607822c6c6590afe1e9c28d8691090a13d42c4858d0d8651dc3fd457f8a36200435f851b100215fc80b46af8c921a122bfc51b100236e4a4e86af0afe27dc2ee86570cb23952357c8010fe6146c7ae457f8d5e15fc28d88011d151abe357857f1002146c8bf89e08d5f15fc28d88011b7242244fc457f8d6a1e3c2bf8de70d5e1ab428d88011b721d848d3908b2a091e3e3c7851b100236f26f3c57f0f1e146c40085571b7b52c480b457f8a362004a4e87f31b7a389c80a86bf202e180c2bf86a11bcd389e28d880122fd379e4fe89c9211227826dec51b1002405c40087f30a3615fc71391730d7d1e3e28d88010fe6379c3c786bf202e195c6de8e2713c24224a204dbd8f1e36f42ab478f9002))) (q (q (ReplayFast.packedGroup 6 0xcce964927685274f6c06491ca84fb3eac17986330251045600386990cea19ec08a81650ec213bc037827d0ba2112c2d39369086210b46978fb9042e00ba13ec5ed000e3e0c890811502ca322c149927680170c2400541158bda3e0c89082ad000e17b47c1912107764a7c13e8333037e3c842e8867b0cea1a0434c901b1b1e2f3c5c7901d04de09ac513810b0896455c9638b3d083a3cfc96d8e5f188613bc035802f077a333c167870318c610542f7811484fb09f400386810cea1b4c6a981bf039214540be92cd030e3e0c89085ed07764a7c156809b052a0a2c1cc427d800e17b47c191210776107413e92768e07397c5c78b3d18ee32c45f28eb917650a4e149948a87770ab45ad43338ba244847c18b5108960a4e1568bce800f001c1498287037a3062149d1211f06001c2f6837f055a1f7a064c41d268d001e00381a5019108f620e83bd0605032606480070cf619d411e829303521142149cf830da20d942e88699255617b489082ad02161074277806b03523c846b29105013e00b46ad8d4907b509fe23d8639022908f60d49208819317b48908f83055a19ec33a8699000e042c93b85e925920eec969809b08ce134c06440b982be02e2064cd5b267637da003c00701921b1c2f480b5252a06c40f1892481931a64064815f23ae3632064d29f1f06001c13f8699052616c40d891210da61a0406480b519a10326149827f051a0a1c34c83970e06077c215843508ba145498381b7067608f431c8d671c8a375c73f81f71cc5010628a8d1b0675005e0fd8bd2800f001c00b85e9243249da00bc5950b4a17b48908f83055a0a642f485e507fe1b1c33d86750d021a645a88761083a2e3c277814302be0ccc0f090bb0192397c6218017008210f46058c81191b0e9c1d48cd2990311ec3fc4c0b88f60452020c41d27b60f5c884889b1eaa333a00bcc431cbe2e3c40d8c7718da2f946b786f10dc61c2438e80bb0081001e33d86751bd2026c8908f830d3217b400385d1089610bc1bf8df8800f19ec33a86d1144e37a48908f830d3217b41bf8d2f192a0ab436986751aa6070428a84f10d022cf41bf867b18f62e3c00b80070c730ea42968de4800f320408a8047000e32943938d8a822b11e429687f91999005e5c78c771f422cf464f8c6d196a011c07880170de21c5c37e81150c72302c95f8c8c9aa73e0c729816903e6354c93b4c9586fe026c890869904f6325421a92769bf332541568d5a992b37dc984802926751ee614487b898f731ec64a8e3f049e3a0a6fbd057190937a6890867b0cea1a047c186990bda2d443b0841d077613bc21e85d10286057c6f494f106061a1c016842d260e0ab411c8e5f18861b441bf8b8f08c21c0c23d87f911b6482c7fa4de98d3209ec22181c0877710749ed83d729e20eec13d4d9b80f632126cbc365253d36460ef8398851745dc8f08fbf067109e613c828b0b61318e6318eb49b1f165c2d4829a9b1b04ec79f813c97ab17bc6fc4bcf8b3644da5adc59528592cf65b48bd487ff106c1ff427b84f644aa513c15f144d1c0e3638699216a077a2a5c0050a962d6c5e78703167935be6b783a3075238826b7ce97074a38026b1ce411cfa0b4c6b14d6b8bde3bc26b2cbef2209358690492769ab7166c9cc4d53810601bc63781d5259131c60a6815318e1346e68d8e9499ef0e8c67b4d1b8bde346a196c32d040208fa6a6c1c11a070a1c0e14c97999e04dc6814b6b992e2daa31ccd510c7237da687c04b009201146874c9f806a00e40198c9e990b4c248f08c849a9305dc10c802e97ab2f546a381491aa5346e1d383a91d793416120823d1cbd31ee64a8c7a971f037c5c74c99806a00dc0198c989a07009c9b0432984020ca41664cf988c6106c64d4cf78bde388a614cc29049a095472c4cd188f22382199c66d0665333e29f909a99874a545b692ac996b36342f78d96867737fc2f78e34802f052400b833b1bd130f60238c3c996317bc9b98c6c993717a41fec46708c610cc1fe4c43808e310a64bc3a9074e35aa5b4c14d16d11b1634c86c506c618da64ac253049609444218e4a991b17bc7144c8999123a6c2028ea0991310442058e9898f7210c63d4c858a8218da421c8431cbd320620684151d3531ee12682551c8d31de6a885ef1ab531c66b085ef1add31b66fb85ef1c19318e9b98e909893060c0174c43809601246cd4c3d8092011467c4c299c92093c7634c2780a209640424c0b996a32c25f2cfa1082a101c96d8e2c9147038c0ad88a290df11e423a886e97c314b42978ea68e6b14b439a4bdd87e64c1a04bc09703b606525ecc0d901ba32f25eac14f029a05146c740419a0a33dc0208d0297a301347fb4bcd88f247125e3c6d9178319849644bb5882a101c7954bb39936333c6528cc30d02325c6624ba99a3247146674ba38c960d543444b8f81ba03646594b8781ba2e1a492c47908ea24925c3c0d901a632525b5cb6b1ac12e0e3338f7696e73b2c3844b6b874a35925b4c153028e35225aec52d1d512d566c38dc71e1640048c74b4584ba098417c4b3f8b3216ac226481d829a207257ac0530832021211dc23b1f123e42513c69924561b14912489181da0212443c52f1e5d20760a881451b211f9e0a381551a990b5666888371a3500f6025803c8173040c09e40a78b8640aa04dc5cb0aa1) (ReplayFast.packedGroup 6 0x2d404fc00f013e06547b08924832b027c0078465032a3b244bd819b06c925ee22981c12576118c97c8cb08e07118c036846700a630ea232c379032a42bc2f6867b013e199400783850db2306497885e91b1e0dfc232810b012e2eca232c4ed013642bc3328def0382119c23181f31ab6131c6cd44498caa3fca0cac09f001e249204fc09f0ba24f3a04fd20909d6003c04f92bb032a10ac22484648b9b45b4a354195870a003c513409f967e13ac381920912f6003c2f6809f0382318c332867b0db2042c6cb8194813f199400786470b9a11341be809f0381289e47888e311ca23a4448c5b716ed003e00786b18d02318a1b2cd1b1d59003e00781b106c91aae1c286d888e70ea42f78ec687eb31dc1148cb4801f003c1ddc1ad06cb289c19d426380960eea0f2c6a50c7a509a0e6c463099a077a007c00f03ca073422984af08c613341fa41e583ca003e0e6800f038207546a441e5a4ee0734007843d0662360c7648ead19da378c64a8d1908e6395401a8251029e41d20edc66506ca1a120e6c5ed039a076c1c28bc683b7076c0e68453095e07540e981e50d6237920e6c1db039a07546b6866b0d5507360ed85ed215e19ec00781cd1122013c09b84cf099204cc600863704c61aae6b086d084c71b646d186ab106a13ac17682cd03de08041314891839a003c0f341cd83b6074c25781cd24ee10f468e8de529be37da421d34b0d0e124c26f46b188ea2f3231cd10925f2137a0edc00f0381073675485ef1e6d04b61358c04801f04b40e6800f03b653ca256c3f51a7e116479c412d82fa04b20f2cccb1b42359c0f28d1687eb33b46c18d3f03ca370a171cd091aae364c65d81e59b2a1f32096c00f025a072c26681a505c61ac46c6907303c90b8e71b81e5087a33120f2cd351bda0b8a096c19b034a068400781e51c6e345469f8f3919da4be4839812c83cb12bc21e81e486cb199430f8f4b09bd0b8e7578ea31751079668e81e5250a0ea441b8cd683cb342c41b8cbc80833efc14c400f801e076c0e68d6d0cd64b243688f85252a16542d1844d0da60102007c19b001d01b623181d92139003e0d0817d0cca19ec0078463098e0fc4276806c83b3169c2cf846680db42bc33d846300a6106c0d2806d1121003e0d280ed05c613b427581e5215e076468085ed06ca131c884833b0c72003a1dcc84318f50d960ec83652952137c00c80850c6e01b41fa83b9072e37ca1dccfad20ae12b413142e3834a13b427581e5215e0764076845105c6131c21e81d91a020cec64483a9168d0b8ea5484df010a0ee403641e585c6133c0f242e38cf613b427581a501da079402784c9003202146d2869923fa18bc64b832d05c6098a64bc17b192e01b6036817702f200640178637040207f41314df584c60b8c1764d6d8bda35b268ecccb1b42345c68e8d668ca31944290851b1385347668e87cc9b4b17b46f94d6d8cf637ca68ed2d50e3d2d1e6658ea91a2e2d1c74f4c899b4a34746b68ec71d8237d4762400f9a2e359c6d08ea91d3e32240074b51a6c648242cc8b509bef17bc69e4df58816003a6f9d11f0db137b694283a9238a335a6e6cd0b238a32f26d1c3830db12dce73f8d171ace3aac02291a3006a2dca6a4cec91d5a0e8c7844d439a86471467746b18d6210746a493da979b17bc5e68d3c9a2b360c69f8f251d5a370c79c80d120f533ce6508d1519e533a6674843f1e2d35be1c589988acf159c6d14d599ade3a0475d83a71c1507de6e68e0b1ab237b40fb8df29bdf4aec0e04de98a7e14f42d3859f291137962f78cea874349c41d0432b83c6077c195839a9b0b368c2f78dc49ad335a42f78d849bc33a3c2f78ef4847f42ec11f82bf05e9375e6eb85ef1bc128560a68d6c9427284c2b98a149ba710dc050421f843e53c26e4cdf51c1e07dc6f74d1981a6037c68c4dbb804e0f6a04ac0950ad1363e9ed80c904f64842003c007054936367158e389a9f05340a38d4e9ae305340a98d709b1730cc7c84d659b724d2a6b1c16b09dd354e23a847b28a50ef61de849a9a9311442e686b1089a10b41ed4d1b875238da67cc1b3269d33de2e8829a99a7091c7364ccd8c8e45ba662c51518c532c68398c959a7e47146764c8181d2171a631cead0bde3cea605cf8327b92f9607285c697ab3e547024bd3a1c6118a5d9c4d3013e119a5b0c047006a1bb437187130e3a226495e8341198a304c6e94b5d99ee380c6e48cb31d961bf49794b5188a24814215841d16c20ee42304a278c722d72005c14900151d662ce875892f7494419947df818e077a381c451004e10c478f43bb808e36ea199c5970b4e111a08acbd51c31001e08a80b5000d0a4e13587dc84fb30cc7d5415981f6056204ac0c920c1001e08a80070d3217b4340867b1f064484a72827d033e06ac14986c707760594645867b0cea11842cd85a7012a10cc1568d2f1f72444401742938da606e40cf85ed20723f4c020427da9ca17b47c191210cf619d43408115000e1a6419986c70526026c6a9827d24ee0ab434c888102164b4c2338cf90b3647b45f9936d22223efa13ec703000e045434086750da617b433d83330d321b1c149809b1aa644847e988810386145421a827d0252318c2f78d631d0e39042a4897a8e07001c08a86810cea17b433d83331aa644841ddd295124a077c5138fd31101)) (q (ReplayFast.packedGroup 6 0x2a5c593916511aa0e2c3f482298452298a194c00913fe095e1b18200845315c47a494468403146c194400f801e2c3c56a945715162c0c21294cd29a213d2007c257001e08041c58a96840308041c5848504522a0a007c2570c7a0fdc54b8aeb001e45942ee84378b161af21fbc2010651095e12b8b2686c70e2c4d343298d3e0b8e3fd873a84af08042428afb045349748b242018a36146457d400f801e2c9a0edc1db154907d65998b0d15462c94a2a838b090a534439d857f09ea1fec37385910b121d6c2988fcf06ba07a453582b314723f520edc51b152d076628d895a839b24bc236893c833729dc2368a8302122a5c28d90be831b2a6428d90e51531042612b8f6081ff121425387910ef640643f793d30f8a2bca007c52115d50026004801f001e002414085a70b2e00141e394bf021214ec07f8681031a309464194fb28a2522ca868287099a301c5a791bf173e10fc1848a4c831b06a47a78514821317b436c80ff800a0f1c312853b0c3a13ac03681d917f25142004c385001102560fa844c80db01345f24009801e002404a92df012a063403692f10bda1b6400481091ebe003c072804d0e7217b48f992ad0186308c144837f004610dc0ed934301fd04260c68f5f012a17b4007800901ca1ce495682ad01860a241bf821f004e10dc7e3934b01ff206c0e04095831a01b4978800f00121ce42f686d908a60a1c43b843d1a8614b46e6406d8012063400785ed01fe1b64363806d05124142036c5ed031a002407f86d90cd61a64363867b001e1ce404a8ebf09a6119c036828719be14541b18109038103fe83e878c812b192c36c86c70d321c0a004c18d001e17b404a80090352066c3808bc729e900260c680ff0bda2f1c7af800f012a0dfc14380e5055a098412c824123e60a0402686650b8e186c30f902909be2ed40e88fc71a9a145421e8bd91b9e00246e48d5c80131764004832881ff003c2f6818d012a0394156826104b20a040ee81d51ebe0dfc13b82890cca53c442181790a2a35349a180ff02020ce426f907f08b905e621594be812b063423184cd012a2d8c0cd81e6812b063423183f100a607340d281a90342066c0bc8177005e2e1c0c6846307ee132c26384cd08a617b42578b5105c612b433d86d90d021b1c317869916d21c0c100820303fa30f404a8479185208a420a8a130a5a1fe47fa41cd831a07340da81b1001e06340e681e9070e0a845a88479075e1da437288cb13751e361bc839e8e7305a4822418d831a17c623a88e28bb335c43fc852d19dd07de23c84751565063693b800f0bda07dc0c643298a5a361c76687391cb907de07280c7055a0a2410f802708624d2ca5f418d831a003c2758281220a0a1ca7881f5885a4dd20c6c43d001e0a842f681b5035206ec0de81e3170e0e1c0c6867b0db21a0434c86c727d6077c8eb8281009e1324266837f0f7218bc9838bef065207d42ec81f7144e272480888ca8bb3343c2ec8c9908ea27242db88cb0a5a1fc43c985f1168e4714055878d1a3d2d1e66a8ca1195a1ce465f418d836a06a40f181df026e0a940c64a2788b21154683487784ae53d242dc4910a091f3e2db87cf11951b16248842f0a0908a669e91c519d5003e00782290b2e18c42d392510d8a20ae3568505103752fc28a46c590b608a22ccc6250c6218cc30e93bf0acf2e9428a427f826604dc13f4469880e11a21fac40720110ee62cc85ab08950cb61da840507d109fe82b82ec847b0dfc7df4229801e06d4114823d17a9095e43b8514847b08a42968f348453003c0da867b0d02003c35684ed09d606ec0de81a9171e2d1c11e82290266132409b84cd0c5e4c1c196825729ba145421e827f103631b463b8df1029e2d7213fc52d1ab1095e027839503ba03b46fa80848453003c0de8b8f03761a0427684eb167a095c7d88c77196a11ec11442578d02003c0dd81bd035208f45a381e1072e2cf45c783b9260e341412b804704fd0ee6340800f037606f40d4823d168e078459e8b8f0cf6131c3178257008e09fc1208e5f04024b1a12bc52d1b090106332849109be0e5c7a787db04ae166c2d7934500824db211ecb470d32003c0d4867b0d5a13b4332823d1056289a11ecb470d32003c0de8b8f035206ec33d86810d5a13b433284eb144e1b1c36284df0922145423d83b906fe08f21dccb3d0ace0fd211ec3b9088609ec11e45678a5a159c1148d68974310aca4546c5968e003c356867b037606f40d48a270d8e131c31786c517522e8428a4ba9898e014c5b983989743131c02986990cca17441cc82c717422fbc13d844b2422210a513d4dd25e2289a5c8c3c727992dce0c28c5e96c741e42314b47801e1ab45b14b3f920e14844894a479cba0b4c6c3482ba44a20ac09c47818f023e744a042c98c660b22502c1d5192508fe898823e92f7281452347e78bc64a0a05dc0d301751d160aa87448233051408c46b1829a1f9a107c243041d11ce2f190c88583056c6904257a9d20b0200bc257002d11962198b9087770204940405981aa01621b2c63f1ed90cee2e88c58832b16bc62a409f8a361954887400f8d620eec1b2809f034a42bc2f6867b001e027c33283850db20654492833b0c6a4ab4036433ba5e2306436292f11bae0cec66183988677114c0d8833b18e203742398b7286cb027c0d893f4832b) (ReplayFast.packedGroup 6 0x257435685c30d55003e007804109da13ac13b8257017a080440c88970d7a227a05ec4eb09da0104007827704ae0aa41558201191620643f6838b017a1af441640bd91761d0c05e887b29c6223a0bcc3c702f109de965820084af13ac2768041001e20f4100c2a905560212007c38500121b64007894b00821b64007873900120e7c4b5825722ca247c1b187e91e923df410091a684af00244b6400f808200240078b0f161a2a2c35e8b03071650640da827704ad003e020800f04ee002430183631e1206d412b4277a5961244140839b04ee50640be885b030a06ec7e682c708724c9c01742579e1608062968e24801f00241008b27164a2a5c8b2863d27fa1fa45318f49001e0e2c801832884030024100828904ae180e00489fe85132ccc551945507163c2a100c009008213841c38289040227fa144c38716662a8c3a18acd05121aaa2c1c7a7280901061bc804080d3256c28c893c80830e1403480410bc21b549994041808209fe00488ee808301a40048041047b47a44e94041847a124403486990cca13aca0c817d10b606f4a0994dd1ab619ec020827f26f508f603491e9001208f45b6903f06fe11c684689fd0c7a45943f789e9090a11c44be89f713260acc8a04471948628344d2423da3d20322084c397033503264fe91650fd2406405fc9e927a6271a034c0bf0192430411e80c900d211c49178109126a11b44934471819211c4034823d129e24644a689350716148480a87fb10760dfc47b4471a91a042211ec0c9017e430411e444d8716237a11ec0c9047a0424226806906f211c48b287e91e923df42c194ad122e11b448a45838a42238a238c93108da24fa226c069019208f4499846d0212250211ec0c9017e170c217850f245a069422640c980d202fc11e858301920df44a2851b129a08a449a908901da25242388926819308f41be806911d202fc034823d0b06146c30188e3211203b40649479217e195449640c992d203244984603845223c22c1c94f06fa160a11ec0690c0608f41c285d9928a246435e894c847b180c05f8069070a08f421bc43712ba24e448e916521120e2c3f487f712b110de2ee852112ba10dc48e423d847a1764356c51b090a1ab435e90bf12291ab64908b391261176627080ed0d5908f611e85c30bb1180e034894f070a180a35ac5130d69180e03480bf0b07160c4af84e1090a25bc31e91650fde1dec25383c7128242e40768965179624ca2c1c95f27a61e9c3f9916512dd112635285830d45063632c8cf480d30de403440ff8d221954873902e8193176c2244069870a02fc03480c913ae03fc0c68603139e1af6a66838b0a361ceca6887fb09ea1b9439e4603951229f428d908901da269453984719fc640ba0c6c4e1151a2c1456b838b0a3603b42bf85150e0503fe29085dd13aa08a4544838b19fe4054301860f286e1fea034c0bf019202fc034847109c21af428a818d01fe18f48b287ef0fd21dec7a489a10716533480184a7078e42e434f908915560f34573469f95820f3459140ff8a2a063407f8aec831b146c0c6869f217e1fec6b7873a831b146c27584e1031a0e2c2bf87038dce14c479c8ea90d020ea4762418d8cca29e40c687432172291409b86388d7b13842e180ed0d5a2bb4540916507161fa47a490031b3e2ba2356c5c30a361aac542910f0caa367c4d246ab8a3612141c594d10afe1cec27a87970ff61644210875b06ba52fc304905a88e301a42ee852108e217642368ac514ea10de31e9165071610da2ecc52127a611b411494d114f111c605f806909c2170c11e85210bba17ec2d194bf078e27ac31e91650fde1fa43bd8f491fde129a11ecd9f017b14849e986bb29a219544d2406980d21aac05f84e1017a11c427590b9221219ec33290af047a18da238c4e1017e01a405e86ad01ff178c97340bd81da2bbc57e8485017a18f48b28b91217103b62e193fe817b170c2fd85a30bc652fc57e83c701fd01a603480bd27a611b43d3916715a102f62368ac680d3114c35580bf09da13ac27085c30d7a160485c83c707a6087c85785fb28c63f04034808511b222f431e861a80d3087c21e85d90d02138403480cd03e202cc0769209017a06a40dd8219047200bc72f91d7058e2cf4621839b08e21fe4381879f213e32da381cc8d16d62d8465246bd817e170c27085fb0b4652fc1e386bd0c7a186c4f646bd96522cbc320861a8d5b2bbc57e8ab317962bca355c5ff017d18be1aa808481ff18f407f461b890a3f449e945d995362a9c2e3d16927a512b61f88472847b19942c090b904fe18e2114cffb0d461fa480c8f490ed5032633284eb0d3612449f8941902fa14140de80c92172356c11e83450fb6137c13f937b0cf6510a0cdc1371f6502fe1bc80bf0cf61b643568df2817f02fc00484e1070a08a408481cd04520424278941902fa06f40da8b8f07ee066c55b846d15a9066e6e7819b071612b431e9165299a1fbc3f4877b1e923df425491a701e61c9c8e044ad959a11b457c419b83362a8a1fbcafb08da2b3a114c51503ea003c4ff8f3928ae076c8b2838b11aa1fa41008228865315c44fb40bf8d560de4362905f001202fc4a5896b12b625b448f838b040102fe82f84eb001213840fa800f0652227458794571516235479c8a5b037a06d405f8bff1fa90ca6004800f0652))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1504951801f03860724049890317ea2854603805f1789007e00f818f0d0a016417b85a90f61007e00f85150c66187431886250a8214fc0c093be8b4f0624617418f97b61a04643818f00b222aa0c7c0590d0a18cc37f8f910506072434280590c661bfc7c88283125a01642cb861d17b61a0435986850c661bfc7c88283031e169c6b1418f80b201bc0c746ff8d0a01649538bf117b61a042cf85970bee2ecc342cbdb0afa016434088808b4f145402c92cb031d15f602c8c4e831f150429f8515030206fa02cc53d0a7e2f6c00794870d0a00640c786810dfe06dc2be82810b4e068402c43239f8e056419191b280b300145eb8c2518522d3c5d88153087e016237fc5a70a7a14fc5ed800f290e063c2be8281000a00e43428681003e2f5c5fa8a15190603742ec85ed16ce1b620c7cbdb0d0a1a042d3818e8d0b321c2d3c1bb0dfe00141e386250b4e18c42cb861d10561a1237fc1a917b60b64340853d0a7e003ca4386ff037a480ca869095000a00e45f18b8b176e2d640a690928afb54342be48ab83722ed2439c0050a7621cc44a83cd115520260ef8808976b4a5c5f84bb384c23f4a5c9c21704ea31aa5c6cb93177e05245c64b93828e054c5c94ba98716539a5d2cd6f13792e7e2978f069723463408c422396b60a545e78fdd0445006e012801b004609bc6354b6b8be61ee22b4c6210ad20bba5b4cd6b1d192d9e004800696c719cc19c4b618d0e4f925aec15102aa354201ec2490079002e6e18e791d923ab40058d3e96a309546694a1596a2054c50a4b519c12053c6ab4aa38a5e384240ece130a562a8a358c6b110392d1e710852b1c392cf626b805318112ce630c861f09b12cb622c91a28997132c84e4b2588aa1164699493d8a5637f240ec81d127a052c6a34b2388262c8a57dc67315f52c8e20684151e292c1e1418b06961b13b42758084960f52f41024b0587a64862581c047008a33ea57dc13723363f6a574c01f15d106261c5818895f3146470b446f935e274c23789be95e748c426c4aef872a404a574c26d0b9e2d6c5e785b089733bac25c8db095cf01ec7b84ad582b6489a258c4b127551b3e5e386ce958b0e6c7854abb8eb63dca554cabb155211e45704abb88ea2aea551c52f1c2d2a767c68852951719a42f48699086a16c4137826b0fba2f746304a698916145c5ba4a678c920f52259c4b3097a36b2338c65b0cbe29a21f9c65f14cd095e33893bb25b20fcc12b4617871a2902294c657071614a430b87fa81ff14d407f4a898716163a53eca4520cd0fbe2f383ef25dd041e083933a94f3057491344b79dca3b8425b8daa94ef0f1c2a84a738ba204a42254a6b8bce4d22531c61321720f4c01748bf8c7e22fa355c7fd0ff650045e4461789061aaa189c2b90c2e0c4a355c6450d55296e1bd836c9487078c17e81de81a318c431280d0889f3f5c77b418b885e113a068c63303164efa005c0d1001528e62cd85a30bed284e7eb8eee8b4316842d58466941b192c7d5897d8c521a124b5cfd71e7125a630f86270d0924f6358881d1aa9004e12480129263232c8b2894a925b00141e39090924f237c1c488dc924300d40198c9c8fef09441298eb4839b24940e6473592421cd43fb49218e6a38c248ac59b0b4617ea443c6670ed521ee0a581511a9521de35b86d890872d6c973481b8b3a16942fd47f78a5638e2183c6770cfa057497142938d3610d414981f4824b0c1c09247e7842a08123edd1c51a451f1e1578faa8f3f0f7c1ee808325651e5e7898f330a92395a1fbc09b044507de0fb83f68f2718fc31e8a248f1b14bc65d476b8c9648f239ec8871c691ce652f86be8e073c0c2978e1e8d8b191c8b646ada31e4642355c2b3276518be2eb87c68c2708642c0460386ae18ba2fec61f0c4e1a0a2b3c5fd0a5a159a2fece2f0a5638ca2ecc24f1f2516660be85088b0f09ac01745678a5e3cb2238c2531f8510de193833688231a6c81143fba30a436a194cffb0c010b1e2718dd48513431c13fc7a70afd0916774852f1c290836542846d14f107d62e2900a83b7094c12582451c7904ce28d84850b0d03267948f3d0ac239ea036c40b08223c3a020c41d08a100660028411080a31ca007c019003e003a00cc00f0b4e216c1bc8019001e032403686d5008201da064c01923d2003c03b8019000a00e427585a70c6213b43328009295201b434080c903b61f9c04282410266017ca808c27209e301c5fa8c83184a2e7c02481491f2504ce2cf820d0266184c5f441db8c6214f429f83fb09be04dc63f8521212d01b6332800f0c6252a4002861d09d603240ed806d19022d9c5a792eb18fd076e00785fd00310326275800f1a8a159a00cc379001e00642d3885a803313ac0078d4500120dfc13f801901920a0429d853d00ee1b644fb8bf90caa176c54e8b0729262cb200cc4eb001e35142cf86310cca002427081db20421a04a54929f0032063c0d881ad1409006600c859883b714f403b86d913ee07d432a85db191e515ca4981da84ef410c8914257846a00ba007c379001e095c36a924884af0e1413f800f00120dfc06484910d8a51f411ec9c708da26e2064c23d01922db481f8470801f0e1400740bd826e0e6a020c5d909c2010405e86bd086d02f68b287ef0ef618f448e84850d5a08a425385c302f2245a020c94d1242) (ReplayFast.packedGroup 6 0x2b6c3d881fb03fa00b40558611019103f61bc8c2115862b54308802504da48540bd817f0ba2152c56d901d25be1ec40fd81fd005a02d40f481c9088603f409580c98e6a1a740b586790cfe15b486d853f0d96126c26387811a6a032449d412ba03a02d40f48b8706f202ae34086b101564ce48f483fa815702d464f843d02fe1a743c086c527862c8c24d82ff095e04ac0558cf3195233843158ce682571bf437d8721025636744248dc481fb07a405a8379158648540bd901d25be09b456a8c210c222b6c0e4851306d20e1c0b687b103f608640fe825d01fa0c3e05793c281fb4ce415082d5129a242447b80fd128d0b5616a8911127e23fc4ae896306820ac428c85331b4e399c1878a9c85ab47a444882d50faa243a16ac34105a9224647c88fd112223d256dc379242a09b43d88219016a068c95b845095ab168c1bc8ac3242a407413687b1043200b412e80b5220a48640ce92b526960ab42f9873495872b0c0bfc2cb02fe437a561c0b506f209b48dc81951fba1ec480e825d0ba22b5486f862905862b0c2f98f0c95ab02d41bc826d237206547ee817f03062c140174ac3832a4614156812101d649bc0df83d318912ade2de927b0d412ad60868d7f094237524dac16721b521e6007948490ef412c28348539dee14b470d47d78b3e41aa3eac5b71216241c484851928411e0e5c887cc8d5b013c84342d9a73e0b6487046aba5f218e631c84eb09ad18be3698f6e8b1f437c7a98f548afb21dc9ec45578cca1892292c1bb05f111fe289911e8707214c5dd87a90b0a410c81a40bd83c602f40ef437d892232447a74257871e0ae429986410fb21ff47f041eda776014c12b41738b9e07b41c18173156a0df447085d7136243b4210857d0c5e05b42d294c906de0abc4d7848b0a3e195c7f086ab12e907b61c19355136505ce1c1837d156a26c42ab835b10f21f5456186570a4a1afc3fd87a10ffa1e6c24584f7290213d455b84291ece403c7c081ed01ee101c0b9847f0f061cb21c1c9990d5a163c1c1855713711ab64cc89af1362195c55a8fe10b1e0b3c44d89b50ffa1e6c28f8657201e120c3bd87fb0d2214cc32087d705721ab22c7c975156a26c42c789ae956b1ae41c68ba506fa2384806898495171b4c8c044b9842e12e253cd0b709e929ce28b848b201e138c8c784a89447051c03b4881831222022c3c26f0b0d28668c78d86942b4b847734a05a36636648ae43fd8bc60ff219ac621066924b68848db89207366419c48ab8b8a17da443cbf3296a00ba30bc38b0c2d22064cb8389135521cea1181e0831f063c9e146eb8c92172c375486586ea2e22423c63f11ed12e63328c050b4d12de2eb94728967261c4c5903f1321006e25b84b309710016002801a908b00145c9483f800a2daa265c005099520ae0028ad49027001453c47e1800a2a2a3dcc00514e50a4e0028292860f0014183476b800a399238cc005110d09e600282788823001420841f5800a07d237fc0050ed51b16002926c8d67001436245cd800a1732342c0050f7119c6002922682530014094427b800a09ea337c0051efd19360028cde8c6f00146974633800a204a142c00505090c9e00283268c6300143264625800a4dea1ddc0050775187600287e08c2300147f345f9800a3e5a2ecc00523b516c600292328b5300145b245a7800a2e12085c00502151176002845c85bf001416f4319800a0c62170c00505c11276002849c8b3f0014912459d800a2df22cbc00522d9162e0028fb88afb00147cf454b800a3e922a0c0050b6114fe00286368a7b176ca49453b8b3a16942fb44e99136505a222c027005a10e43ee4437806a38ea204cb73277d0dc62c586108667235433743238b8a09b40214075805201d217dd31d07f50bde1c5891c85b3001421b42c9977229fa145cd990061075e31a8b72831f171416441018cae19c206bc0451cd1034623e8d52815f199c1454093820240b203bc0370bb1017e22280ae80871a74713401f8c823d6a00ec40909d1006659c8fde8027102c0094005800a007403780190c4a18c4a548e52800b001400e8053009e00640eb81b3125a17e44394005800a0f1c199801d009e014c0eb82fb10e5007600f801d1881007e00e8019008618cc0d781b3125a007c02f8019003a165c30e868123621acc06885148087010c56d405f9f561c6202cca2314320f3451a4043803a310400c81670c3a06cc4968043208a034406b4043803a007e2cb80190b5206cc14d401d803a003c00c81690c4a167c0d881b5035a2dbc7c181f3140a37a43688fd718fd007600c81ad003a00640da8005078e0ccc140853b036231d46418b4f170253ec21f84a1156900762d485970c4a187434482d9053206c400cc685031e18cc02c801d05ea0a0c00f80510a7e014c00c8043009e01dc026854b00be068c620405f800a00e402f8b8d0dda1bec049401d80b21a140c7801f003a01de4238051009e18cc29d82f705f2416441f884506e2313200fc05918822f6c00f818f0d0a016431981a3037214f417a8b7f04ba3004a8680e5161a0c8c03b453f8a7e09541248bfa8a7f30ac1238c0c80ef1a142d480590c660dbc6238685031e46fc2be80590daa0e6c2d380768a7b007c02c81b90e31024e0028b4310ca2eb200fc18f0d0a0bdc02c9059000a0f1c2d485970a7a)) (q (ReplayFast.packedGroup 6 0x27e026805308c6223c449874f11060134027809f110a49343d6888903d25124403409f80a61fb4965888b013e22223a7c88f11262234441863d0e9e2d2428d8885259622223a7c5d70c7a52545a487e9161222147a486530cb2405ca54884d08ff0e1c3a7410d821a11fa3aec051009a158422b8d108d9f014c0268f2708ae350223fc6d31079063645794e911710436026805308c6043436b888d0c8e0134029846308fe21ba086c6d700a60144010804d009e01bc32385210d9e4b2c33286ad29521a0400784810c6a445419c83d7021a43343ae884f031a225a3aec75d10ea0f3445a475d88da063442546cf809a014c035806f09de375423a86cb915e138c44e4615884a182430a851914f11a5628c90308c1f2c9469d45d5838a50fc0e445639d6614b470345598bea150226fc5ed096513762958ea889673d4424344898a5a24f2243cb6d03ba264c259848925e20e1c2f48f6903ba137434c89e909be150c4e989a7090e2f2c4dc44df8966137424481dd16da4bc41c389a713a627c415c863d090a4d143f2865d13ed12ce0ee89fc891307744fe81dd09ba2db44d389d313be18f424188631325121e15c89f10c7616e46c48265122107762f4848703ba1ee45b68699091227444c487c50fd23df481a82651222158a244c1dd0f7252543f48f7d0fde1e6c3bd863d0bd24a7c1c3848716da122426f898f096626145e590d3131a3da44c544b38ab22db42f484530d32174448884b30fc209944c6835d1ee6172e3078a7289bf52543f48f7d0bd21a6481a885d04ca40fc48885ca891307743dc94950fd23df43f890810fde18f42f484870d2a2db434c8489057240d442e82651222137c7b485cb88f226c226fc4df13de26dc5e589e689bf18f48a0848513ca26cc2b994b68913263c4c88e89078e0f3426f8984890f07743dc8b6d0bd21a645e083870cc24d14a30848713120ae4244856388f226ba244c5cb08562e744a2854104ca09bc1ae8819208625e43fa91f0890f121c4c884890566226c4b84489a92a1fbc9db898b112211e44c24487a92a1fa47be87ef0c7a1a5415c885d206a0d7c1348267090e27744488479136d121e0b687530cba450418b8481090a122424391bb10524c4a0eec1dd13c22db42b18649000e114c36789eb0a2e27549a284e31e5a14543ae938c8ac707743dc86950bd2114c34c86cf12720ae44f089d513e6197c8d584e30c8214cc9be873113761e4421594a1016a17441e387590a81077649f92f1070e17a433587b916da1a64a3086cb085640fc0ee83e107e21744096854104de253450185d10a8209941ae875f0f7e26544fc89f30baa158a4a6c64b186614fa4a2c5d104d6150226fc5d1016a4f920eec5e90d9610aca3092f10cd61a64a7081dd025a137a49fd4610d3217a433588910d9524e65b68994912310ac5ce9061043e09bc1358b0d182d04b62e8854104de04b211fc37f264640fc11f481994ce1924892860304420f4c0178c330b160be23dcc4dd135213745b685e90d321a3c3dc889112e6260c40c899f0c7e0ac48f8865f0fde29a44d0843528fa125c24c84810b0e0fcc83089a2922310ac2e8854091232db47b484af0d1e114c4b98983133a268431f91f1090a1fbc8c493868f733d943dc8f690cc213745b685e9095e16dc3478453130626744d0863d0d5212143f7877b11221384007868109524e1c08787c7228122464ce863d1032192c448847913322e749c285d5236e15cc34489a314ce180a448c8190542224447fc479133122461bf945b2036085c1378c168f731374003899d133e16dc35487ef0ef618f4a5083c70bd21a6444882a1224a268c869899908561ee4a2d48918fde1dec8c8810f0906138c5b689830cbe17a423c8999173a4f9c4d0851716ea3a9c1578b45055913762f484dc8ebb3d1c5d046cf972e26a49f3817d13921b3c7af89e08a4b149417a46cf8d2a22445cb89d5139226ec2718b6d132a0ae432f937d13e64d144fc8535113625fc3678b6d13911b3e4d489c905661a6c21a85e90d9e0e1c47f875d132a275432f910091ff0acc7b9899513aa26ec132865f09c64df483089f29123120424191bb15ad1f5e029844508011f5632293b4800b171434d800505251b2e4dd847913f918ae5cf8e2489b3039c0f9431d863a13622a5c6eb23c1131e3eb84cf2269126e0819128827303ec09e92ff02710ed61da80390096093c0328765274e11e403b437181ce4f721b4c1652662451407d8fc71f6a132437f430fa446468a0a0c14123ee3812170c16b046e13ba0b1c1631a590b56007912082833a4c0da8eac82731324170412b81b24aa207ec5c50009032668c8b2c81572b0c012826d06f248540bd817f0ba22b542a580b51842184456d8369203a02ac16081c90a2610841c3816d0f620864064878101fa23e44a2895f127225744ab86450bba0dc207ec4f90f4e1fcc2bf896f22ca253a064d339027205048c286d5204102ae1bc8ac304da48540bd85d115b61ec410c901d016a02ac0e4809501024112055c0fd06f22b0c90a817b203a4b7c13687b103f6308456a861115b605b410c81fd0a26067405580b506f2032499c82d5126a2be44a240c986f209b43d8901d04ba0c3a055c0b50ba20de4561921502f6009480e92df033a2e1c136817f15aa152c2218c210c22) (ReplayFast.packedGroup 6 0x11fc49985ed1a6207da113c2fb0b9e0d8c04d91e3070218bc1c285ed22ee0ad411082bf0d020bbc10b807b0c960b3c34b847908fa11ec0b9867706ae3dac43e887f159219c41bd823b159615cc6df8e751b0222640a28227224d0deea678a6a86ef19043dd84a685f70d8c04d91e30c5e11e44d7817309c62af215fc09b0c5e478c1b185ed056e07da15ac09b0b9e0e04340838511363e4415f82bb0c6a18a41578377056a18bc04d91eb23c60d8c23c89af137a11e44cc8479136611d423c82fb0c8251444958d3109110bee242851b1ef603fc5249255149d0ad604d862f23c60d8c10cc47902e626f203dc09b070a087403d835505e501ee03d809b23c6173c32783630bda020c10e8385069601fc317864b037206bc08e829d26d23a2c2c382f524724c8444d86890c6a0f7c27783c508ca42649fd81cc81630c040df409b870a0e841c285cf0d6e026c05682b5015605fc1b185ed070a069c86f9215058600bc05891f31fa60bec10f83df273e0efc89040b1856a026c0d3836302fe02b41c290df06f602c42eb80ab1fe20adc1619215005e18d431485ed04321e7c1dfc46524ed086610f86eb0fc220b42f58fdd077e135204dc2b5015609b40bf83630bda0e142e7869715d20a748f9918504ba048404280eb037e05ec323878f0432026c35985cd27860fec314883d0c8e0974355930889f3456c27c8423135d20f67c1939e8137442404d478f870a0ad40bf83630bda1a5c5749185024247cc13685cf053a097404280eb037e05ec0b685d701564d548f093df27861acc240838708f21e3c49445d7856a02ac2bec54b1379144e2c5810b037d0ad62a582b506c617b4317857d0a2626f22a5c47906c50ad61b183850a96191c88a82b5107a175c23c838b135e1b0624288448baf0e14323911506c6175c2c884230d820e2c3fd875b1ee625d2422c51b1e8615fa41ec3850c8e44541b1847913650ad62a589a1133a146c21383850c8e44541b185d7056a269481f8a70884f0e14323911506c60ade23c8172856b121429a8655205e3fcc3fe87fb10be21845038bc90f420ad415b915b084e13d2419c47f106520d67d393f686c736d41b1434b8696087400648338ce61bfa288c17b04da010a1b1c3850742274c4ff83630afa144c28889b90e860e1c1c59049134d144628889e8905b1f84244480191a62c9c28b8b1e8a2314442be458d88fe36e22bec3850b9e15f21b1c36312b6152e3238de686c7152c4a583850c8e0e8488a892f12da0d8c3a1454b92960e142e7869704da2a2c3238835222a16340b681a715d20a7412e892f26a21e9c400896d070a191c88a851b0e8640bc1c389f7262e45d488986630a9516361c28647222a2a2c136894b263a296c1b783870586243c4168acf0b1a285a416c74312d920a62c58120904f0e2c4ce482182fa0df240cc375271d0e863698ccc86f709b41bd83a114b520262c593c8804300844a6412d804204b2002c021000902ae01080aa86fb00841be45878042161a403c021110d12e601084b8831f00840c7440980421022191c0210645111601084448fcb008442247e180422c323eec02114c50a4e01082928c0700843014201804208020ebc02103ad09f6010827c8f93008464047bf8042362a02fc02100bd010e0108042813b008404e47b9804232420f7c02103dd1d7e0108c7c8ebb008463c46cf804231ba365c02118cd1ab60108c648cd300845a9465b8042317a30dc02118b918460108c5a8677008419d421b8042086a2f0c02118ad065601081948b67008461d4527804230da291c021184509ce0108272830300840c044e58042307a260c021183512260108c1688ff008460243e38042300a19cc02117fd0ca60108bf6860300843e442c780422fca0c6c0210fb904360108fae805f008401740858042021204fc52d0a5e3c12037c0210bc20cea027c65f009d01ae27281eb0a61014e1c4898680a31224700404d8bd21842010c02128c22082010c021009a014c69a404fa3e218fc1588a6880430134029846310420084029804f00a201ac28e806f09ae209a037c51d23d2063400394e9105901ae0108051013e11d40358053009a01bc45c94e909de1b2c6ea409f8daa0082028c51900420434028847523d2234444e863d17762ef430d85b314ee2302028c02100a2014c02784e109ae11d436a88ae80a311d424584af0cd251943d1879b0daa23241f1865b0d961302010c10d013e008418080510652148c257806b00a6013403784ef058e229a028c10d00420c0404f80511166146435684e1114e18f45de861b08ea231c1e3883280a304340108301013e014402994f7115e22543f690fd0caa22b2028c021021a027c180852700a6014402786ad1ff6199434092fb2952120431a8f570672196432a88568603027c44f88d906024f4c35d88b10cca1e9c32c94a90afe11fc42c4301a9022362010c10d060222ec04f8053009a227c010860e86030c04086809f00a6013430788970a1e11b44384301821a027c0358053009a01bc31e860f004222f42908301115213bc163430180a6014402786ad0cca1a04a5492fb0d9e120431a88b716c603fc3ae88511ce20c047614021804201bc28783d725961d7c290851d11651d7e037806b09de014c026804f1baa2ad427181af034620223a7c5c9279d))) (q (q (ReplayFast.packedGroup 6 0x4aa4052808d0ec507e601388d68257064c00f8549023a08242a380370a8640644de842303f222940958227156e22fc81987f102de05c42468228825707e4452811d0326007c4de8f7d0a9208242a380370566190c2a185330d2604ac1108731091a123c279822708460acc55b83610fe209a4114c78b0dbe110437e80d9014908864528423203218341138ab709f61fc40b781710f16110420a80d904424aa2095c1f9114a04740c9801f137a108c80c85490412151c01b82b30c86150c29986930916089c3988ab7097613ec3f886f702de05c43c586df08821bf409541f9823a064c00f89bd084640642a482090a8e00dc15986430a8614cc34984851dfe4d44398816f02e2009c0fc84bb096a1bdc25387950ef61e2c3f79183156e036495488d7276107e6013811d0326007c4de901926a205c40b782b30c8614cc34984850e623bfc21185490412151c01b854303f2129c20a87950ef61e2c3f79183156e036495488d704431bf43b686df0dee11542af83ea83f326f480c852b1dfd007e4de8221203207e413382690b22161408e82b30c86150c00f88a51142089c55b87f10fde42043a6854f05b60b5c1e4814f045203d607a80f309f508a637092ae83f3150c0fc8485135e08bc3f48228845f07e424289af0b76108c45088a5091e123408e82b30326190c29986931efa164c11394d70d420d843f781710e9a2ebc16d8255029e045c388873f0db61bd42ae8305045d07e608e82b30c8614cc349822103f21cc2110c5430f6a1fa4110915904532adc11342218d4e066a0fcc11d05663df40fc822106b907e632981930a661a4c21185bb0b26156c0fc801f044f009c58841f98b761a4c29984230b26174c08e90190566190c2a18ab709f61edc3f887ef02de05c4840874d22b2153c16d82d7114a2c2c1e4814f022e15b4388822503f21b6a110c35b1749004600886ec84330f342dd84230c861a847e587f10fde42043c5877b22b211040c4820b0116105406c907683ef0d1c08983648327064c4eb41dd86f24c120cdc02715a1064e4de8485105e14ac3de4189890a0f345cd8151094d04765128a1b08da288408e8bcb147628f42e085e30dae17da0b9c1e703c2038c063411d88f2286a05ec99d02e6237c0c489a7023a267c05e89ab032642244d2865528f23da44d04193817a26ac08e899f133611b44cc93f1045226820c4c11d133e237c0c489a109224fc4a3e8a708313066c4d48193017a26ac28d899d031212da0cdc1dd0325062608e899f11be02f44d58387033606220eed1e311fd064e4b98173017a26ac28d811d133e16dc7fe863f13362c2432c8655134a15c44c1411d817a26ac28f80271352195c08e89a70b6e409c3fd86e50d52267208ec0bd1356009c4d488df023a18044d0817d0326143c4cc846d133634c4149419391be02f44d5811d0c0226840be9383133a266c7f59164823b18fc31d811c82e7009c4d4411d92e6226c4d140bd817a266c8f489a7023a1b4c0ee88de823b02f47b2899a81ff09e4a2e40bda3d211d44d3409b84661f9a03dc57112a1009e04d91e30c5e152c4de802701361a5c1b185ed0b9e193c31787190a960e1403d80ff037203440d1931d035e478c0b9847f015a311c6e985ed017a0732013c5cf070a026c32780ff037203448f18363023a109c332802724ed047604d80ff023a0e142e7864f0372064c27280d1005e478c0d1811f00f618bc1b185ed23e62f446e981f68327064c04d862f23c615f20c9c0ff0136064c172864b0d2e109c24986650a7d064e04d80ff0d2e0e142e783810c9e06e414a8193035e478c1b185ed01a2009c01885d9034618bc99081e30399064e31486270d8a48e2068c26b26b9009e04d862f23c60d8c113802701a2226c10c802708ca0fc41ef93db00fa12240c940d18136173c32780ff03464c740dc862f23d6478c1b183850d2e0a7410382210ed611fc213847914a229ec15c80d0844f1a5c2e7809b01fe0474163864f034606e403d8385005e1394698861d014103fe04d91e306c603fc15b80ff070a026c1138fab055e0bcc110820706c618bc8bb91eb23c611e4068c9af157a294443e887f15922b1c58b84e30cbe14cc2da86410d26145c1bb93370e620f2c3cc87af0f6a3e04035854d0ae615dc06840ff81360e141b185ed0c5e45dc8f1854b01fe294415a865d159640fc0fb42b58136478c2a589af23d618bc07f8ac7090a1a4c1c2822705e60884564864106c616d42998fab055e081c398876f0f6a1e9c2a693d30ae62acc81f8aca81ff026c8f1854b135e47ac1c2836322ee089c5bf88651f560bcc1108217056a19041578207057e292c28d848501fe293c81f847514910afe32085b50d2219640998a7529a61ffc840854d0a9e15cc34f8475207e2aaa15ac9af0c52293455f86590d762ab44958d310b66205212bc1ef09d64e7a113c36308f2089a056c027004602b4272422786c6026c2e78381056a089c17d822105de085c1c2917700f647ac8f18697057e1b14240847f0926125405684e506ae26bc12b86590caa28fc5258a4f071640fc2bf85831491095e34889af06f6292c53a8257157d0dee05685ed0a36409c3fd87a109f205b40df904523e607ba17dc26d21ba060c25c42bf8d2e026c8f185cf070218bc1b182b5042e088417782270d8a) (ReplayFast.packedGroup 6 0xc9460e806318720bfc02a85350a66312c12a84170af21f0c3d587750ee21d5c1a483a507460b3c5e18c0f1f8e056c075825916f202141698beb05062d040438c31083230d40258822810f14dc29984a107a1018e043811d17fa0c94031411d810e03fe1248c4a810f021c030c0611785021e17f85390a6a03fc5fe822d0e921e1c29b8087095e1334622830b1869021e17f85390a6a03fc5fe822d0e8201240548b79006a14dc2518bab01e61b74043808f243e2d7a07fc325065e307461680ff178604742518bab02be14dc29a83a3181e03ac12c8c8b114630d41fa8b5e823b03fc5e1832f185a0c9460e80a916f200d402a85370a6a12bc09b84cd186a012c08e8c31080a0fa43be86e3019a4f7208ec41d02220e8c607411184b20ca2081c4cd186a012c02a80b70816429a07fc32f185a0c941d28c1c816f14dc29a84af099a30d420583e8815301840888bc280c7307412a8c4a80c314b462240558a7214d40308055178605340a9814716f230745ca806305fe0c947e38bfd239e040a031c0551786051c5ca814d16f2054c60e81551872050c59a813880ab02dc02a805b172a05140cb8b7880b7072c24d4055816e016c03185371756015460e8157029e052461c8b79172a45140ac8c4503a212bc2668b5f186a015e22d830e80ab2eac0888b79028a2e540a88c3901e6015c02a80610a7214dc08e8b4101ce04ac3e0873f0db6023c5af81d1015203fc5fe412b9896018c03085350a6615e208ecbab02222de462580f300ae015403180610a7214dc29a853301161b743e18578820714e42998102816f02dc61c81510239040e16782eb020502de05b8b95028a2de402d805700aa14e429b819703562eac5a080f701161b6c37c92a8820708445f540b785fe016c03085390a6a040c0e581d117562d7c047812b17fa08b438680b682570c9460e814f023b2de4088c1af187d040e17f805700aa018429c85370a6a04745af811101de040c07d8bab16f2023c0a786dd183a1d04192822d17f9044617f806300c2050c59a85390a6e14d4930921b1f6a12bc2648c350dfe0fa43c28747045a044208ec06300c2050c59a85370a6a038c273926124363ed425784c9186a1bfc1f487850e8e03fc088cbfd064a30747e3814f16f103fe29c8535045a0bfc061802320d502a61929221152100ee1a381eb0759007e13082fc8033007c0558543003e006405485e3085600ec2568001023a4d2c07f80ec807704ac2a1801f13ae006405486b51fd226042e1848509e200ec5538a931ffe16e435094210fde07943f5816d0ef6043c0f48111016a06fa01dca010566170c24285430d2616e435087ef13c60fcc3ea899713f602d401d412b8a86007c00c80a909c204762f1842b0b86119c239800108ba1a1c3ac902b297e03d60d9881c8153006400f86b513ae02a43e28a008153272c051d4590fd1006600c801f015602f201dcb61277500664eb801f014a23cc4ff85431fd216e435087e901ea009c36c87f50dd23df43f7874d0ef602d4242843d0a6626041598bc903ee00ec329816d02de05c400c8cdd014620dc054810f1a4a1bf40df872103d2074481e81271b65006669880270db202d42e8811113c6002400c8489132e09ac046411182f2528200cc1370012006207ac5b916ee272a052c027140100ee9bb803a8147174425583c727c902361c48341275d007e00f808d151e028ca77894e814702344d7801f151e064c08e8a5d0562009c58885bb08462294321834106ca445c3f887ef0fd21fd43c5874d20321ba416b8d0d01ea081c1058441082a03640518b0f0bde1bcc1d840a3814609b42e29082811b0234236812b02fe0de41368027011a108c0c9854302220b0c86f816d03064d443d280a5217a2bf42e281ed1a562cca088c19b023a12140468643079a064c09581890956044465380270b76108c00f85330d2607d410c8afd03f229bc2f3903f0562198c2b58b2107c2496c1f9865f0f6a1e243d1873322b2460c9a883b70412022ca334219979602320fac11d0c8602340c9812b0312329c0138b31119e08620cdc485011a047432183cd032604ac0c484ab06f209b401384230a661a4c2b9819b03ea420485e91590b8a0b445998bc90fde445a0fac6430a8614cc3f88733156e0ac4537419b832615cc0958379004e0234832865d014a2964536935102da0c8a0c4c37904da009c1e685bb0846121432185330d261e543c8877b21021e2c85e90190fde45648c185950b8a4d4410380a302da0a5486f9215055e18a416187311f7a15b40c485730cba29b20c4c7cb166104ae046811d004e007c553819310d621b410c40a58a861e9c3f98ab6811b007c0c9811d14f602342a48545004e2b4432186a10fde1d348da8a5129de24ca046c01f14f6064c08e8643011a1dec3f780a50b72066a046c643004e2b442dc82e7004e2b442dc8379090a190c25584a704da1a7429984f105a21a843f78bc90ca604ac2108425156607d456785731596179c2b592f9011904ae0138ad10b721a843f490190fde0de424285430a661a4c27884f509622af422f808d8a2a3b7200fc193023a190c00f854702561fa404680a5804e1a84568408d82561fa43c887890326007c2a4811d0416151c01b82b30c86150c55b8227090a460c0c484a701b2105c0fc86ed0df6)) (q (ReplayFast.packedGroup 6 0x42cc38780570e0e3b7c1d986fb1de606cc66e856526d500ae77b805d099a3b9c22a84070066016c02584c9099e12bc629906b098e45140158023020a35e402a82c10282037c6b28edf198e1e1c01a867f0fee3adc0a7806480ab3bdc77384551db61b341b5806108c6038c02a408783663372030cb3f12820e3c48b40558186118a019c05d026e0dc402e84c9099a3b9c09b8cdd0072376c0308d79080e022c62980330cfe0c9a019c0331d6e01540a780d725763492030c05d026e314c1b4405d82b63bdc2518061027604f40e88d2500ba35e43b08edf010e4bac66e408780c2128c0ad813b027a074402e81ab1af1017602e8ddb01e6349404793ef1dee33740f8806320e2113c0ba84450e5a4b843858d3525c9018e89086ce80c3128c6ed8ef700ba018489a806301c6139a031ccdd0056349403192e508a6116c50a406399ba3494067908e80c3128c6ed805d19ba03ec6bc815b18a6074409883311a4a033c03191a30e12018475b867f0cf220aa031cef708a6116c84c8ee680c300d419f814f00aa1bc420184ee80bb06cc77940559d6e095477c4045835e3bca01cc19d1de500de12e8328802b018401b8c31016e30e420e8015172a011c02a85390a6e05a40228bab01ee01745a0803301b2022c36e86db0df200e45af80e3010a0904376840725e64a2461a4039802a2e5407b803880bb06cc61f4045806e30c405b8c39083a01142578e52808b00545ca80371862065c5bc80f1006a011c29c85370f9a1c7c36e819d008a30d434392f90b9206645a09363011239845af40458a6e14d4234403981a600dc6188015172a011c02a85390a6e1b7401c871f08a6115c0938c35095e43d201cc5390a6e434201bc5370a6600dc20683cf087e2d0461f803903662f0a01ccc4b01ba14dc2998037081a0f3c21f8b41007200545ca804700aa14d48e98253049e03346074037881a00dc5e180dd00721d9400a8b95008e01540328045010e303a022c015172a011c02a8765007201941208045187202e45bc81650ee61df402e8b5f01ca322c031405d808a30e405c8b7902ca1ddc37e87730efa00e405d8c3500ba03a405440bb8a6e14d406a40b980721d9401b8bc3008a30e43b9871d0efa00545ca804700aa14e429b853501e21b6c05d80650172021c5af8c0f01122d0407480c5183a148c20d8c3501ab115c1f340c5802a2e5495e82ff049a091c5f5908b17f902ee01b80dd178502e600a8b950f9a12bc95e82ff0e36011c02a8065010e303c05c8c2d0e022eac2ba82cf06860b8460e40b9802a2e5495e82ff061a2ff485d8c4b049e2faa043c2531895011601b8bc30eca1c6c00a8b95008a2de407884a1261501163b98037178601145d581a3187d011638e8015172a1d1462240378ee600e402280871872128401b8b78810f1ddc37e808701c6039c5af80a9a5a22d02043c169081a1dcc3be8039002a2e5402e8063986a1e74622405d8eca1de400a8b95008e015429a853319160904032805d189501163b2871b002a2e54022829f16f101163b98039006f00545ca80470a7214dc0d5819716822eac04580f70db5005600a80a916f10056031806100b62eac01b8c31007214e429b80f3010e07445af8045011e1b6c36e87730e0e051c61c80151ca6106c8598c34802b00dc61885370072018c030805b175603cc04381d116be011429c808f0db61dcc0a38c39002a1e1c29a84af099a0cb461a408780c6018402d8bab01e600dc61880550a6a464c25780870efe0cb461a84cd187212846e08146810f018c030805b175603cc01b8c31007214e429b8771028e30e42668c35009630fc36e808b03662d0201bc0611896021c0319193228a2de401a8037181e037c1298103187202de2958c44810f3114043852b1871021e03080630a7214dc29a805b03a22eac6228b5f07ea01140478c350176134438380ef01f61b7401a8b78806f02dc01b80c5178500de05b8bc3010e307420e8c4b02be037403180550a7214dc12a8415006e2fac12e808517a203a45af8b41008a00cc906808902061b6c077813c806f09540318037020602e40ac8bab16f204fc0a140b7810e307403185350a66035461c841d065204446258b5104ba2ff45f580b702b22de4169822a816f00dc29a8533016e040c02e878481ab03ac0ad8087183a015420980d5184e02145fe824104ba01246258beb025600dc3d5877500ca208c0698b4104262d7a06ac5370832312c61a812b0f821df497e8c44810f018c59a85370a6a0574130808700e22bd420e8c35018a2f0c02d8bab0c660fd40e88b5e819b0a0c5f540c58a5e30e2043c0eb00c1018e08e8bfd01fe02a45bc8035010e30c409c815d023a2ff4024806318720bfc02a85390a6e14d411687490e7e1d1c3c380d504be104c90686ef1682033406e80d315ea2f0c5af8c3503a2031422983e681ab0bfc29c8535023a2ff411687410e6e14cc1078bea810f04e408e8bfd010e2de407d80d504861c945f5408780c630e4207811d17fa0bfc29c8535010e1de43a38230828f103c04341438a7214cc16982108273018c61c8c1d05fe14e429a811d17fa091c11687490f5604ac62540d585fe14e429a811d17fa08b439f804900c630e402a8039081e1b8c61f81af03722f0c06a8b40825714d42998255082e15e208ec32f185a) (ReplayFast.packedGroup 6 0x10ec2c3854080e3011c2fa85f300061b5433e8681236201c4048813904110246161859724960dac24b809c80e346c434d8319048a13f427f854104e60e7a023c04700e2024448a850901c306cc421409180061a04038867d10360d441a98677048a102452181b90122038420880c681bf4a540df407182fa011e0018353006a136442140358d022072001c003030e1b2c001c6d50d3619dc33e868100e2162c085859f046e000c180820a8007126401482370bda2454001850b0736220476c8ed31b5235cc20980df04a621ec0238035233e150c6898e4d0a1e0f7a038c211046e1b5434d86770cfa1a041cd88811db23b4c209820f1d0a037c1298071059a1b1431288131b52011c0a592e70bda178c2ef8a91209639ac7688561106234e2038c0251db23a1412980df1da6104c11b8ae70bda17142088297042a031c082816300e22c0c35884371ae5084640d820f846e0c0436a868104170e6c440820995463b4a0dcc49909fe51a2093c4990b0d032609c809e815b0d3c006837f22d5004e1e18499024d00361a786670c961a2400981b9069e00341788b7f1706085c33385c50ec2210c2f980ad0d3619a414240ad804e024c28a83b90dfd004e1a7800d05e22dfc1a68b830daa087433385c505764ea43b08f8319161fb4104933100260a0c41a8a0529b20b040e240138fda003410b8f83043a17142f682ff0bf6245405685e3005e031c11c80c91fae183c73b8f3700263c8a104c667120500361a7837f0019022e162808a8087010c6ba41f9804e23c20fbc02712ba257c48e88d5121507d6530851714c9079613f93d280a32f8402841cb803228da0cdd1f317a106662f4891083271374752418989fa1ee20bcc15f0ce105c602980bc8207040c694416fa14642820abd41b030e13020aac6911e9244bc3984153871602f20a8c0471009053e0148023021606320a4c37f0065051e232802e828b455401841438a5e14b469b413f8cca0df209ed131040904ee07984f10e4d04e622688f2826714bc29685ef1e6504c603d8958825b147c29089c082572a6c28c8a86824f10ec0174125a63e02aa08fc4c121bd047650c8dc682330d5c08f8b8881ef03dc28f91ac82231fbc3fe90fe8207116422a8d26812b174404a40ff925a0f7a073c6350639016e00d84d711cd010e7278eb08017016c13680ff02064c741b786cb0586039c1ca81d303aa009c0d981110522041485d800b0db2010c3288eee8223040c02d81b301ce009c07f839503aa1b2c0ee91ed259e1b6423386511e71039e02d80e71f16040c136836f0c4218a408881690d11044626c805a820b059c69641038332016a07fc05b03320db2047c1870d95016e136808f284a016c36c803280b719845ad805b179e09b467b942501fe0e54088826d052a494c5ad808f19ee4ce407f810306de016c7458119020a072208cc2eb21e104465ab84670399016e5ad8295267242ec9a4805a819713fc28a405b96b609b414a9253179e33dca1280ff02060dbc1ca805b042e1a74325810b0b4e060c01783c10222522c065411188d6073202dcb5b0d9209b414a9253179e33dca12933901fe040c1b783950d3a044402d819716f6414c0ce8467044600b43cf811915e6100400e4119981619ec265860f16d2271a088cb5b04da0a54929808f19ee03fc08186c904da0dbc082869d039201942b34105830e1452081c39506ce0b2c15e91e100fe414ca3440ffa812447204fc09f168d03ee07d8aeb0a2e2b8207dc51d0a322c4a07bc57b13d903be0da803281c71004a0f40d9a1ba4ba486d401d9aea3ba46d78ee329b6007206bc5c505390356100933281a7220456240cf92d21432066c581050a31a2064c4970789031602580491ce5030e325868281770de4288407b80f61e0205cc6650d5502de1ad8a7c8107196404140ad86fe02b2054c62d0259026e9c18876811f1a74574408b84d6026a044c33b0155021e0748b0681070e3c18940678d2604ca032c67b0c6d01865978019165101762e1844680ab00644b240458c4225f201ec619066900e628d94b8806700cc015c02b1b6601146bc80f1028a00f408b8ef7005636cc01c852d1c3601840228d790e221c5c38e87cd097a147428f8ee70836017402a88f51eca240201cc02b1b663bdc01c8ddb007a01146bc80f1028a14b470d811717da30543888717097a1c1438e8ee70836017475b812506123b6c73781d5022203246924061805636cc77b803d008a35e416781190f061c5c25e8ee70836017450640399dee14b401c8e1a807b00ac6d980451af201840418403083a106c76f8ee7093e1294779803d0f9a4af425f806505fe3be47738edf005636cc0228d79028a314400a80671cde48ec1da8e5080cf051401a88490e260ed48998898807b3be40158db3008a35e40a280350e3e1c8c3898065007a0f947378e5103f6226416783f680cb037406c80871c3501860158db3008a35e4078814510a6394c25781270e46017402a91c880bb00ac6d980451af2051401a80470602050477c80df082a11c202ac02b1b6601146bc8145006a011c75b8067006e050406f825100aa3f0a022c04510a5015e24e872480ab105477c402b8056214a008c2a3002100ae01580339dda14ac77b402b8066016c6ed805d099a3b9c2578ef7080e00ac0e88d2501a6)))) (q (q (q (ReplayFast.packedGroup 6 0xb6228821b1e21009600180a1004a0d5c1aa92170a12085c5cc4025800600b401281af036a085c3df40a18042000c1ab85e109b220940ce80a10319008601085af04de09ac0be818c81c329fc0c2805b91aa294a010c0e10b3219dc001869b01c21d7499280250042166c28181730daa085c02d91f306fe44420b9c0030cee0384992869b0eba00940108503086a19f41a7835706aa485c312881302e64dfc1cd40e18cee000c1aa81890446038498a42238d3603ac11181fd0be61562111c6d5055903860da80e1000606d431a81af1f220d3c27f868103fa12cc85d936d17be088c20f93e709d1088e1aa81ee819745944bc401b8d1e451a001c01b0005009e01380ca80c3009c0304059804e0162110c027289908760139068816f009c05b420d804e0832049c02701250866013945e842b009ca204213804e513a108c0270d19083e0138fc88417009c5014205804e29120fec0270db107ee0138b2e83b7009c4f541c7804e25fa0dcc02713c1066e0138a84830b009c5714163804e287a0aec027141d052e0138868827b009c433413b804e2a62099c0271629049e01389d48217009c52b4105804e2bda07fc027139103d60138aa681c7009c4fe40df804e2bb2064c027145d02c60138514813b009c566409b804e26ea048c02715e1023e0138a3480e3009c58d4047804e2a7a011c02715fd00760138a8c8027009c56b40038006004c0be869b0cee19f4404801d0d8a008c023850b087210ec3568237122a0c046a64047800619f433b8013003a1a6c36280230daa06d42e2817d23761a6c28285a3122a17641954023804e05f436c9499046e0fec2828507008e166c2d781bd0ad20a6200ec0270026126424b8587003a104424386d8803b004c011801d0bca4c1c79f823720950076001801327ce007401186d50cee13f40de81b50932124433e869b0d0220245ef8071013e0e5c19086c7046e44c41fd86b1188609ec8848b8f00a232640ed8b2324ee38ea038d3e70d3620240be838703c607840ae881306a2066c5c78051074e11bc03884e3155101c66aa8cb90276372a011c0270006004c00e84fd09221a6c36c883f0b8a17ec2e993e70046272c23689bc804702f401189b108da2702011c0270cae33fc4bf8a8913a9007624b80030932161c31a867d0cee1a6c404801302fa1d749c1801d03820a34102825b252a290a00ec027002605f428485a30eba00949c193e7092e12642c384910c6a1a0433b816703e2007479f83390db2184c0118325063e05ca011cba701c5004e34d80230d8a000c00982c50a0a06142f085010cb5004e00d80710025011e023869b06060f5c176810b223501c633e86770036011c001823700e20f6c18183d7051a143c3a74071803619dc36a91e7011d008e038802302ce1a042b3407180460d4c0b3801b0cee1a0428780710daa023e1cc808e8047125c001801b0932161c33b869b0d02008c0da84fd0a1e01c436a808f0d8e09ec83083dd004e0e1c19f88f112621fd437483ab075a14b4099852f0f2e2582047d2c9039901c61cf80c88047125c001801b0932161c24886350d02178400e8023063e08d46cc94f100e204e401386d90e0606c4822942a80e319dc36a92c900e23c849624071a3ce0732011c69b060e19dc19e8205073e0a3c36a86c70a8210d421781cc803b34b4976820480370de40014013804e02f447988dd11b63e3c47840038026008c001801b02ce007482284d90529007600e817d00b71d74283809b0a1240e431a93070b5e0e5c09e401da73a08da00dc0030d020912001c6770cfa1a0400d80030812067440e4003804e008c00d835106a6004c33e801d0aaa143c00186810922125c01a81b300b6121c79f81ef0bca038a02dd0450529006e0098681103a08dc0d9801a808f1a6c24b8cce803b143c009808f0d3619dc33e801d046e0c0c7d680fe803b009c33e80130046007433b869b1012000c023848702fa0e5c038404780461a0428792f924ae1a6c02d401d8a1e067422294170606154c03e8237206e3e2a00dc3010529004e01380030db219dc34d867d0026042c0478681003a13fc362856905da0c6c19380e725b6006c0be88e6803b19dc34d867d0026042c392867d0d02004c0be869b0cee4c942f08dbd03fa4db431283071e3a09147c5882500fa4ad464d83f90039004e0098023804e000c36c401380464e0c2848fbb0cee168c283801303f615b47a084990e4a10ec31a8ff904be1a0481c82fd008e006c78e879f29b6250a038c0df03c5011e12f82fd072e2b9c08287de8047009c00186d90cee19f434080710d8e03d40118f3f008d008e01386d90d8e03d401191bb09321c940df882509a5008e12f869b00462d5c6238bcf029e1c940df402384be0bf442084450d36008c0a7850d014200bc0fd936d17be006c47340238d3613f45e783192362008a038c02700061b6412f869b0cee19f434094dd259247f494f87d70b2a16942d1814f0e4a01c494a809100b70c1c02d40918366290a038c29b23e602c2023c1050047058c0df400380e2000c21c84972629000e001868100e24c6402385f50be60d4c34d86770cfa008c35686c51052126401780910bf2150421a850309fa091418081c70506184c99380e28123000c02380230d361ab409386c4804717d42f9869b0046) (ReplayFast.packedGroup 6 0x4f5400a404d8906496a00ac041006205b4071863d12b624c424287ef0fd2406434a88e302c20de400a804d263a23f2026c90f01c61a3c8c4925b12ce40fc4a94031806201060fe803306f202f2018c041006212cc5cb93e71fc90106407803193d20134020848501c618f435187e92032456c34a806903fa2004018803280d312cc4e3404181c627a47e5891f008224ba026c9e901c602c4092891f008324c43f4901922b601a40268040824b27a424280e30c7a049435187e92032456c34a851b150612cc5524125824a02c20a2c611015501a60c88068820719ac36892f103c2051408188e327a207340bd8170839b3b5c2968e10820719ac97886d1028a1b3440e868123fa158c08190791f82073405a92188207040c1d28a271c2d051694a814483c3078410e90130966078c94a940b028b05140728b5a83c3087480984b303c607848fe9295037e05645028872843b404c477929f0bd217c20f9c6871f52112a0ecc165191506c61d387ea81d727b400c89f4808307644b6402b97a624da006c00d18161a04015400d8d020034015c00f0055003600680eb00821a047c19121005606d41568c63137103ae3408e53083a06c401540418d0217fc07585230082165411541b1836206d48394169843a02f2020c681210a003411680411fae02c479c40418d0228e40be8033036a1422006cf210cf219fc0f98169224200341ac8e5307aa107489080b50ba201041dc844b036a10c421693690d5a3efc642810706790036729841d224208a411686790cfe003434081f3059e0d3c05a85d106fe0ee49f2823b02f23f5c5aa42298cf205a47c191211ca6322c20e82290ad508b6340914b03e71a04015800f1f061a04015800f036219e41168b5702d207a40f981b5045e44841c3833f010a322c1ac841d008234d418f839720e615bc5598767155d08be34083550c06322c20e8d35196108b6116816907de40fc277422d96ae1a0433f86790056003c11682d50d9d08b603e82dd08c61684858422b915647ca114ccf9243105ce3308172844f18d4a0d4223a3860c520c3c6550a7901ee0c388e900f6088c161851b04360e1c8ba4223830e07dc3f48f492032088c7ce94af298a2392111c18700f61ae411181fd06f200ca111c1f70fd23d2411390890445089e0fb87e91e92146c81794af21122432111c95919e2242a0c3c07b283a01ec0fb87e91e921fbc3a9835b0d72061c7af913f245e088c1c69269295e33c4a22819112762cdc47a4223920e11b44824187830e01ea0fbd1650f8a251c89e889b11ed01ee03d87fb0dca08a48b289190d7a273c31888d5121101ee115822700f61ae43aa873b03ed01ee35c807b044508ae2269003288a08ac8b287e91efa238c7af903f02da269419990d7121a18c447d422b929204d449a42298dca459448c88f7071620ea113c227139e0bdc4ac900522c9089e28d818d0d7a1feca7342238d7204e4474821b831a0b8a10bcf4d11c9079e97c86730c71075632480fa833f0dd401941958fea200c7ae41838f521fd4224409382da43ca016c5c30d3a1c641a7917716fe00b490a861b032a024c1de8446805b1a7438c81830346067c016804127510746155905c811309b498e8373034e068c0588cf7171202242e891f30c06168c788926e8257061c2c74039807204aa0e2c55121ea44320d7c605227506ae41d87fb234e40ec7ae41978a36147c099418d8f421b942244145828a2d6a0b0c39326b1053e33d875e824318f44d740fb8d12000c341409d868246d41d5820705420772043c2b12735018e05681fc8063003c0188f3080532f9c6db400d9f0600a47298063001a404c8f9400d832e4f74014808703ce05647e38b83001a07f2043c0631ca6106c0d78761035606b49ee81d1010e07f42f985f5013a284c34d85d8813b17d433d86751ef216ac9b480650b161f92043ce530836114483989b128f63ce2031c1af0ec206ac22881ad005207a403180d1010e1a042ff9073136226bc56787ad013903462f680a183fa00ca043c84303fa3522031d013000e198496481af032e40e40504029835a00a40438063015a4c82031c063005205840d587610552034406b90b907b103462d680650a75021e8f4802880c700a48f493dd03aa018c9ee81af0052284c48a8c10805305840d581af27ba021c60885e10b3600a40688120810f06bc9ee808703fa001c25980a181f63bba043c1af03564f740ea87612402021c00384b3220e0ffc22880fb19d2183c558408782c206ac0d787612242021464586cf008234d47eb90731e6a2ac2018c52b1e71009e0798855271500962d382bd07c64f140134021816a02c2001c02100060d541a7869b0cee19f4340821b0daa00940c4814f26fe0dfc0438813006218d427f818d0d8e02840e282eb025206fa0e2c37f287a3e420c6c1e1031902866238d90806319dc001834f0d36086c01086d5004a06241bf937f05be143498a81a700620282043c69b0aae21042488222804b0d541ab937f06fe1784012921704d6085c9918f91044e021c0e2422782fa067c7cd8031253d086e340800300420d3c10d422390420b6210dd37f11024c8404f418d924e027a0b9c399259100962f09217042e47b47c88b4b0a11008633b8003004a00840c485a306ae0d3c8228819122a07f4050c399253d)) (q (ReplayFast.packedGroup 6 0x2f20b6c51f013626bc32b94910d7d04864c280bd013604849fe41499042005209cc27504a104c6440839b0c5504ae528846d14b104762d6826f04d620ca067c241019d045e8d48014821b192c34d834f10261b0a07ed34d258a142a079d2e1246102fe372818d22ca273a054c475138500b681e93d70059028e0be8014812706fc745810c81134c7c00a4087a7aa005203dc0cb002901be1368f63002901560be80b0809b188c08e402d8c7a525487c9190802b028c00a806f02550056037801504f200b40fc804d03ee1fbc3bd874d00f6248c480894f13da015434e822d04860f1c10394a1236a255448986650586021a03dc1f9002a09e403d88e70c0223a202ac06f002a01544f6406f805a08d201ac8110ea21b9489e402d8146040c0f0803306f2028a00ac0a3002a040c0f0819e802b0dd400a802d1dde14b470a402d817e411498e81cf04a23eda00ac0a326fe07e4051802d006a192c1ba803303ee01ec4a781e10cca186c3f489ed090a05b400a90190f0213da01ac2bd0c9601bc33780b0805b024c04482cf009a07e4016891b123a06343d7806b03ee24643f787e90c7a1dec80c919122861ecc013c429004d00b61ba8033016201bc0f0802d227e068c0ce803510c9024e28780928147013405e4089812601342878951298e01be044806e812702c4026937f01790136051804d11e5021e0fc81f7129e1fa424290190d2a238c07e808700aa09342c6408781fa07e437f889b08fe25941358bcb046624ca026c0f30146021c02681f9012601ec03140a3810e23a4079804d0cda0bfc0fc80a3022e167424080a911c6490c2dc889b11d502a624082cf03f2060c821818d0f3217a496483870fc61fbc3f4877b203240cc27a88e10b221084054835d11ca239c30485ca822f03cc46d811711c611d40e6411781e607e402680a30306410c89e87e9203219b496483871ee6164410b40a383f219b428c88e325920e1c08b88db227a1fa47be8f73039a09940518cd0822f167428c88e30a2e07e44738493092a23942c380a3113623845e588ea81e700cc1bf88db010e03cc026866d03f2045c474868f0c7e0acc473848b03fa50ec3f7936f220e23b208bc08711d203cc0fc914b070e41f447186150a32060c821835d11ca16145dd40f3809a021c0a488f3012707e41c586bd11f218fc15981ab229e19540984087810e11e479088e0810f08d404382b303f218fc1ad813910761fec4798839288a238c04988e681b70e2c29081aa810f013404388db0c6202b2043c1f9010e18ec31e88db1136251a043c08711b607e446587ef0ef601341bf9177021e46444724087809a236c31888e6809b07e4112817311ba0e2415c86a30c1643cc3f787e90e9a09fc27888db00933df481a826922be1da43a882b907121a3c1a08f750076021c8da8caf0756036c079824b02ea1cac397872d0e2a1d2c08b82a7009a11ec8e18fc300920c4213fc17311b623740fc822502e60e248af8769057243cc35187e91efa40d4132826904fe1fbc3a6875106823dd401d91b5195e0eac103824b05423f6447080db08f214b423b9483062e38ea13fc1f90d461fbc3a688f9101620341a08f750076021c8da83ab01b603cc103824b054205d47ec872b125211dc378409381263d7a0b9c8dd04fe0dfc019835b039a11d40b988e284ff07e411293fd11e509e60fc863d108d08960fc863d11c9046611282288107089404141038bda0462044c5ed011100962f68102802b009400a405d80ba00520e8c1d1002900b60168014815b02b400a4273969a005206bc0d70029035606a801484cf14ec00a40cd819a00520eec1dd002902ee05d801484bb31a400a406f80de0052002c0050029096e1fe801484ab3de400a40fd81fa0052129c7dd0029062e0c5801484a3206c00a424d8c260052124c4110029091e2fd80148403080400a40ed81da0052053c0a70029091623980148487160400a41cf839e0052120ca39002908f63f6801484774d9400a4239a8ba005211ad1e9002908ce2d88014846316a400a422fa1120052116d0b9002908ae842801484530d1400a421d9e02005210dd055002907f6812801483c317b40fe41cd8daa00520d7c5e3002906662e280148323170c00a418f8b7e00520b0c2ab002905561548014828b17dc00a413f8bfe0052065d31f0139028628d821a813b53bc0bd80ab01422bbc82480bb070e032c3f787e90fea1d347a486e9027e26044cb863f0139032e89e80ca827f04fca57865109824f0a09fd445130d04d60f48f74815741241ca839104da02840c794c90156026c23680fe81430de4050811981120464668801482330e5408c41258f1a3392044c1450cc20de405580b5203a169c29391f30112025208cc3790231047e23a89768233046488980aa82332f041b6801502f62492073d3a10155038e31480e68177171405d40bf86ea0462051c699033101a6332882c802b00544e9404182221a3c0aa87d90fd206ba018c17d027d0056477803113d2010400a80e30d7a27fa020c0e322ca1fa480c84b3017e00c601884b327ce08f2018c01513fe038c31e86a30fd23df47a4838b295a5114801851f13ee277c09a89c6802b00c40b680150082047c48f4041802a01045cb80bc802b0104071863d002a247c54b84b30d46028c54140158082) (ReplayFast.packedGroup 6 0x1f2c3f789c52461010e0cc822a807f16f493d9150806f001c00a8037000b05f40024037806e001c0d78199048d00de01b8015008e02c4005802502d20a1c76a8007006e0a0c1218287002a0664005802502d2011c058809b1f0644840d7801f073602b4030822b007e010c0ec80650b56118201fc743019100de00a80470162026c0058007004a06bc00f81991a6205a401b93db0096106c1f78145007e118433d8675073616ac21986ad0a7e041c03a933a809702c401b93db01363e0c00f84ef1ca605940e48d4d06fe0a0402892d302ee34c4025825a80a33bec6bd8058809707b41cd803e806f08b4121889b083a00dc14085d4808f001c0768047045a090c5338761006e0142017cd310502012c0174051800e090c10e80c104a602d4140804b82ee06fa023c42b000e06440d78245292e02d40f9403d800208c2019c03d0029007e340801e8057023c048804700e214a40fd401f805600cc006816b000e007c133813f00563e0c06c8d6308060984645824100a219e4139809b01622ae402581bb09e20094130805505020bfc7ac80dd00de0c9406280571946053403b843f198101be7ac80dd1a9e015c6518cab257a03c4391815119821c9c6e840579bbe35f48fa8ce280ab0d6408680148097001c10d800d037e015c06b4033837a00ca015c007027e09841208051043619fc33c801f02d6003402e809b20e603a43e482831916340c1dd834f10263cec78c8e371cb6370c13180dd1445007e028800702d604fc1208261004a012c0d382731f06015404d8c8b0056007a028c16b25ed012e003824100ba026c83981a5006500960038234803f3c6c21f8cee8017021c003806f01ce00549e1800b209202ec98f817b04da0de40e88025046e024c94a81df1486007c12f81dc804b00949cf400b86f202ec98f800b02aa26d412b8fd701623bba012c0b10049001e0038014802310d442d40098c925212003c0070012012c05240098022005c1c58051000e0024108949d0ff61e8402581e1011602369e981da811708441c580df0e861b0404d802d02c6149c04886411ef62e0c08540098096022c00481b501a1002600b804b03c20044003808d012a002439a409583722a24109408d80960342045d3e3024101469f38120809f3c8404d404b88ea001c26f80fe805b16242c882b3071609dc1ae4011824e001e0b68007005a27b400885b716ee275a016c02d28761fa47a48011007a5112016c0110b6e181c921863d02da273a008c16d002200b4025800702da00444f685b728761fa47a49335007a3f84803865713ce27642b8898c809705b400889c2807b032c0a9402d8c7a273a012c17b06f205fc98f9343038500460088017819602f2008c0170022001c35e8025005a265c4c0804f13c500b600381e101a200242db86a506b61fd437489971302220409a8130804b001c0f08d3101a2009433981370012135c24483ed011607bc39a40258b6e1a943f48f7d20321af400381e101a205b44c089e301ee1ecc2c88f7301d6275c0d894f10502050200bc00702e5004600386bd1395001e23a80250022001c5b3847909be1a640b689c3002e47ec2db86a50fe61b9c3f490190136174405a847d007a10842c487cf08f6441422581b5005900f63d98f4d15a500b60dd809b016a110c87a827b0d0a00b42978b5d1bf632cc7cc88c4805b14c46648e9d1c8607ac025824f0ff1005e2db84df02061a943fa86e908f2026c0088007016a2d9c90c9209036a06a4016839716ce137c00b81e305021ca407291dd1b76031a016c17107560cfc34586c7013d009600884790136040c00385d1016a2d9c26f85b70cd60a9435287f50dd2005c140872923ba02540da80250bca1b1c9fc809f026e05c2012c6991e7e17640b883af0a5a14bc0a191c519cd005e0c981b500a1004623c809b005a040c00385d1016a2d9c26f85b705420044335897723de1fbc3f487f50e9a3df4374808d130e3cfc1cb8afb026e038c2d285e5067a366414c4011805a040c26f816d138602f44e0897723f6122c31f82b3030626fc53c904303623f12003c479013600b426f810302da16dc0038475002e0a84008901b023e27048fd8265017a26fc0d894d6802f11d4003866108f2026c26f81030b6e20740f486a50fea1ba41d783b1070e05c419f929f0b4a1a2401e80170f61004633080b520362d6c135826f28162cf47e381d31d9d001e2db816d00661a943fa86e9000e1a6401680650cf61a0433084790136137c081847500220a8405a80a9075e07a42968025037e144c66c80970fb502a61c3817123fa4a7c1458b3a802311f423a847b0b6e1a943fa86e909be37845b4852d022a06740d98921015217bc4df8977103e376466d8d7702260042054c3af070e2d6c94f402d89be49dc08180bd016a16dc35287e920320dfc26f810302da02a40168109016a16dc35287f50dd21fa47be901908ea26fc4c38171090a40d4132859119ee13d4150950e805b02a423a89c1137e00b493c417386fe03420b6cf210241023631f80bd26e20232090c4790137048404d89bc824308d400a84df24e9026e00a80cb017a0e2c04d40418c7a195c241851f0081026e09080bd0136065482194ad19fa1fea090c16d1362048428d8521002a26bc0b981750ae226b20bacaaf1ed22b020b9c09b030e))) (q (q (ReplayFast.packedGroup 6 0x3772024c2e90a9e01646af8220808f01240038047113600ac96284970c4e026c00680030b5e10d40c4850321ba03cc11e8019293e010a024c007008e226c01592c50136192c006800326fe0124028823d04aa013400c8641079a012c02c8efc80a3125c313800d00061a6c079805107de48c4729817920820052028d48724610136003823d04aa0064021c46d00860242024d37f00ae011e031800c808b44845d1402ba4ce001c287842f001a000c24b805d003f4d2c918401b800e08b424b936b2461006600485210a3e083c53f8adf005618f47c34011892e126488481810a1e017c0e040098022002403c801f22ca1fbc3bd863d0032006ca50805100c1006e00480a88033001c03c91650fde1dec31e80448023001c0048079003e45943f7877b0c7a006c0698011275200640308045845a0f1ca5080a88023001c00f800901a6005400880bb00f245943f7877b0c7a138402384a701360f1c1e68f45045a0192008c0790b8e0252004c00700f6012402280d30036007c03c863d22ca1fbc3bd8485009a171c3a680d7045a090c1e38207094e1384004833f11860044049404d8c960d3c9d4887909c24e048b54049800e01e400f804501a6171c00d8199002a04dc05b807d00ea08b4324821f242606bc6988069173a079a022c00d00360054013d31902fa053a00dc015000e006c03c801f0c7a45943f7877b0f36009c04384e309064644a5083c7045a263c869809b008a0b3c8c7804927ce0342024c007098a130c03b80c8808b006402880d2804f007c00d8027013a001c03c91650fde1d343bd87e90c7a1a3c062804510ba120ca50807107e60f1c116806e808b001c03c80a5015e46d41c4860b21e6081c024824300320192013c01f003602a403c885d0cbe0224003800d00f245943f7877b0c7a52841e3822d2322043c24182cf0fe61b9c3f4901900de434c5b8809b055e011406980c30f6649e40358026808b001c34d80030a1e10bc17c818b269e04a200dc00d008a034c026801500221384340800f003e001c11780790d1e18f48b284850fde1dec25384a9078e043c232822d00a6263c02a801b22821f1c0674053800e01e400c8bcb04fa026c060821c809b01ec03c804501a6025428c85c70166013403c8383003d011633284f1092200540be93f128fa0df404d807b00f245f43f48f7d0fde1d3406e846d012e024c03a80530c1601241af4043887a45f423687e900863d245d480d90712024a021c7e91e921ce406c8045015a2174049400d801a001c021407f80f2066c09d81e5003901ce0198078807b001c1bf811d03a100be01980a08043279c0109003119a16143fd8a2b15762a52010c6550bb643ec46691968023001c00880e50cca00bc01e84d707da01cc0428021174602e411680d6807b00bc01e807383e2005201ec007005e228c10e866528de491c116801101ca02145d180d6805f03942b380b10043001c12283ed002208040764011804200bca178435275a46a4a068011025e249c0478208805f0084040802f013600f40b3815b00e600243438f1109b501ce00380a7036608e201ec021005e026c00381910cca06bc122821d000201cc22e8099100e09c40ff82030fa2015c063809e805f10f405880bd0acd008603f8081005e026c01e80e703de0082073c02f007a02c42b3403d802a51f430f862701f500be003803d00fe039c0178191010202d40f98244805f001c0d78243045a09741e982831a620934129811b005d039e0038191035e08ec10e80010c3a097201ec00700fe02040d781ef047600f412e40bd810201fc0f78014804301e406980bd217e3d1401040e5886a045a071d47d002902de00382bb069e418c08e837f03a23e8c3f093a880fb033c03e407787c208f202cc205016e01da006c059001a1cd2015c38b0712014c28e8086804b009401540dd804a1e4a06cc0250255035e01280ea80c7009403140d5804a4e8a069c02513d9034601281f4819f00940e540cb804a05ba01cc0250071006601280188193009408040b7804a02da063c02511010316012897a818700947ff40bd804a254205dc025162d02ce0128a5c815f009454940ad804a2b92054c02513c502960128a28812f009452c4095804a272a049c025150d023e012839c811700941cf4087804a298203ec025146101e601280a480ef009407a4075804a2882038c025142101be0128aa080cb009458e4061804a27d202ac025165501360128a8e808b009456c4021804a2c0200fc02513ad0036012801f001a002c7eb802100a9003600f800d000e13ac00784ed016202d41008044803f016400f800f10a5007e003801502fa007a010c015000e00840be804d003f007c067404d800e09048d44021801a00847c1807900fa001c00780b101660584022cb5b01a9008602c8015004213ac00787e1067201148318259214900860068021004a3f5c333800d000e018403f816b02be059476686af004a001c0568fd705fe016471c804d0752291c0a08281015d018612080b109de064420e844a80b303bc006c015004a016400394f5027e00340308f390d163f5c18086650fa6030c11b4061a9ea001c0f8813f00b201840aa87e080c300944b5400d92d200342fe4059800e05f4120850880af00941cd4055804a034a028c3c7079a479c04d404b8902) (ReplayFast.packedGroup 5 0x24005802f000200e454085dd017e1fec01990168003001c0058009005e282c00181af045e2694008809b085600cc00080cd00410046004803320d9002e0038015001a000c0048491004e4fc4a3e809b22fa1fa47a4846d1412290401a81190665001601780088007002c002809b001245f43f48f490006147c019901e8007002c004802f00062762005c0050136000c004800b0266008c01987428017001404d80030012004400589ce802300240018197000a02c404d84e308da004406f80371e590046004800b80660a22002c0050012054c0058015002e000c8fd8009014206544e7904322ca00443f440178006002c8fd8009042a405c3fe879b0372195c00b8f81139e52040094017800e0f8411e821880233d248d380168017001c0c880b527ca10ac0d78001048a033434340058016000e027807b000a000c8be87e91e9200244e68827209900160938003801a000c0028f210136004400d80190156005200cc00d000600140148f210136004400d800908da006407180428037002428f86570c7a16f4020915102220abc1c3879b0246498a00cc007005200240068f2101360044236851f0006125c24c801b0b0e092400c80430c82007a008c00d000610f4008801b004a18f400f89da804b0034008846d008e0612008c00701460034002866700060094008822c804b276c012846d01c60612012c025001246543f480151e923df4a568016804b028c00491bb0259007e1e6804a8033001c24b8029001a000c00480f3004a08f48b287e91e9240bc4d28b19107228ca008c69b03ae11148b183dd003636e2002c007001a000c00c84970022007c00a91e7000a026c00380450022006424b8029001a000c00480f3005608f42368a5f007d011e00180372461011611380188023001c00c86270c3e00a400680030d3608b400d81d514ce1934729824d0021006600a800700f6011c022818f00520024a3e94a5038a026c00c87390ff61b943e5846d0085011e004807b124e51f4a52861708da026a01fc019007e010a022c0290012055c00a947d294a026c015846d00861f2c3f48f49209a2b741648a528087066c0c28a8902c500ae004846d0c2d00a6003800d00061a6c02387190052035409c88168053011c071869b008e1c6400480290a42147c107805b297500a6003869b008e1c6432580290cc608a429f804521dd00a634d80470e32226c015809b0c9600243488a5f008619042dd83cd0092081c014853f055e03ec270846d26fa120c070402981360f3434d8719001a000c314867524720be42928c29035a06dc0d081590a161cf409280fd00523d040368deb1826)) (q (ReplayFast.packedGroup 4 0x600a800f00060004018800b000e002400289cf22ca1fa47a4944514a900160028006801f000c00080310016001c004802f0195002e000864b00060d3c19b88790021001e00380010c96000c005822f001e0d3c15d887905ea3664831808b1409003e005800d80020034001823f001e005444d837f0cca34c4244868127b62dfc0a3400f800e226c05a82390d0e0912005c001000619940a480010006002c9d4800f002313b4275803d06960212005c12700b20024000807f001651143fd87a10119002e00480df0216004c7bd864111360242000c00900220e2c008800b0002076c0e380090a36049c01686c08023001c000800b02760024008800100e5004628d815d029604f4001857f0f4e01fc11789a5003a1954360864522b603e4033400b80020054001800d09e2124401393f128fa016404d820d0416002c23681628017002c3fe87fb10061d4c3ad86e921ae0d74134846d000612bc004810b00761964111400b800e0024a229003021604141a080830451000600a800d00060024000800b0922009c9f8947d01362354236898680170004004838b0d7a002c0088a1d0a42511405f87fa8023001c00486bd000608bc51686550bb6524c4e7400b800e002400086bd0716000c41d80db0ff6400c005822f13cd002e35e89c28003) (ReplayFast.packedGroup 0 0x1ec000800b0019))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28599 : (runProg 6 (evenMask 217) (s28599,get4 s28599 0) p28599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h30 h32 h40 h46 h48 h64 h78 h86 h87 h96 h104 h106 h111 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28599 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z5312 u23 23) u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,Z6418,Z1817,Z1817⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7431 u111 111),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u68 Z172 68),Z4512,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1113 86),Z5534,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2083,(R (R Z6692 u46 46) u111 111),Z2083,Z2083⟩,⟨(R u124 Z3097 124),(R Z7640 u111 111),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4951 u15 15),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1343,(R Z5760 u106 106),Z1343,Z1343⟩,⟨Z2330,Z6934,Z2330,Z2330⟩,⟨Z3378,(R Z7779 u111 111),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5207 u23 23) u87 87),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u86 Z1544 86),(R Z6154 u46 46),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u53 Z2722 53),(R Z7165 u116 116),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4212 u23 23) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z908 86),Z5372,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1871,Z6498,Z1871,Z1871⟩,⟨(R u121 Z2934 121),(R Z7458 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z225,(R Z4585 u106 106),Z225,Z225⟩,⟨Z1182,Z5576,Z1182,Z1182⟩,⟨Z2151,(R Z6745 u111 111),Z2151,Z2151⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7671 u116 116),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4977 u15 15),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1373,Z5816,Z1373,Z1373⟩,⟨(R u48 Z2409 48),(R Z6991 u64 64),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3425,(R Z7826 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z5227 u23 23) u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z6222 u111 111),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u117 Z2743 117),(R Z7234 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4268,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,Z5420,Z970,Z970⟩,⟨(R Z1949 u46 46),(R (R Z6554 u30 30) u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2954 57),(R Z7502 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z322,Z4680,Z322,Z322⟩,⟨(R u121 Z1271 121),Z5682,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,(R Z6805 u64 64),Z2210,Z2210⟩,⟨(R Z3235 u64 64),(R Z7714 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z545,(R Z5011 u15 15),Z545,Z545⟩,⟨(R u32 Z1395 32),(R Z5989 u30 30),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7034 u111 111) u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3500⟩,⟨⟨(R u78 Z700 78),(R (R Z5259 u23 23) u87 87),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u65 Z1700 65),Z6308,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2781 117),(R Z7286 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3793⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4375,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1013 68),Z5480,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6618 u111 111),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7568 u30 30),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4925 u15 15) u23 23) u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1317,Z5721,Z1317,Z1317⟩,⟨Z2242,(R Z6860 u111 111),Z2242,Z2242⟩,⟨Z3323,(R Z7749 u30 30),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z583 68),(R Z5043 u15 15),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1472 u30 30),(R Z6062 u30 30),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2623,Z7107,Z2623,Z2623⟩,Z3595⟩,⟨⟨(R Z754 u111 111),(R (R Z5283 u23 23) u87 87),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1765,(R Z6344 u116 116),Z1765,Z1765⟩,⟨(R u117 Z2834 117),(R (R Z7393 u46 46) u116 116),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4088 u15 15),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z873,Z5329,Z873,Z873⟩,⟨(R u4 Z1827 4),(R Z6438 u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2918 57),(R Z7440 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z176 1),Z4524,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1117 86),(R Z5543 u106 106),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u57 Z2093 57),(R (R Z6700 u46 46) u64 64),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u124 (R Z3102 u116 116) 124),(R Z7645 u30 30),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4956 u15 15) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1349,(R Z5778 u106 106),Z1349,Z1349⟩,⟨(R Z2345 u111 111),(R Z6942 u46 46),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3385,(R (R Z7793 u46 46) u64 64),Z3385,Z3385⟩⟩,⟨⟨Z637,(R (R (R Z5212 u23 23) u87 87) u106 106),Z637,Z637⟩,⟨(R u32 Z1554 32),(R Z6162 u116 116),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u53 Z2728 53),(R (R Z7172 u64 64) u116 116),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4221 u23 23) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u23 23),Z5389,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u53 Z1891 53),(R Z6524 u111 111),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 Z2938 121),(R Z7466 u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4592,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1221 86),Z5654,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2159 u46 46),(R Z6761 u111 111),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z7682 u46 46) u111 111),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z517,(R Z4994 u15 15),Z517,Z517⟩,⟨Z1378,Z5837,Z1378,Z1378⟩,⟨Z2418,(R Z7006 u111 111),Z2418,Z2418⟩,⟨Z3443,(R (R Z7831 u64 64) u111 111),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z5233 u23 23) u87 87),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1623 32),Z6236,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2748 117),(R Z7248 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4310,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),Z5443,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1972 u104 104),(R (R Z6560 u30 30) u111 111),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7518 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z332 u87 87),Z4696,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u121 Z1279 121),Z5697,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z6824,Z2219,Z2219⟩,⟨(R Z3258 u111 111),(R (R Z7729 u46 46) u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5016 u15 15) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1418 u60 60),Z5998,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2576,Z7042,Z2576,Z2576⟩,Z3506⟩,⟨⟨(R u78 Z704 78),(R (R Z5266 u23 23) u87 87),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1718,Z6314,Z1718,Z1718⟩,⟨(R u117 Z2785 117),Z7295,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4415,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1043 53),Z5502,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6634,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u121 Z3036 121),(R Z7586 u116 116),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4929 u15 15) u23 23) u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1326,Z5727,Z1326,Z1326⟩,⟨(R Z2266 u60 60),(R (R Z6878 u46 46) u111 111),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3339,(R (R Z7759 u30 30) u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z590 68),(R Z5049 u15 15),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1495,(R Z6088 u46 46),Z1495,Z1495⟩,⟨Z2659,(R Z7115 u111 111),Z2659,Z2659⟩,Z3615⟩,⟨⟨Z758,(R (R Z5288 u23 23) u87 87),Z758,Z758⟩,⟨Z1789,Z6358,Z1789,Z1789⟩,⟨(R u117 Z2846 117),Z7403,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4108 u15 15),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z888,Z5339,Z888,Z888⟩,⟨(R u4 Z1834 4),(R Z6454 u30 30),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2926 57),(R Z7444 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4549,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1121 86),Z5555,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u121 Z2121 121),(R (R Z6708 u64 64) u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7650 u30 30) u116 116),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z450,(R Z4964 u15 15),Z450,Z450⟩,⟨Z1362,(R Z5788 u106 106),Z1362,Z1362⟩,⟨(R u78 Z2384 78),(R Z6968 u111 111),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3412,(R Z7800 u111 111),Z3412,Z3412⟩⟩,⟨⟨Z641,(R (R Z5217 u23 23) u87 87),Z641,Z641⟩,⟨Z1591,Z6178,Z1591,Z1591⟩,⟨(R u53 Z2735 53),Z7197,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3707⟩⟩,⟨⟨⟨Z35,(R (R Z4233 u23 23) u87 87),Z35,Z35⟩,⟨(R Z943 u23 23),Z5396,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u117 Z1907 117),(R Z6537 u30 30),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2942 121),(R Z7482 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4616,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u57 Z1239 57),Z5659,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2190,Z6779,Z2190,Z2190⟩,⟨Z3205,(R (R Z7693 u30 30) u46 46),Z3205,Z3205⟩⟩,⟨⟨Z531,(R Z5000 u15 15),Z531,Z531⟩,⟨Z1387,Z5868,Z1387,Z1387⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z7015 u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3477,(R (R Z7845 u46 46) u64 64),Z3477,Z3477⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z5249 u23 23) u87 87),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z6278 u46 46),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u117 Z2752 117),(R (R Z7254 u30 30) u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4340,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),Z5453,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1976 u104 104),(R (R Z6567 u30 30) u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2981 121),(R (R Z7530 u30 30) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4716,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1296,Z5707,Z1296,Z1296⟩,⟨Z2230,(R Z6829 u30 30),Z2230,Z2230⟩,⟨(R Z3263 u111 111),(R Z7734 u30 30),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u4 Z561 4),(R Z5021 u15 15),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u124 Z1429 124),(R Z6016 u46 46),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2607 u116 116),Z7070,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3574⟩,⟨⟨Z736,(R (R (R Z5271 u23 23) u87 87) u106 106),Z736,Z736⟩,⟨Z1736,Z6324,Z1736,Z1736⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7319 u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4476 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),Z5521,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z6644 u111 111),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u121 Z3040 121),(R Z7615 u111 111),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4935 u15 15) u23 23) u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1331,Z5741,Z1331,Z1331⟩,⟨Z2295,(R (R Z6883 u64 64) u116 116),Z2295,Z2295⟩,⟨Z3353,(R (R (R Z7764 u30 30) u46 46) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z619,(R (R Z5193 u23 23) u87 87),Z619,Z619⟩,⟨Z1499,Z6110,Z1499,Z1499⟩,⟨Z2665,(R Z7127 u64 64),Z2665,Z2665⟩,Z3627⟩,⟨⟨(R u78 Z786 78),(R (R Z5299 u23 23) u87 87),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1802,Z6374,Z1802,Z1802⟩,⟨(R Z2881 u64 64),Z7416,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4200 u23 23) u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z897 86),Z5361,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1848 68),(R Z6478 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2930 121),(R (R Z7451 u30 30) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4566 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1125 86),Z5564,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u121 Z2128 121),Z6734,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7660,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z464,(R (R Z4969 u15 15) u106 106),Z464,Z464⟩,⟨Z1368,Z5802,Z1368,Z1368⟩,⟨(R u48 Z2403 48),(R Z6981 u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3418,(R (R Z7814 u46 46) u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5223 u23 23) u87 87),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1600 u87 87) u96 96),Z6202,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u117 Z2739 117),(R Z7212 u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4246 u23 23) u87 87),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z966 u87 87),Z5413,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1914 117),(R Z6549 u30 30),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2946,(R (R Z7487 u64 64) u111 111),Z2946,Z2946⟩⟩,⟨⟨(R Z303 u15 15),Z4636,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1248 57),(R Z5671 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z6788,Z2198,Z2198⟩,⟨Z3211,(R Z7701 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z540,(R Z5004 u15 15),Z540,Z540⟩,⟨Z1391,Z5958,Z1391,Z1391⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7030 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3491,(R (R (R Z7850 u46 46) u64 64) u111 111),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5254 u23 23) u87 87),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1689 65),Z6294,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2758 53),(R Z7269 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4364,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z1002 68),Z5463,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u40 Z1986 40),(R Z6598 u64 64),(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u57 Z3012 57),(R (R Z7562 u46 46) u116 116),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),Z4732,(R u40 (R u4 Z347 4) 40),(R u40 (R u4 Z347 4) 40)⟩,⟨(R Z1311 u30 30),(R Z5716 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2238 u111 111),(R (R Z6845 u30 30) u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3314 u96 96) u112 112),(R (R Z7739 u30 30) u116 116),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u68 Z574 68),(R Z5031 u15 15),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1441 u96 96),(R Z6026 u64 64),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2613,(R Z7079 u111 111),Z2613,Z2613⟩,Z3589⟩,⟨⟨Z743,(R (R Z5277 u23 23) u87 87),Z743,Z743⟩,⟨Z1761,(R Z6336 u46 46),Z1761,Z1761⟩,⟨(R u53 Z2809 53),(R (R Z7360 u30 30) u116 116),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4500,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1105 86),Z5530,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z6678 u111 111),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u124 Z3088 124),(R (R Z7629 u46 46) u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4944 u15 15),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1338,Z5748,Z1338,Z1338⟩,⟨(R Z2319 u46 46),Z6904,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3372,(R (R (R Z7768 u30 30) u64 64) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z627 78),(R (R (R Z5198 u23 23) u87 87) u106 106),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z6129 u30 30),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R Z2690 u60 60),(R (R Z7136 u30 30) u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3639⟩,⟨⟨Z833,(R (R Z5305 u23 23) u87 87),Z833,Z833⟩,⟨Z1813,(R Z6398 u64 64),Z1813,Z1813⟩,⟨(R Z2907 u116 116),(R Z7424 u30 30),(R Z2907 u116 116),(R Z2907 u116 116)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z5325,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,Z6422,Z1818,Z1818⟩,⟨(R u57 Z2914 57),(R Z7432 u116 116),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4516 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1114 86),Z5538,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u57 Z2086 57),(R (R Z6694 u46 46) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R Z3099 u116 116) 124),(R Z7641 u116 116),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4952 u15 15),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1344,(R Z5764 u106 106),Z1344,Z1344⟩,⟨Z2339,Z6935,Z2339,Z2339⟩,⟨Z3380,(R Z7787 u46 46),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5208 u23 23) u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u78 Z1545 78),(R Z6156 u46 46),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u53 Z2724 53),(R (R Z7169 u46 46) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4214 u23 23) u87 87) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z914,(R Z5380 u106 106),Z914,Z914⟩,⟨(R u53 Z1879 53),Z6502,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2935 121),(R Z7459 u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z228,(R Z4586 u106 106),Z228,Z228⟩,⟨(R u32 Z1200 32),Z5582,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2152,(R Z6747 u64 64),Z2152,Z2152⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7672 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z493,(R Z4978 u15 15),Z493,Z493⟩,⟨Z1374,Z5823,Z1374,Z1374⟩,⟨Z2412,(R (R Z6998 u30 30) u111 111),Z2412,Z2412⟩,⟨Z3427,(R (R Z7827 u46 46) u111 111),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z5229 u23 23) u87 87),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1611 32),(R Z6224 u111 111),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2744 117),(R Z7235 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3737⟩⟩,⟨⟨⟨Z88,Z4291,Z88,Z88⟩,⟨(R u4 Z973 4),Z5427,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1955,(R (R Z6556 u30 30) u46 46),Z1955,Z1955⟩,⟨(R u57 Z2955 57),Z7507,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z328 u87 87),Z4690,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u121 Z1274 121),Z5683,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2211,Z6806,Z2211,Z2211⟩,⟨Z3237,(R Z7715 u111 111),Z3237,Z3237⟩⟩,⟨⟨Z546,(R (R Z5012 u15 15) u106 106),Z546,Z546⟩,⟨Z1396,(R Z5990 u30 30),Z1396,Z1396⟩,⟨Z2560,(R (R Z7035 u64 64) u111 111),Z2560,Z2560⟩,Z3501⟩,⟨⟨(R u78 Z701 78),(R (R Z5260 u23 23) u87 87),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u65 Z1703 65),(R Z6309 u30 30),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2782 117),(R (R Z7289 u46 46) u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4402,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1018 u116 116),Z5484,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6620 u111 111),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7574 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4926 u15 15) u23 23) u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1319,Z5723,Z1319,Z1319⟩,⟨(R u48 Z2243 48),(R Z6862 u64 64),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3327,(R (R Z7750 u30 30) u46 46),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z586 68),(R Z5045 u15 15),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1474,(R Z6064 u30 30),Z1474,Z1474⟩,⟨Z2634,(R Z7108 u30 30),Z2634,Z2634⟩,Z3596⟩,⟨⟨(R Z755 u111 111),(R (R Z5284 u23 23) u87 87),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1782,(R Z6346 u64 64),Z1782,Z1782⟩,⟨(R u117 Z2835 117),(R (R Z7394 u46 46) u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4089 u15 15),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z879,Z5332,Z879,Z879⟩,⟨(R u4 Z1828 4),(R Z6440 u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2920 57),(R Z7441 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z180 1),Z4536,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1118 86),(R Z5547 u106 106),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u57 Z2095 57),(R (R Z6702 u111 111) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R Z3103 u116 116) 124),(R Z7647 u30 30),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4958 u15 15),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1351,(R Z5782 u106 106),Z1351,Z1351⟩,⟨Z2346,(R Z6945 u64 64),Z2346,Z2346⟩,⟨Z3386,(R (R Z7795 u64 64) u111 111),Z3386,Z3386⟩⟩,⟨⟨Z638,(R (R Z5213 u23 23) u87 87),Z638,Z638⟩,⟨(R u32 Z1557 32),(R Z6166 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u53 Z2729 53),Z7176,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4222 u23 23) u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u23 23),Z5391,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u117 Z1900 117),(R Z6526 u116 116),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2939 121),(R Z7467 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4600,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1224 86),Z5655,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2161 u46 46),(R Z6763 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3199,(R (R Z7683 u46 46) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R Z518 u15 15),(R Z4996 u15 15),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1379,Z5856,Z1379,Z1379⟩,⟨(R u48 (R u40 Z2459 40) 48),(R Z7008 u64 64),(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,⟨Z3445,(R (R Z7832 u64 64) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5234 u23 23) u87 87),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z6253 u30 30),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u117 Z2749 117),(R Z7250 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4324,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),Z5446,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1973 u104 104),(R (R Z6561 u30 30) u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7520 u116 116),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z333 u87 87),Z4705,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u121 Z1280 121),Z5701,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,(R Z6825 u46 46),Z2223,Z2223⟩,⟨Z3259,(R (R Z7730 u111 111) u116 116),Z3259,Z3259⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5017 u15 15) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1422,Z6002,Z1422,Z1422⟩,⟨Z2581,Z7044,Z2581,Z2581⟩,Z3550⟩,⟨⟨Z732,(R (R Z5267 u23 23) u87 87),Z732,Z732⟩,⟨Z1720,Z6318,Z1720,Z1720⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7302,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4417,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5504,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z2029 u111 111),(R Z6638 u46 46),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z3037 121),(R Z7588 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4931 u15 15) u23 23) u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1328,Z5728,Z1328,Z1328⟩,⟨(R u124 Z2276 124),(R (R Z6879 u46 46) u116 116),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3341,(R (R Z7760 u30 30) u111 111),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z592 68),(R Z5052 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1496,(R Z6092 u111 111),Z1496,Z1496⟩,⟨(R Z2660 u116 116),Z7119,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3619⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R (R Z5290 u23 23) u87 87),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1790,(R Z6361 u30 30),Z1790,Z1790⟩,⟨(R Z2857 u87 87),(R Z7407 u46 46),(R Z2857 u87 87),(R Z2857 u87 87)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4190 u23 23) u87 87),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z890 u22 22),Z5357,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u40 (R u4 Z1836 4) 40),(R Z6455 u30 30),(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u57 Z2927 57),(R Z7448 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4552,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1122 86),Z5558,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u121 Z2123 121),(R (R Z6710 u64 64) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7651 u30 30) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z456,(R Z4965 u15 15),Z456,Z456⟩,⟨Z1363,Z5792,Z1363,Z1363⟩,⟨(R u78 Z2394 78),(R Z6970 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3413,(R Z7809 u111 111),Z3413,Z3413⟩⟩,⟨⟨Z644,(R (R Z5218 u23 23) u87 87),Z644,Z644⟩,⟨Z1592,Z6190,Z1592,Z1592⟩,⟨(R u53 Z2736 53),(R Z7198 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4234 u23 23) u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z945,Z5403,Z945,Z945⟩,⟨(R u117 Z1909 117),(R Z6538 u30 30),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2943 121),(R (R Z7483 u46 46) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z269 78),Z4620,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1242 57),Z5662,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z6781,Z2194,Z2194⟩,⟨Z3206,(R (R Z7694 u30 30) u111 111),Z3206,Z3206⟩⟩,⟨⟨Z532,(R Z5001 u15 15),Z532,Z532⟩,⟨Z1388,Z5871,Z1388,Z1388⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7018 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3483,(R (R Z7846 u111 111) u116 116),Z3483,Z3483⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z5250 u23 23) u87 87),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1659,(R Z6280 u46 46),Z1659,Z1659⟩,⟨Z2753,(R (R Z7256 u30 30) u64 64),Z2753,Z2753⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4346,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),Z5455,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1977,(R (R Z6568 u30 30) u64 64),Z1977,Z1977⟩,⟨Z2999,(R Z7535 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),Z4718,(R u40 (R u4 Z341 4) 40),(R u40 (R u4 Z341 4) 40)⟩,⟨Z1302,(R Z5708 u106 106),Z1302,Z1302⟩,⟨Z2235,Z6830,Z2235,Z2235⟩,⟨(R u124 Z3291 124),(R Z7736 u30 30),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u4 Z563 4),(R Z5025 u15 15),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 Z1430 124),(R Z6018 u111 111),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2608 u116 116),Z7071,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3575⟩,⟨⟨Z737,(R (R (R Z5273 u23 23) u87 87) u106 106),Z737,Z737⟩,⟨Z1744,Z6330,Z1744,Z1744⟩,⟨Z2806,Z7332,Z2806,Z2806⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4480,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R Z5522 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u40 Z2036 40),(R Z6646 u116 116),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u121 Z3041 121),(R Z7617 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4936 u15 15) u23 23) u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1335,Z5742,Z1335,Z1335⟩,⟨Z2308,(R Z6898 u111 111),Z2308,Z2308⟩,⟨Z3355,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3355,Z3355⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5194 u23 23) u87 87),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u86 Z1531 86),Z6112,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2667,(R Z7128 u30 30),Z2667,Z2667⟩,Z3632⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5301 u23 23) u87 87),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1803,Z6382,Z1803,Z1803⟩,⟨Z2894,(R Z7420 u111 111),Z2894,Z2894⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4206 u23 23) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z899,Z5362,Z899,Z899⟩,⟨(R u68 Z1853 68),(R Z6490 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2931 121),(R (R Z7452 u30 30) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4567 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1126 86),Z5565,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2131 u106 106),Z6736,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7665 u116 116),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4970 u15 15),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1369,Z5805,Z1369,Z1369⟩,⟨(R u48 Z2404 48),(R Z6982 u30 30),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3420,(R (R Z7816 u64 64) u111 111),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z5224 u23 23) u87 87),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1601 u87 87) u96 96),Z6206,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u117 Z2740 117),Z7220,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4250 u23 23) u87 87),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z967,Z5414,Z967,Z967⟩,⟨(R u117 Z1917 117),(R Z6550 u30 30),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2951 57),(R (R Z7488 u64 64) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z4644,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u121 Z1265 121),Z5676,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2206,(R Z6789 u46 46),Z2206,Z2206⟩,⟨(R Z3232 u64 64),(R Z7702 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z541,(R Z5007 u15 15),Z541,Z541⟩,⟨Z1392,Z5962,Z1392,Z1392⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7031 u46 46) u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3493,(R (R (R Z7851 u46 46) u64 64) u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z5256 u23 23) u87 87),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u65 Z1692 65),Z6298,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2759 53),(R Z7274 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4366,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),(R Z5469 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1995,Z6602,Z1995,Z1995⟩,⟨(R u57 Z3013 57),(R (R Z7563 u46 46) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4921 u15 15) u23 23) u87 87),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1313 u30 30),Z5717,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2239,(R (R Z6846 u30 30) u116 116),Z2239,Z2239⟩,⟨Z3317,(R (R Z7740 u30 30) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z577 68),(R Z5032 u15 15),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1447,Z6042,Z1447,Z1447⟩,⟨Z2618,(R Z7080 u116 116),Z2618,Z2618⟩,Z3591⟩,⟨⟨Z745,(R (R Z5279 u23 23) u87 87),Z745,Z745⟩,⟨(R Z1762 u106 106),(R Z6338 u111 111),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2817 53),(R (R Z7361 u30 30) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4508,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1107 86),Z5531,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z6680 u111 111),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u124 Z3090 124),(R (R Z7631 u64 64) u111 111),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4947 u15 15),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1339,Z5749,Z1339,Z1339⟩,⟨(R Z2320 u46 46),(R Z6907 u30 30),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3373,(R Z7772 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z5202 u23 23) u87 87),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u86 Z1535 86),(R Z6130 u30 30),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2691 u60 60),(R Z7141 u46 46),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3641⟩,⟨⟨(R u65 Z840 65),(R (R Z5306 u23 23) u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z6406,Z1814,Z1814⟩,⟨(R (R Z2908 u104 104) u116 116),Z7427,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4054 u15 15) u23 23) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z859,Z5326,Z859,Z859⟩,⟨(R u4 Z1822 4),Z6430,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2916 57),(R Z7433 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z174 68),Z4520,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1115 86),Z5540,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u57 Z2089 57),(R (R Z6696 u46 46) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z7643 u30 30),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4954 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1346,(R Z5766 u106 106),Z1346,Z1346⟩,⟨(R Z2342 u111 111),Z6937,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3382,(R Z7788 u111 111),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z5210 u23 23) u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z6158 u111 111),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u53 Z2725 53),(R (R Z7170 u111 111) u116 116),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4218 u23 23) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R Z5381 u106 106),Z917,Z917⟩,⟨(R u53 Z1885 53),(R Z6518 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2936 121),(R Z7460 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4587 u106 106),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u32 Z1202 32),Z5583,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2156,Z6752,Z2156,Z2156⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7678 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4991 u15 15),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1375,Z5833,Z1375,Z1375⟩,⟨Z2413,(R (R Z7000 u30 30) u64 64),Z2413,Z2413⟩,⟨Z3430,(R (R Z7829 u46 46) u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z5230 u23 23) u87 87),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1612 32),(R Z6226 u116 116),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2745 117),(R Z7244 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4292,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z976 4),Z5429,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1968,(R (R Z6557 u30 30) u111 111),Z1968,Z1968⟩,⟨(R u57 Z2956 57),(R Z7508 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z329,Z4691,Z329,Z329⟩,⟨(R u121 Z1276 121),Z5685,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,Z6818,Z2212,Z2212⟩,⟨Z3244,(R (R Z7727 u46 46) u111 111),Z3244,Z3244⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5013 u15 15) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1405 32),(R Z5992 u30 30),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2572,(R (R Z7036 u64 64) u116 116),Z2572,Z2572⟩,Z3503⟩,⟨⟨(R u78 Z702 78),(R (R Z5263 u23 23) u87 87),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1706,(R Z6310 u30 30),Z1706,Z1706⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7290 u111 111) u116 116),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3795⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4406,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1023,Z5487,Z1023,Z1023⟩,⟨(R Z2026 u104 104),(R Z6622 u116 116),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7576 u116 116),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R (R Z4927 u15 15) u23 23) u87 87) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1322,Z5724,Z1322,Z1322⟩,⟨(R u48 Z2249 48),(R Z6874 u46 46),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3331,(R (R Z7751 u30 30) u111 111),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z587 68),(R Z5046 u15 15),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1476,Z6070,Z1476,Z1476⟩,⟨Z2639,Z7109,Z2639,Z2639⟩,Z3613⟩,⟨⟨(R Z756 u111 111),(R (R Z5286 u23 23) u87 87),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1787,(R Z6348 u64 64),Z1787,Z1787⟩,⟨(R u117 Z2843 117),(R (R Z7396 u64 64) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4091 u15 15),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z885 u22 22),Z5336,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u40 (R u4 Z1831 4) 40),(R Z6442 u116 116),(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u57 Z2921 57),(R Z7442 u116 116),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z181 1),Z4540,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u86 Z1119 86),(R Z5549 u106 106),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u57 Z2100 57),(R (R Z6704 u111 111) u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 (R Z3104 u116 116) 124),(R (R Z7648 u30 30) u46 46),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨Z436,(R Z4961 u15 15),Z436,Z436⟩,⟨Z1358,(R Z5784 u106 106),Z1358,Z1358⟩,⟨(R Z2347 u111 111),(R Z6958 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3388,(R (R Z7796 u64 64) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z639,(R (R Z5214 u23 23) u87 87),Z639,Z639⟩,⟨(R u32 Z1560 32),Z6174,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u53 Z2731 53),Z7190,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4224 u23 23) u87 87),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z941,Z5392,Z941,Z941⟩,⟨(R u117 Z1903 117),(R Z6533 u30 30),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2940 121),(R Z7472 u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4604,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5657,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R Z2162 u46 46),(R Z6776 u111 111),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3200,(R (R Z7684 u46 46) u64 64),Z3200,Z3200⟩⟩,⟨⟨Z523,(R Z4997 u15 15),Z523,Z523⟩,⟨Z1381,Z5858,Z1381,Z1381⟩,⟨(R u48 (R u40 Z2463 40) 48),Z7009,(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,⟨Z3446,(R (R Z7843 u46 46) u111 111),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z5247 u23 23) u87 87),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z6254 u30 30),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u117 Z2750 117),(R Z7252 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4328,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),Z5448,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1974 u104 104),(R (R Z6562 u30 30) u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2977 121),(R Z7522 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z334,Z4706,Z334,Z334⟩,⟨Z1282,Z5703,Z1282,Z1282⟩,⟨Z2224,(R Z6826 u111 111),Z2224,Z2224⟩,⟨(R Z3260 u111 111),(R (R Z7731 u64 64) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z5019 u15 15) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1423,Z6010,Z1423,Z1423⟩,⟨Z2582,Z7048,Z2582,Z2582⟩,Z3566⟩,⟨⟨Z733,(R (R (R Z5268 u23 23) u87 87) u106 106),Z733,Z733⟩,⟨Z1729,Z6320,Z1729,Z1729⟩,⟨(R u117 Z2787 117),(R Z7304 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4419,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5505,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z6640 u46 46),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u121 Z3038 121),(R (R Z7595 u30 30) u116 116),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z384 u104 104),(R (R (R Z4932 u15 15) u23 23) u87 87),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1329,Z5730,Z1329,Z1329⟩,⟨(R u124 Z2278 124),(R (R Z6880 u46 46) u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3351,(R (R Z7762 u30 30) u64 64),Z3351,Z3351⟩⟩,⟨⟨Z599,(R Z5053 u15 15),Z599,Z599⟩,⟨Z1497,(R Z6098 u64 64),Z1497,Z1497⟩,⟨(R Z2661 u116 116),(R Z7124 u46 46),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3620⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R (R Z5291 u23 23) u87 87),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1796,(R Z6362 u30 30),Z1796,Z1796⟩,⟨Z2859,(R Z7408 u111 111),Z2859,Z2859⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4194 u23 23) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z891 86),Z5358,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u40 (R u4 Z1837 4) 40),(R Z6456 u30 30),(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u57 Z2928 57),(R (R Z7449 u30 30) u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4556 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u86 Z1123 86),Z5560,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u121 Z2125 121),Z6716,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7656 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4967 u15 15),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1364,Z5794,Z1364,Z1364⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6972 u30 30),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3415,(R Z7810 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z651,(R (R Z5220 u23 23) u87 87),Z651,Z651⟩,⟨Z1595,(R Z6193 u30 30),Z1595,Z1595⟩,⟨(R u117 Z2737 117),(R Z7199 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4238 u23 23) u87 87),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z958,Z5406,Z958,Z958⟩,⟨(R u117 Z1911 117),(R Z6541 u30 30),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2944 121),(R (R Z7484 u46 46) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4628,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u57 Z1244 57),(R Z5666 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2195,Z6782,Z2195,Z2195⟩,⟨Z3208,(R (R Z7695 u30 30) u116 116),Z3208,Z3208⟩⟩,⟨⟨Z535,(R (R Z5002 u15 15) u106 106),Z535,Z535⟩,⟨Z1389,(R Z5914 u30 30),Z1389,Z1389⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7021 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3488,(R (R Z7847 u64 64) u111 111),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z5252 u23 23) u87 87),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u1 Z1663 1),(R Z6284 u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2754 53),(R Z7262 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4350,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z990 4),Z5456,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u40 Z1982 40),Z6570,(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u57 Z3010 57),(R Z7545 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4720,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1304,(R Z5713 u106 106),Z1304,Z1304⟩,⟨(R Z2236 u111 111),(R Z6836 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 Z3295 124),(R (R Z7737 u30 30) u46 46),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u4 Z564 4),(R Z5028 u15 15),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u124 Z1435 124),(R Z6020 u111 111),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2610 u116 116),Z7077,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3586⟩,⟨⟨Z739,(R (R (R Z5275 u23 23) u87 87) u106 106),Z739,Z739⟩,⟨Z1750,Z6332,Z1750,Z1750⟩,⟨(R u53 Z2807 53),(R Z7333 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4484,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1103 86),Z5524,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z6674 u46 46),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u124 Z3084 124),(R Z7625 u116 116),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4941 u15 15),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1336,Z5743,Z1336,Z1336⟩,⟨(R Z2316 u46 46),(R Z6900 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3357,(R (R (R Z7766 u30 30) u111 111) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5196 u23 23) u87 87),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u78 Z1532 78),Z6114,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2672,(R (R Z7133 u30 30) u46 46),Z2672,Z2672⟩,Z3633⟩,⟨⟨Z811,(R (R Z5302 u23 23) u87 87),Z811,Z811⟩,⟨Z1805,(R Z6386 u46 46),Z1805,Z1805⟩,⟨Z2900,(R Z7422 u64 64),Z2900,Z2900⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4210 u23 23) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z901 86),Z5365,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1859 68),(R Z6493 u30 30),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2932 121),Z7456,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4576 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1127 86),Z5573,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2140,(R Z6738 u30 30),Z2140,Z2140⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7668,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4971 u15 15),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1370,Z5806,Z1370,Z1370⟩,⟨(R u48 Z2406 48),(R Z6988 u46 46),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3422,(R (R Z7817 u64 64) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z682 78),(R (R (R Z5225 u23 23) u87 87) u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1602 u96 96),Z6214,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u117 Z2741 117),(R Z7224 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4252 u23 23) u87 87),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z968 u87 87),Z5417,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1924,(R Z6552 u30 30),Z1924,Z1924⟩,⟨(R u57 Z2952 57),(R Z7499 u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z309,Z4648,Z309,Z309⟩,⟨(R u121 Z1268 121),Z5679,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,(R Z6792 u64 64),Z2207,Z2207⟩,⟨(R Z3233 u64 64),(R Z7703 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z543,(R Z5008 u15 15),Z543,Z543⟩,⟨Z1393,Z5970,Z1393,Z1393⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7032 u46 46) u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3495,(R (R (R Z7852 u64 64) u111 111) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z5257 u23 23) u87 87),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u65 Z1694 65),Z6302,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2761 53),(R Z7275 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4368,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),(R Z5472 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2016,Z6610,Z2016,Z2016⟩,⟨(R u57 Z3014 57),(R (R Z7565 u64 64) u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),(R (R (R Z4922 u15 15) u23 23) u87 87),(R u40 (R u4 Z352 4) 40),(R u40 (R u4 Z352 4) 40)⟩,⟨Z1315,Z5719,Z1315,Z1315⟩,⟨(R Z2240 u111 111),(R (R Z6847 u30 30) u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3319,(R (R Z7744 u30 30) u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z580 68),(R Z5034 u15 15),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1469 u30 30),Z6044,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2620,(R Z7081 u64 64),Z2620,Z2620⟩,Z3593⟩,⟨⟨Z748,(R (R Z5280 u23 23) u87 87),Z748,Z748⟩,⟨(R Z1763 u106 106),(R Z6340 u111 111),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2820 53),(R Z7373 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4509,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1108 86),(R Z5532 u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z6682 u116 116),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u124 Z3091 124),(R Z7633 u30 30),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4948 u15 15),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1340,Z5752,Z1340,Z1340⟩,⟨Z2326,(R Z6914 u111 111),Z2326,Z2326⟩,⟨Z3375,(R Z7773 u111 111),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z5204 u23 23) u87 87),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u78 Z1536 78),Z6138,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2692 u60 60),(R Z7151 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3642⟩,⟨⟨(R u65 Z845 65),(R (R Z5308 u23 23) u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,(R Z6409 u30 30),Z1815,Z1815⟩,⟨(R Z2909 u104 104),Z7429,(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4080 u15 15),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z864,Z5328,Z864,Z864⟩,⟨(R u40 (R u4 Z1825 4) 40),(R Z6434 u46 46),(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u57 Z2917 57),(R Z7434 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z175,Z4521,Z175,Z175⟩,⟨(R u86 Z1116 86),Z5541,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u57 Z2091 57),(R (R Z6698 u46 46) u64 64),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u124 Z3101 124),(R Z7644 u30 30),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4955 u15 15),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1347,(R Z5775 u106 106),Z1347,Z1347⟩,⟨(R Z2344 u111 111),Z6939,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3384,(R Z7790 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z5211 u23 23) u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1553,(R Z6160 u111 111),Z1553,Z1553⟩,⟨(R u53 Z2726 53),(R (R Z7171 u64 64) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4220 u23 23) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,Z5382,Z926,Z926⟩,⟨(R u53 Z1888 53),(R Z6520 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 Z2937 121),(R Z7464 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4588 u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R Z1205 u22 22) u23 23),Z5586,(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨(R Z2157 u46 46),(R Z6760 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7679 u111 111),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4992 u15 15) u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1377,Z5834,Z1377,Z1377⟩,⟨Z2415,Z7002,Z2415,Z2415⟩,⟨Z3441,(R (R Z7830 u111 111) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z5231 u23 23) u87 87),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1614 32),Z6234,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2747 117),(R Z7245 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4300,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z978 4),Z5430,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1971 u104 104),(R (R Z6558 u30 30) u111 111),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7510 u116 116),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R Z330 u87 87),Z4692,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u121 Z1277 121),Z5686,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2217,(R Z6819 u30 30),Z2217,Z2217⟩,⟨Z3246,(R (R Z7728 u46 46) u116 116),Z3246,Z3246⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5015 u15 15) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1406 32),Z5994,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2573,Z7038,Z2573,Z2573⟩,Z3505⟩,⟨⟨(R u78 Z703 78),(R (R Z5264 u23 23) u87 87),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1712,(R Z6312 u30 30),Z1712,Z1712⟩,⟨(R u117 Z2784 117),(R (R Z7291 u64 64) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4413,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u53 Z1041 53),Z5498,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6626 u64 64),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7585 u111 111),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4928 u15 15) u23 23) u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1325,Z5726,Z1325,Z1325⟩,⟨(R u48 Z2255 48),(R Z6875 u111 111),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3337,(R (R Z7753 u30 30) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z589 68),(R Z5047 u15 15),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1485,(R Z6086 u46 46),Z1485,Z1485⟩,⟨Z2658,(R Z7114 u46 46),Z2658,Z2658⟩,Z3614⟩,⟨⟨(R Z757 u111 111),(R (R Z5287 u23 23) u87 87),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1788,Z6350,Z1788,Z1788⟩,⟨(R u117 Z2844 117),Z7399,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4106 u15 15),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z887 u22 22),Z5338,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1833 4),(R Z6453 u30 30),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2922 57),(R Z7443 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z186 1),Z4548,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1120 86),(R Z5550 u106 106),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u57 Z2102 57),(R (R Z6706 u64 64) u111 111),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7649 u30 30) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z440,(R Z4962 u15 15),Z440,Z440⟩,⟨Z1361,(R Z5785 u106 106),Z1361,Z1361⟩,⟨(R u78 Z2383 78),Z6964,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3390,(R Z7799 u46 46),Z3390,Z3390⟩⟩,⟨⟨Z640,(R (R Z5216 u23 23) u87 87),Z640,Z640⟩,⟨Z1566,Z6176,Z1566,Z1566⟩,⟨(R u53 Z2732 53),Z7191,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4230 u23 23) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u23 23),Z5395,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u117 Z1905 117),(R Z6534 u30 30),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2941 121),(R Z7479 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z263 78),Z4608,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1235,Z5658,Z1235,Z1235⟩,⟨Z2189,(R Z6778 u64 64),Z2189,Z2189⟩,⟨Z3204,(R (R Z7686 u64 64) u111 111),Z3204,Z3204⟩⟩,⟨⟨Z529,(R Z4998 u15 15),Z529,Z529⟩,⟨Z1384,Z5862,Z1384,Z1384⟩,⟨(R u48 (R u40 Z2472 40) 48),(R Z7013 u111 111),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨Z3447,(R (R Z7844 u46 46) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u78 Z691 78),(R (R (R Z5248 u23 23) u87 87) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6262,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u117 Z2751 117),(R (R Z7253 u30 30) u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4332 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z986 4),Z5449,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1975,(R (R Z6566 u30 30) u64 64),Z1975,Z1975⟩,⟨(R u121 Z2979 121),(R (R Z7527 u30 30) u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4707,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,Z5704,Z1288,Z1288⟩,⟨Z2225,(R Z6828 u64 64),Z2225,Z2225⟩,⟨(R Z3261 u111 111),(R Z7733 u30 30),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z5020 u15 15) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u124 Z1424 124),(R Z6014 u46 46),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2585,(R Z7052 u64 64),Z2585,Z2585⟩,Z3570⟩,⟨⟨Z734,(R (R (R Z5269 u23 23) u87 87) u106 106),Z734,Z734⟩,⟨Z1735,Z6322,Z1735,Z1735⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7306 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4472,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5508,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u40 Z2033 40),(R Z6642 u111 111),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u121 Z3039 121),(R (R Z7596 u30 30) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z387,(R (R (R Z4933 u15 15) u23 23) u87 87),Z387,Z387⟩,⟨Z1330,Z5731,Z1330,Z1330⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z6882 u64 64) u111 111),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3352,(R (R (R Z7763 u30 30) u46 46) u111 111),Z3352,Z3352⟩⟩,⟨⟨Z618,(R Z5056 u15 15),Z618,Z618⟩,⟨Z1498,(R Z6100 u64 64),Z1498,Z1498⟩,⟨(R Z2663 u116 116),(R Z7126 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3621⟩,⟨⟨(R u78 Z785 78),(R (R Z5298 u23 23) u87 87),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1797,Z6370,Z1797,Z1797⟩,⟨(R u40 Z2878 40),(R Z7410 u64 64),(R u40 Z2878 40),(R u40 Z2878 40)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4198 u23 23) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z895 86),Z5359,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1838 4),Z6462,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2929 57),(R (R Z7450 u30 30) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4560 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1124 86),Z5562,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u121 Z2126 121),Z6733,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7657 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4968 u15 15),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1367,Z5795,Z1367,Z1367⟩,⟨(R u48 Z2402 48),(R Z6978 u46 46),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3417,(R (R Z7812 u46 46) u111 111),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z5221 u23 23) u87 87),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1598,(R Z6194 u30 30),Z1598,Z1598⟩,⟨(R u117 Z2738 117),(R Z7200 u116 116),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4239 u23 23) u87 87),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z964 u87 87),Z5407,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u117 Z1913 117),(R Z6542 u30 30),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2945 121),(R (R Z7485 u46 46) u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4632,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u57 Z1245 57),(R Z5668 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2196,Z6784,Z2196,Z2196⟩,⟨Z3209,(R (R Z7696 u30 30) u64 64),Z3209,Z3209⟩⟩,⟨⟨Z538,(R Z5003 u15 15),Z538,Z538⟩,⟨Z1390,Z5935,Z1390,Z1390⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7028 u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3489,(R (R (R Z7849 u46 46) u111 111) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z5253 u23 23) u87 87),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1680,(R Z6290 u64 64),Z1680,Z1680⟩,⟨(R u53 Z2755 53),(R Z7268 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4352,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u68 Z999 68),Z5462,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u40 Z1984 40),(R Z6590 u111 111),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u57 Z3011 57),(R Z7558 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4731,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1310 u30 30),(R Z5715 u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2237 u111 111),(R Z6838 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 Z3301 124),(R (R Z7738 u30 30) u111 111),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z5030 u15 15),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 Z1436 124),(R Z6022 u116 116),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2611,(R Z7078 u46 46),Z2611,Z2611⟩,Z3587⟩,⟨⟨Z742,(R (R (R Z5276 u23 23) u87 87) u106 106),Z742,Z742⟩,⟨(R Z1760 u106 106),(R Z6334 u46 46),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2808 53),(R Z7339 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4499,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1104 86),Z5528,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z6676 u46 46),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u124 Z3085 124),(R (R Z7627 u46 46) u111 111),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4942 u15 15) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1337,Z5745,Z1337,Z1337⟩,⟨(R Z2318 u46 46),Z6902,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3359,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z5197 u23 23) u87 87),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1533,Z6118,Z1533,Z1533⟩,⟨Z2679,(R (R Z7135 u30 30) u116 116),Z2679,Z2679⟩,Z3635⟩,⟨⟨(R u1 Z814 1),(R (R Z5303 u23 23) u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,(R Z6394 u116 116),Z1808,Z1808⟩,⟨(R (R Z2906 u104 104) u116 116),Z7423,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4211 u23 23) u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z903 86),Z5371,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6494 u30 30),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2933 121),(R Z7457 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4584 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1128 86),Z5575,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2145,Z6740,Z2145,Z2145⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7669 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4975 u15 15),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1372,Z5813,Z1372,Z1372⟩,⟨(R u48 Z2407 48),(R Z6989 u111 111),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3424,(R Z7824 u111 111),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5226 u23 23) u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z6218 u46 46),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u117 Z2742 117),(R Z7228 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4256,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z969 u87 87),Z5419,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u40 Z1937 40),(R (R Z6553 u30 30) u46 46),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z2953 57),Z7501,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z316,Z4679,Z316,Z316⟩,⟨(R u121 Z1270 121),Z5681,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2209,(R Z6803 u111 111),Z2209,Z2209⟩,⟨(R Z3234 u64 64),(R Z7704 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z544,(R Z5010 u15 15),Z544,Z544⟩,⟨Z1394,Z5972,Z1394,Z1394⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7033 u46 46) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3498⟩,⟨⟨(R u78 Z699 78),(R (R (R Z5258 u23 23) u87 87) u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1698 65),Z6306,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2780 117),(R Z7285 u116 116),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4373,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),Z5476,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2022,(R Z6614 u46 46),Z2022,Z2022⟩,⟨(R u57 Z3015 57),Z7567,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),(R (R (R Z4923 u15 15) u23 23) u87 87),(R u40 (R u4 Z353 4) 40),(R u40 (R u4 Z353 4) 40)⟩,⟨Z1316,Z5720,Z1316,Z1316⟩,⟨(R Z2241 u111 111),(R Z6852 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3321,(R (R Z7747 u30 30) u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z581 68),(R Z5035 u15 15),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1470 u30 30),(R Z6061 u30 30),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2621,(R Z7094 u64 64),Z2621,Z2621⟩,Z3594⟩,⟨⟨(R Z753 u111 111),(R (R Z5281 u23 23) u87 87),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R Z1764 u106 106),(R Z6342 u116 116),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2833 117),(R Z7376 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4511,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1110 86),Z5533,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u40 Z2053 40),(R (R Z6690 u46 46) u111 111),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u124 Z3094 124),(R Z7639 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4950 u15 15),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,(R Z5759 u106 106),Z1341,Z1341⟩,⟨Z2328,(R Z6916 u64 64),Z2328,Z2328⟩,⟨Z3376,(R Z7775 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z5206 u23 23) u87 87),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z6150,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u53 Z2721 53),(R Z7155 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3644⟩,⟨⟨(R u65 Z849 65),(R (R Z5309 u23 23) u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,(R Z6410 u30 30),Z1816,Z1816⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7430 u46 46),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28599 ok28599)
