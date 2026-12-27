import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s21907 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98966650060830) (lf 90117) (lf 90117)) (node (lf 1035920284480454790) (lf 124809469689944) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 119311441649815) (lf 3260675)) (node (node (lf 2885902347) (lf 981886985428484154) (lf 2885902347) (lf 2885902347)) (node (lf 103915996881045) (lf 122058542530574) (lf 103915996881045) (lf 103915996881045)) (lf 843875) (lf 3522881)) (node (node (lf 12013707411) (lf 124807187365900) (lf 12013707411) (lf 12013707411)) (node (lf 127008023060679) (lf 140752387751958) (lf 127008023060679) (lf 127008023060679)) (lf 7315497005) (lf 3391869)) (node (node (lf 103364831690892) (lf 124807187529760) (lf 103364831690892) (lf 103364831690892)) (node (lf 44535523106831) (lf 140752387964976) (lf 44535523106831) (lf 44535523106831)) (lf 1859763) (lf 139650057429118))) (node (node (node (lf 1335431) (lf 7600896314765679738910) (lf 1335431) (lf 1335431)) (node (lf 11745452195) (lf 999881590043754508) (lf 11745452195) (lf 11745452195)) (lf 729161) (lf 3326221)) (node (node (lf 9887797121270329483268) (lf 117660227125306) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 9224227824150620029098) (lf 855766402504769556) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 57731273252903) (lf 3178833)) (node (node (lf 1253525) (lf 124807187382286) (lf 1253525) (lf 1253525)) (node (lf 7047094345) (lf 104466222415904) (lf 7047094345) (lf 7047094345)) (lf 1958095) (lf 98966650806302)) (node (node (lf 105014166282383) (lf 140752723410980) (lf 105014166282383) (lf 105014166282383)) (node (lf 8781650092566125297862) (lf 972891881472720976) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 974935) (lf 15301910628))) (node (node (node (lf 1613957) (lf 12482723884) (lf 1613957) (lf 1613957)) (node (lf 97318524510375) (lf 1153035863212032012) (lf 97318524510375) (lf 97318524510375)) (lf 1126020317460381850) (lf 3326231)) (node (node (lf 7600770206283894702214) (lf 119861129461846) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 139650795946142) (lf 999883789738131478) (lf 139650795946142) (lf 139650795946142)) (lf 15638241449) (lf 3375457)) (node (node (lf 14563877013) (lf 1022425976996937748) (lf 14563877013) (lf 14563877013)) (node (lf 13893214411) (lf 999917875270189088) (lf 13893214411) (lf 13893214411)) (lf 17248886993) (lf 1105964)) (node (node (lf 8191210140627843072142) (lf 140754334122032) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 941365585509941392) (lf 1153035867104346182) (lf 941365585509941392) (lf 941365585509941392)) (lf 2056411) (lf 1026932874287022156))) (node (node (node (lf 1646727) (lf 117659421818926) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715618958) (lf 1153006176531857422) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 140202699514015) (lf 3326247)) (node (node (lf 10805715087) (lf 8486529196882861523002) (lf 10805715087) (lf 10805715087)) (node (lf 13758931139) (lf 140750240268310) (lf 13758931139) (lf 13758931139)) (lf 1941707) (lf 3441003)) (node (node (lf 102815008776331) (lf 1044959918186889238) (lf 102815008776331) (lf 102815008776331)) (node (lf 100344827939109294114947140) (lf 140752387883046) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 974899) (lf 1474693)) (node (node (lf 1315075282931302404) (lf 124807723843652) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 118761350267028) (lf 127558247841884) (lf 118761350267028) (lf 118761350267028)) (lf 210015244730486) (lf 1035945571099918422)))) (node (node (node (node (lf 548871) (lf 918833290633904158) (lf 548871) (lf 548871)) (node (lf 11879653543) (lf 127558583386204) (lf 11879653543) (lf 11879653543)) (lf 135804653068487) (lf 3547567)) (node (node (lf 11476770955) (lf 1026932877306921036) (lf 11476770955) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 999906878945787918) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1859779) (lf 3227973)) (node (node (lf 14161207443) (lf 1022431474018287628) (lf 14161207443) (lf 14161207443)) (node (lf 7896134315035445444742) (lf 999887088541499418) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16980484325) (lf 3506557)) (node (node (lf 18144022454295) (lf 1022431475360464928) (lf 18144022454295) (lf 18144022454295)) (node (lf 12322920481182758551566) (lf 122058945560644) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 1024117) (lf 12483354682))) (node (node (node (lf 1597579) (lf 9298077834343338311710) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 1153009474932572172) (lf 12550758539) (lf 12550758539)) (lf 1794139) (lf 3260687)) (node (node (lf 43433863667727) (lf 138550948364346) (lf 43433863667727) (lf 43433863667727)) (node (lf 9224227823600260169882) (lf 7674566191972782178324) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 9076870068535266394310) (lf 3408215)) (node (node (lf 10256777031044682629126) (lf 936826794463068174) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 14564270279) (lf 972881983854805024) (lf 14564270279) (lf 14564270279)) (lf 17114718415) (lf 918821194462494750)) (node (node (lf 122606218076311) (lf 1022431475763118118) (lf 122606218076311) (lf 122606218076311)) (node (lf 8781650092566125265038) (lf 118760007237720) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114783975) (lf 16912539772))) (node (node (node (lf 319495) (lf 14630469676) (lf 319495) (lf 319495)) (node (lf 97318524477583) (lf 855765302590472206) (lf 97318524477583) (lf 97318524477583)) (lf 68725718605901) (lf 3277083)) (node (node (lf 1187857) (lf 139652339056726) (lf 1187857) (lf 1187857)) (node (lf 4765294659) (lf 7674566193072293806102) (lf 4765294659) (lf 4765294659)) (lf 1007725) (lf 3514795)) (node (node (lf 50031738707979) (lf 140752723279892) (lf 50031738707979) (lf 50031738707979)) (node (lf 13893198019) (lf 140752387833888) (lf 13893198019) (lf 13893198019)) (lf 1153052362330144976) (lf 119855827861548)) (node (node (lf 270353) (lf 15235252316) (lf 270353) (lf 270353)) (node (lf 6107586579) (lf 140750776664134) (lf 6107586579) (lf 6107586579)) (lf 14020088513050675347548) (lf 963883578881130574))) (node (node (node (lf 1646725) (lf 12483723322) (lf 1646725) (lf 1646725)) (node (lf 1369121227842879504) (lf 720654011879129102) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1144036915530023070) (lf 3408175)) (node (node (lf 11879456909) (lf 9298140915524447191126) (lf 11879456909) (lf 11879456909)) (node (lf 15369576645) (lf 7674737329858134196246) (lf 15369576645) (lf 15369576645)) (lf 1958091) (lf 3359091)) (node (node (lf 10805797013) (lf 124807187480602) (lf 10805797013) (lf 10805797013)) (node (lf 112713566560397) (lf 972881984928546864) (lf 112713566560397) (lf 112713566560397)) (lf 111830139851395718072385586) (lf 102266662084666)) (node (node (lf 810740302977712260) (lf 1022431477910601798) (lf 810740302977712260) (lf 810740302977712260)) (lf 134154915709076) (lf 141304358953183) (lf 1026940570734198874)))) (node (node (node (node (lf 286739) (lf 102265185058846) (lf 286739) (lf 286739)) (node (lf 15637815465) (lf 17181925598) (lf 15637815465) (lf 15637815465)) (lf 8191327264458147414166) (lf 3227913)) (node (node (lf 13624270987) (lf 981897980544761934) (lf 13624270987) (lf 13624270987)) (node (lf 1414197357163462682) (lf 999913476015652878) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 107598678076773038304280644) (lf 3211591)) (node (node (lf 1220629) (lf 1044959917515800588) (lf 1220629) (lf 1220629)) (node (lf 4899528773) (lf 936853186433122330) (lf 4899528773) (lf 4899528773)) (lf 8523735143) (lf 3408255)) (node (node (lf 1288047087694594062) (lf 1044959918857977888) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 114912858300559) (lf 140751448539216) (lf 114912858300559) (lf 114912858300559)) (lf 2072821) (lf 13825064967))) (node (node (node (lf 1089541) (lf 98967723819052) (lf 1089541) (lf 1089541)) (node (lf 11068532859376786292772) (lf 936852085981970444) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 12765696388745191309338) (lf 3277077)) (node (node (lf 81605370723245044590043142) (lf 125358016593996) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 138551150198964) (lf 891817189756682260) (lf 138551150198964) (lf 138551150198964)) (lf 1908841) (lf 3359067)) (node (node (lf 7895918115861830975622) (lf 124809469083662) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 15638012101) (lf 140750240350240) (lf 15638012101) (lf 15638012101)) (lf 16040927441) (lf 1035914784640122910)) (node (node (lf 105014031999119) (lf 140754334040102) (lf 105014031999119) (lf 105014031999119)) (node (lf 5436465225) (lf 17181425756) (lf 5436465225) (lf 5436465225)) (lf 860249) (lf 981886982408585274))) (node (node (node (lf 1368199) (lf 17046683692) (lf 1368199) (lf 1368199)) (node (lf 105015105904807) (lf 5903633721598635327502) (lf 105015105904807) (lf 105015105904807)) (lf 140202699612375) (lf 3178789)) (node (node (lf 5435957263) (lf 139652607492186) (lf 5435957263) (lf 5435957263)) (node (lf 13624729795) (lf 1153012774138593302) (lf 13624729795) (lf 13624729795)) (lf 909387) (lf 3359079)) (node (node (lf 10671579275) (lf 1022407285433204758) (lf 10671579275) (lf 10671579275)) (node (lf 14698504331) (lf 122056797290532) (lf 14698504331) (lf 14698504331)) (lf 1153052362061512880) (lf 98967724548142)) (node (node (lf 2617548835) (lf 124807724646468) (lf 2617548835) (lf 2617548835)) (node (lf 1728659) (lf 1153040265822011472) (lf 1728659) (lf 1728659)) (lf 14020088513050675347548) (lf 1026933973664432206))) (node (node (node (lf 1384601) (lf 14631207002) (lf 1384601) (lf 1384601)) (node (lf 3959840787) (lf 7305658328797149446158) (lf 3959840787) (lf 3959840787)) (lf 6241787937) (lf 3391803)) (node (node (lf 14027202705) (lf 1022395190134030348) (lf 14027202705) (lf 14027202705)) (node (lf 56630151028807) (lf 936831192039817238) (lf 56630151028807) (lf 56630151028807)) (lf 1663147) (lf 3375481)) (node (node (lf 12684845205) (lf 124804905271322) (lf 12684845205) (lf 12684845205)) (node (lf 130305886822541) (lf 1153029268558086192) (lf 130305886822541) (lf 130305886822541)) (lf 2007219) (lf 117659824873558)) (node (node (lf 1026919682362613892) (lf 1044959921408114758) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 12618104419557713788950) (lf 9445881521099734106334) (lf 1135026961925505114)))) (node (node (node (node (lf 1204357) (lf 119857371365406) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 6493893502061884063756) (lf 3959791659) (lf 3959791659)) (lf 9076798001593970114710) (lf 3178765)) (node (node (lf 1155085) (lf 1035947773143072858) (lf 1155085) (lf 1155085)) (node (lf 105016045559963) (lf 122055320895502) (lf 105016045559963) (lf 105016045559963)) (lf 128108474179749) (lf 3408207)) (node (node (lf 12147925139) (lf 1022405085873045518) (lf 12147925139) (lf 12147925139)) (node (lf 5436416069) (lf 140747823874074) (lf 5436416069) (lf 5436416069)) (lf 8523735087) (lf 3539327)) (node (node (lf 122606352326811) (lf 124807321780260) (lf 122606352326811) (lf 122606352326811)) (node (lf 122609439695047) (lf 17181687996) (lf 122609439695047) (lf 122609439695047)) (lf 2007221) (lf 14630469637))) (node (node (node (lf 565253) (lf 112162266251308) (lf 565253) (lf 565253)) (node (lf 26941189316623) (lf 140750240186380) (lf 26941189316623) (lf 26941189316623)) (lf 122610245066907) (lf 3211543)) (node (node (lf 113810124955787) (lf 119860592590926) (lf 113810124955787) (lf 113810124955787)) (node (lf 140200551768223) (lf 1153040261795479572) (lf 140200551768223) (lf 140200551768223)) (lf 15638257893) (lf 3490139)) (node (node (lf 10268893333) (lf 1022405086275698708) (lf 10268893333) (lf 10268893333)) (node (lf 1663051) (lf 1153030366995988512) (lf 1663051) (lf 1663051)) (lf 17248919785) (lf 1144001175831429150)) (node (node (lf 7010483411371519295630) (lf 1022435874480783408) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12396576851988690042896) (lf 1153035866970128452) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1007707) (lf 927853678659469319))) (node (node (node (lf 1188989885118201860) (lf 1144013273076580398) (lf 1188989885118201860) (lf 1188989885118201860)) (node (lf 7010555477762724118670) (lf 675618015605342222) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 140202699612319) (lf 3211559)) (node (node (lf 3288604689) (lf 138553901154406) (lf 3288604689) (lf 3288604689)) (node (lf 11953832472922519257092) (lf 936853186164686870) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 614443) (lf 3506535)) (node (node (lf 14698111115) (lf 1022425977131155478) (lf 14698111115) (lf 14698111115)) (node (lf 44535388872717) (lf 999917875672842278) (lf 44535388872717) (lf 44535388872717)) (lf 958547) (lf 1035923580867362862)) (node (node (lf 11476983971) (lf 17181925566) (lf 11476983971) (lf 11476983971)) (node (lf 14564352197) (lf 1153049061915164752) (lf 14564352197) (lf 14564352197)) (lf 1139548161054703804) (lf 1144027564110495822))) (node (node (node (lf 1138699) (lf 17047126142) (lf 1138699) (lf 1138699)) (node (lf 12550824099) (lf 936852086116188174) (lf 12550824099) (lf 12550824099)) (lf 193520221159456) (lf 3522875)) (node (node (lf 1812127763) (lf 1022405085738827788) (lf 1812127763) (lf 1812127763)) (node (lf 98530627489893313900199942) (lf 1153040261929697302) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7315693645) (lf 3473785)) (node (node (lf 12684894349) (lf 140754333941786) (lf 12684894349) (lf 12684894349)) (node (lf 1062963875027697804) (lf 1153040263674527792) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2056419) (lf 138550545784956)) (node (node (lf 10847144907794593103878) (lf 124809469624400) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 119311441748119) (lf 9408965512754617893054) (lf 1135032459483644004))))) (node (node (node (node (node (lf 155653) (lf 10603560990) (lf 155653) (lf 155653)) (node (lf 1035923583082487942) (lf 1044959922616074328) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 135804250415255) (lf 3326211)) (node (node (lf 5033385995) (lf 1026922981702271034) (lf 5033385995) (lf 5033385995)) (node (lf 846776247694688404) (lf 1044939576684904462) (lf 846776247694688404) (lf 846776247694688404)) (lf 811075) (lf 3547567)) (node (node (lf 14161191059) (lf 124807321583628) (lf 14161191059) (lf 14161191059)) (node (lf 118211393151171) (lf 1153049058022850582) (lf 118211393151171) (lf 118211393151171)) (lf 1941733) (lf 3416479)) (node (node (lf 103364428988556) (lf 124807321747488) (lf 103364428988556) (lf 103364428988556)) (node (lf 43435743043599) (lf 17181425852) (lf 43435743043599) (lf 43435743043599)) (lf 1728691) (lf 12482723845))) (node (node (node (lf 1597575) (lf 7896044219945569435678) (lf 1597575) (lf 1597575)) (node (lf 12550791339) (lf 1153003977374351372) (lf 12550791339) (lf 12550791339)) (lf 14564384969) (lf 3162383)) (node (node (lf 13758472331) (lf 119859250413626) (lf 13758472331) (lf 13758472331)) (node (lf 9224227824150620029082) (lf 1153003977911222292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 65427854647335) (lf 3211601)) (node (node (lf 1482901) (lf 124807321600014) (lf 1482901) (lf 1482901)) (node (lf 7047159881) (lf 140750106132512) (lf 7047159881) (lf 7047159881)) (lf 1958063) (lf 10604290078)) (node (node (lf 122606352326799) (lf 124807321796646) (lf 122606352326799) (lf 122606352326799)) (node (lf 8191291231262545068174) (lf 114361960726608) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8523800679) (lf 15436128358))) (node (node (node (lf 1105927) (lf 13690830892) (lf 1105927) (lf 1105927)) (node (lf 105015240155307) (lf 140746884349964) (lf 105015240155307) (lf 105015240155307)) (lf 9224371956382669815962) (lf 3162395)) (node (node (lf 7600842263877932630150) (lf 125358687682646) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 401441) (lf 1153006177068728342) (lf 401441) (lf 401441)) (lf 1049465172316979368) (lf 3408225)) (node (node (lf 14563942553) (lf 1022431474555158548) (lf 14563942553) (lf 14563942553)) (node (lf 13758980291) (lf 1153040262600785952) (lf 13758980291) (lf 13758980291)) (lf 17248886961) (lf 102263507337260)) (node (node (lf 8191210140077751713934) (lf 124807724630084) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728595) (lf 999917877820325958) (lf 1728595) (lf 1728595)) (lf 2056379) (lf 1035940073541779532))) (node (node (node (lf 1187973) (lf 119858445107246) (lf 1187973) (lf 1187973)) (node (lf 8781505959233624260750) (lf 6493974567954688507918) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1144036915530088654) (lf 3375405)) (node (node (lf 11879456911) (lf 8043708269816829296716) (lf 11879456911) (lf 11879456911)) (node (lf 15369543875) (lf 7674728322658879438870) (lf 15369543875) (lf 15369543875)) (lf 1941675) (lf 3457387)) (node (node (lf 120407194820747) (lf 140752723296278) (lf 120407194820747) (lf 120407194820747)) (node (lf 100344827939109294114947084) (lf 122058408591408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 811091) (lf 1474567)) (node (node (lf 1315106069256880132) (lf 124809469526084) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 134154915823764) (lf 17181687900) (lf 134154915823764) (lf 134154915823764)) (lf 210015244730478) (lf 1135024762768031830)))) (node (node (node (node (lf 155659) (lf 927840489888661534) (lf 155659) (lf 155659)) (node (lf 15637749927) (lf 17181728860) (lf 15637749927) (lf 15637749927)) (lf 122609976533143) (lf 3383707)) (node (node (lf 13624254603) (lf 1135019268364009548) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675319459988) (lf 7674737325460087685134) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1859747) (lf 3260741)) (node (node (lf 12013756563) (lf 1022435872064864268) (lf 12013756563) (lf 12013756563)) (node (lf 8486430125394151096454) (lf 1153009475872096282) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906676941) (lf 3539325)) (node (node (lf 18144022454287) (lf 1022435873407041568) (lf 18144022454287) (lf 18144022454287)) (node (lf 12322920480632667160590) (lf 140750643232836) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 958565) (lf 13691297868))) (node (node (node (lf 1597587) (lf 8412697169198452523038) (lf 1597587) (lf 1597587)) (node (lf 837765199679471754) (lf 7674638245168773726220) (lf 837765199679471754) (lf 837765199679471754)) (lf 51133398212635) (lf 3178773)) (node (node (lf 81604190059559036492267526) (lf 113263388508236) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12685107381) (lf 1153009475469443092) (lf 12685107381) (lf 12685107381)) (lf 9076870068535266394278) (lf 3424599)) (node (node (lf 1252047976952643590) (lf 1022431474152505358) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 15638012103) (lf 104464342810656) (lf 15638012103) (lf 15638012103)) (lf 17114718383) (lf 927828393717252126)) (node (node (lf 105014032031887) (lf 1022435873809694758) (lf 105014032031887) (lf 105014032031887)) (node (lf 8781650092016033906830) (lf 122060287754328) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114783959) (lf 17046757502))) (node (node (node (lf 581639) (lf 15301640236) (lf 581639) (lf 581639)) (node (lf 105015240155279) (lf 7674512145478718750734) (lf 105015240155279) (lf 105015240155279)) (lf 8389369933) (lf 3408159)) (node (node (lf 1140973581) (lf 125358956118106) (lf 1140973581) (lf 1140973581)) (node (lf 5033746499) (lf 720658409925640214) (lf 5033746499) (lf 5033746499)) (lf 893003) (lf 3375461)) (node (node (lf 10404224882845061103626) (lf 140754333892628) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 14698537163) (lf 122058408493092) (lf 14698537163) (lf 14698537163)) (lf 1153052362330144944) (lf 125353251864620)) (node (node (lf 10805829785) (lf 15235530940) (lf 10805829785) (lf 10805829785)) (node (lf 1761491) (lf 140752388145222) (lf 1761491) (lf 1761491)) (lf 1711436586065756268) (lf 963883579015348302))) (node (node (node (lf 1253521) (lf 13691682892) (lf 1253521) (lf 1253521)) (node (lf 97318457376912) (lf 999887087736193038) (lf 97318457376912) (lf 97318457376912)) (lf 1144036915261587614) (lf 3457327)) (node (node (lf 14026940557) (lf 8486529214475047567450) (lf 14026940557) (lf 14026940557)) (node (lf 15369609413) (lf 891795195766030358) (lf 15369609413) (lf 15369609413)) (lf 1958059) (lf 3424627)) (node (node (lf 10805797005) (lf 1022424877887946778) (lf 10805797005) (lf 10805797005)) (node (lf 130306155323589) (lf 104465416552496) (lf 130306155323589) (lf 130306155323589)) (lf 2023669) (lf 112162266734668)) (node (node (lf 1026913085091496068) (lf 1022435875957178438) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1761367) (lf 141304358953151) (lf 1026940570868416602)))) (node (node (node (node (lf 548883) (lf 112160789856286) (lf 548883) (lf 548883)) (node (lf 1044931881915957412) (lf 140753059471464) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 9076798002144061571222) (lf 3260681)) (node (node (lf 11476885643) (lf 1035941176073306190) (lf 11476885643) (lf 11476885643)) (node (lf 1414197357163397146) (lf 1153035863346249742) (lf 1414197357163397146) (lf 1414197357163397146)) (lf 107598678076773038304280612) (lf 3260743)) (node (node (lf 151734014066692) (lf 140752723214348) (lf 151734014066692) (lf 151734014066692)) (node (lf 5436416071) (lf 972881983452151834) (lf 5436416071) (lf 5436416071)) (lf 7449927759) (lf 3441023)) (node (node (lf 88521357615255) (lf 140752723378208) (lf 88521357615255) (lf 88521357615255)) (node (lf 122609573945543) (lf 140751985410136) (lf 122609573945543) (lf 122609573945543)) (lf 16980549813) (lf 13825531982))) (node (node (node (lf 106501) (lf 11677319212) (lf 106501) (lf 106501)) (node (lf 11068532859376786292748) (lf 103363489005580) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 104576584816600607743361050) (lf 3293461)) (node (node (lf 81605370723245044522893318) (lf 138552156323916) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015911243935) (lf 936853186030469140) (lf 105015911243935) (lf 105015911243935)) (lf 7047274597) (lf 3391835)) (node (node (lf 963853893275631750) (lf 1044959917650018318) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14564335817) (lf 7674728328156437577760) (lf 14564335817) (lf 14564335817)) (lf 16040927409) (lf 1035914784774340638)) (node (node (lf 122606218043535) (lf 124807187660848) (lf 122606218043535) (lf 122606218043535)) (node (lf 5436465169) (lf 127558248546408) (lf 5436465169) (lf 5436465169)) (lf 1693418338862825560) (lf 1026922978682372154))) (node (node (node (lf 1630343) (lf 981896874993221676) (lf 1630343) (lf 1630343)) (node (lf 96218744414351) (lf 855766402102116366) (lf 96218744414351) (lf 96218744414351)) (lf 122610245099679) (lf 3260709)) (node (node (lf 2214731789) (lf 126459138850916) (lf 2214731789) (lf 2214731789)) (node (lf 14161600707) (lf 1153018271696814102) (lf 14161600707) (lf 14161600707)) (lf 909355) (lf 3408231)) (node (node (lf 12550660251) (lf 1022408384944848918) (lf 12550660251) (lf 12550660251)) (node (lf 8043708269824413548682) (lf 140750106181670) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1153051262549885104) (lf 11678031918)) (node (node (lf 2886000675) (lf 124808529952848) (lf 2886000675) (lf 2886000675)) (node (lf 14698602707) (lf 122059750080592) (lf 14698602707) (lf 14698602707)) (lf 141304224653501) (lf 1035941173053407310))) (node (node (node (lf 1646745) (lf 15302295652) (lf 1646745) (lf 1646745)) (node (lf 12550840499) (lf 7674593210272011567118) (lf 12550840499) (lf 12550840499)) (lf 5973352481) (lf 3440955)) (node (node (lf 1204243) (lf 1022398488668962828) (lf 1204243) (lf 1204243)) (node (lf 47834057990211) (lf 999913476552523798) (lf 47834057990211) (lf 47834057990211)) (lf 9224444023323630321834) (lf 3408249)) (node (node (lf 12684845197) (lf 124809469181978) (lf 12684845197) (lf 12684845197)) (node (lf 1062963875027697860) (lf 1153030368069730352) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2023651) (lf 119858848129114)) (node (node (lf 1368103) (lf 140754334302278) (lf 1368103) (lf 1368103)) (lf 103367511405016791359471638) (lf 9445881521099734106302) (lf 1144034161180262490)))) (node (node (node (node (lf 1335429) (lf 125354929586206) (lf 1335429) (lf 1335429)) (node (lf 3154468899) (lf 7674485122781442850828) (lf 3154468899) (lf 3154468899)) (lf 1777753) (lf 3195149)) (node (node (lf 9887652990688889487364) (lf 1144034164200161370) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103916399648939) (lf 140747018567694) (lf 103916399648939) (lf 103916399648939)) (lf 9003074085041039229124) (lf 3440975)) (node (node (lf 1220755) (lf 1022407284896333838) (lf 1220755) (lf 1220755)) (node (lf 5973286981) (lf 140752387784730) (lf 5973286981) (lf 5973286981)) (lf 7449731119) (lf 86870478536709)) (node (node (lf 88521357582479) (lf 1022425978070679588) (lf 88521357582479) (lf 88521357582479)) (node (lf 122609439694991) (lf 140753059151976) (lf 122609439694991) (lf 122609439694991)) (lf 2023543) (lf 14630821978))) (node (node (node (lf 1155205) (lf 113261777895468) (lf 1155205) (lf 1155205)) (node (lf 11142049619144025096206) (lf 999906878811570188) (lf 11142049619144025096206) (lf 11142049619144025096206)) (lf 1126021967331868874) (lf 3227927)) (node (node (lf 113811198697611) (lf 125358150811726) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015844126878) (lf 140747421220884) (lf 105015844126878) (lf 105015844126878)) (lf 15638257865) (lf 3539291)) (node (node (lf 10805780631) (lf 1022407285298987028) (lf 10805780631) (lf 10805780631)) (node (lf 5302231115) (lf 936836689597956128) (lf 5302231115) (lf 5302231115)) (lf 15906709713) (lf 12079955973)) (node (node (lf 8191075032088930599054) (lf 124806381666352) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14027448525) (lf 140750642446404) (lf 14027448525) (lf 14027448525)) (lf 1007675) (lf 927853682484691020))) (node (node (node (lf 1187975) (lf 102266258800686) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 999881590177972238) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 140202699579599) (lf 3227943)) (node (node (lf 5436088337) (lf 139654889193596) (lf 5436088337) (lf 5436088337)) (node (lf 11953940559313576148996) (lf 104463671722006) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 109412288176133264657432618) (lf 3178857)) (node (node (lf 14698373275) (lf 1022431474689376278) (lf 14698373275) (lf 14698373275)) (node (lf 51132727140365) (lf 122056931508262) (lf 51132727140365) (lf 51132727140365)) (lf 958515) (lf 1135002772669693998)) (node (node (lf 12013854883) (lf 1022425980218163268) (lf 12013854883) (lf 12013854883)) (node (lf 16443449541) (lf 122060286951512) (lf 16443449541) (lf 16443449541)) (lf 2089087) (lf 981902375437156438))) (node (node (node (lf 1006739467) (lf 918836590645182522) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 140750105985038) (lf 12550824083) (lf 12550824083)) (lf 193519952724000) (lf 3350935)) (node (node (lf 3422740499) (lf 1022407284762116108) (lf 3422740499) (lf 3422740499)) (node (lf 98531217785703672605851654) (lf 122055857766422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315693613) (lf 3187075)) (node (node (lf 12684796045) (lf 1022407286104293408) (lf 12684796045) (lf 12684796045)) (node (lf 1062962225558880396) (lf 122057602596912) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2056403) (lf 138550545801340)) (node (node (lf 127005338427555) (lf 1044959922079203408) (lf 127005338427555) (lf 127005338427555)) (lf 122610110881991) (lf 17249067261) (lf 1144039658738401380))))) (node (node (node (node (node (lf 548869) (lf 12080889886) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 140752723837016) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 122609976631495) (lf 3416479)) (node (node (lf 9597722763) (lf 1144016572014116922) (lf 9597722763) (lf 9597722763)) (node (lf 1098981675319574676) (lf 140750240202766) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1876195) (lf 3178821)) (node (node (lf 10403111059) (lf 1022424876948422668) (lf 10403111059) (lf 10403111059)) (node (lf 127007486173379) (lf 855771900465643546) (lf 127007486173379) (lf 127007486173379)) (lf 2072813) (lf 3441021)) (node (node (lf 103364831641740) (lf 1022424878290599968) (lf 103364831641740) (lf 103364831641740)) (node (lf 61028197523471) (lf 936856487249707076) (lf 61028197523471) (lf 61028197523471)) (lf 9224480056518695862450) (lf 12483338298))) (node (node (node (lf 1204363) (lf 8043618172535514284062) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 6493974566855176880140) (lf 11745452171) (lf 11745452171)) (lf 14564384921) (lf 3211535)) (node (node (lf 918813498284261508) (lf 125356808634426) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9224227824150619963546) (lf 855771900062990356) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 108203214782563847118798918) (lf 3244369)) (node (node (lf 1237015) (lf 1022424877082640398) (lf 1237015) (lf 1237015)) (node (lf 13490512069) (lf 891817190561988640) (lf 13490512069) (lf 13490512069)) (lf 17114718439) (lf 10604306462)) (node (node (lf 122608365609119) (lf 1022424878693253158) (lf 122608365609119) (lf 122608365609119)) (node (lf 8781587041621250719886) (lf 122059750883408) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8523800663) (lf 15436144742))) (node (node (node (lf 122887) (lf 13825065004) (lf 122887) (lf 122887)) (node (lf 97318524510351) (lf 140752387670028) (lf 97318524510351) (lf 97318524510351)) (lf 6241869901) (lf 3195163)) (node (node (lf 7600842271574581174406) (lf 126458199326806) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 21475229728) (lf 855771900197208086) (lf 21475229728) (lf 21475229728)) (lf 909421) (lf 3440993)) (node (node (lf 1269787) (lf 124804502618132) (lf 1269787) (lf 1269787)) (node (lf 14698520779) (lf 122056528855072) (lf 14698520779) (lf 14698520779)) (lf 15638077617) (lf 112159246352428)) (node (node (lf 1318945) (lf 124807858847814) (lf 1318945) (lf 1318945)) (node (lf 6107619411) (lf 1153040265150922822) (lf 6107619411) (lf 6107619411)) (lf 2072701) (lf 1135019265344110668))) (node (node (node (lf 1253509) (lf 125356003328046) (lf 1253509) (lf 1253509)) (node (lf 1450033) (lf 855771899660337166) (lf 1450033) (lf 1450033)) (lf 1004422578034032798) (lf 3457325)) (node (node (lf 14026940559) (lf 8412697194487219961932) (lf 14026940559) (lf 14026940559)) (node (lf 13758963909) (lf 999906879482658838) (lf 13758963909) (lf 13758963909)) (lf 1958115) (lf 3285391)) (node (node (lf 120409073901723) (lf 140754333909014) (lf 120409073901723) (lf 120409073901723)) (node (lf 114912724082885) (lf 140750106263600) (lf 114912724082885) (lf 114912724082885)) (lf 811059) (lf 1474695)) (node (node (lf 99517145063587) (lf 1044959921273897028) (lf 99517145063587) (lf 99517145063587)) (node (lf 1098997070428668052) (lf 140753058463836) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 1720444884832141422) (lf 1135024762902249558)))) (node (node (node (node (lf 286731) (lf 963869286907691038) (lf 286731) (lf 286731)) (node (lf 11879653541) (lf 127558584352872) (lf 11879653541) (lf 11879653541)) (lf 135804653068439) (lf 3178761)) (node (node (lf 10403045515) (lf 1144026467618766924) (lf 10403045515) (lf 10403045515)) (node (lf 1531963) (lf 1153030365788028942) (lf 1531963) (lf 1531963)) (lf 1876069) (lf 3342661)) (node (node (lf 14161240211) (lf 124803965747212) (lf 14161240211) (lf 14161240211)) (node (lf 8486466154191170060422) (lf 1153018271965249562) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16980484301) (lf 3359103)) (node (node (lf 18144022421519) (lf 124805307924512) (lf 18144022421519) (lf 18144022421519)) (node (lf 114912858300615) (lf 140750777450566) (lf 114912858300615) (lf 114912858300615)) (lf 8389566565) (lf 13691314252))) (node (node (node (lf 1597603) (lf 9298140884738121613342) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 1153018271025725452) (lf 26941055082509) (lf 26941055082509)) (lf 12765696388745191374922) (lf 3195157)) (node (node (lf 81605370651179753903570950) (lf 117661435084876) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16980091067) (lf 1153018271562596372) (lf 16980091067) (lf 16980091067)) (lf 8781695141208057757862) (lf 3473751)) (node (node (lf 118208171532435) (lf 1022435872199081998) (lf 118208171532435) (lf 118208171532435)) (node (lf 14027399365) (lf 122058542678048) (lf 14027399365) (lf 14027399365)) (lf 16040714415) (lf 963857190736281630)) (node (node (lf 122606218076303) (lf 124805710577702) (lf 122606218076303) (lf 122606218076303)) (node (lf 1712209) (lf 140751985426520) (lf 1712209) (lf 1712209)) (lf 16577781975) (lf 918836587625283642))) (node (node (node (lf 1171591) (lf 15435874348) (lf 1171591) (lf 1171591)) (node (lf 131404458762415) (lf 666610816350584846) (lf 131404458762415) (lf 131404458762415)) (lf 1567320846287716428) (lf 3490079)) (node (node (lf 2214731791) (lf 126458467762266) (lf 2214731791) (lf 2214731791)) (node (lf 13356277955) (lf 999887088273063958) (lf 13356277955) (lf 13356277955)) (lf 892971) (lf 3424613)) (node (node (lf 10404368998033136959498) (lf 1022401787874983958) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13893197963) (lf 140750106165284) (lf 13893197963) (lf 13893197963)) (lf 1071986469257216176) (lf 138547391594540)) (node (node (lf 10805829777) (lf 127558584074344) (lf 10805829777) (lf 10805829777)) (node (lf 1794259) (lf 1153049061244076102) (lf 1794259) (lf 1794259)) (lf 1711436586065756252) (lf 981897977390645326))) (node (node (node (lf 1384593) (lf 13825900622) (lf 1384593) (lf 1384593)) (node (lf 1466419) (lf 1153009475066789902) (lf 1466419) (lf 1466419)) (lf 6241853521) (lf 3309873)) (node (node (lf 11879587985) (lf 9298185953719744233562) (lf 11879587985) (lf 11879587985)) (node (lf 8412634141899923931268) (lf 999907978994302998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1859787) (lf 3506547)) (node (node (lf 12684894363) (lf 1022425977399590938) (lf 12684894363) (lf 12684894363)) (node (lf 114912724033677) (lf 140750240481328) (lf 114912724033677) (lf 114912724033677)) (lf 2007267) (lf 113261778346062)) (node (node (lf 8412526037914533249156) (lf 124807858061382) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 48934106488855) (lf 141304358756543) (lf 1035947769988956250)))) (node (node (node (node (lf 77978150488493595035746308) (lf 113260301500446) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 140754334580840) (lf 1400875) (lf 1400875)) (lf 9076770979996205891734) (lf 3293449)) (node (node (lf 13624369291) (lf 1144027567130394702) (lf 13624369291) (lf 13624369291)) (node (lf 11585104749883086422042) (lf 999917874062229518) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 107598678076771388835266596) (lf 3342663)) (node (node (lf 18522218500) (lf 1022398488803180558) (lf 18522218500) (lf 18522218500)) (node (lf 5973286983) (lf 122058542628890) (lf 5973286983) (lf 5973286983)) (lf 7449927727) (lf 3473791)) (node (node (lf 88521357615247) (lf 140754333990944) (lf 88521357615247) (lf 88521357615247)) (node (lf 114912858267791) (lf 17181409372) (lf 114912858267791) (lf 114912858267791)) (lf 2007269) (lf 14362386518))) (node (node (node (lf 172037) (lf 1474604) (lf 172037) (lf 172037)) (node (lf 11068532859376786243596) (lf 122058408296460) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 12765696388194831515674) (lf 3326229)) (node (node (lf 113810124972175) (lf 139651667968076) (lf 113810124972175) (lf 113810124972175)) (node (lf 140200551866543) (lf 140750240251924) (lf 140200551866543) (lf 140200551866543)) (lf 7047258185) (lf 3440987)) (node (node (lf 963857191877664902) (lf 140752723230734) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 15638077641) (lf 891800693324169248) (lf 15638077641) (lf 15638077641)) (lf 17248936145) (lf 1134993976576671774)) (node (node (lf 122608365592727) (lf 124807321878576) (lf 122608365592727) (lf 122608365592727)) (node (lf 5436448841) (lf 17181687998) (lf 5436448841) (lf 5436448841)) (lf 1024123) (lf 1144016568994218042))) (node (node (node (lf 139271) (lf 1135019264605519916) (lf 139271) (lf 139271)) (node (lf 105015105904783) (lf 7305586271203111387150) (lf 105015105904783) (lf 105015105904783)) (lf 140202699612367) (lf 3309861)) (node (node (lf 3288473613) (lf 138553766936676) (lf 3288473613) (lf 3288473613)) (node (lf 8338874188302428700867) (lf 103364160094230) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 811083) (lf 3424615)) (node (node (lf 14698143899) (lf 124807187447830) (lf 14698143899) (lf 14698143899)) (node (lf 1679437) (lf 140750240399398) (lf 1679437) (lf 1679437)) (lf 974965) (lf 11678048302)) (node (node (lf 11208532131) (lf 124809066823768) (lf 11208532131) (lf 11208532131)) (node (lf 14698569923) (lf 140751447752784) (lf 14698569923) (lf 14698569923)) (lf 1153060609606975724) (lf 1135020364721520718))) (node (node (node (lf 1646761) (lf 15436513382) (lf 1646761) (lf 1646761)) (node (lf 12148170915) (lf 7674638246268285353998) (lf 12148170915) (lf 12148170915)) (lf 193520221225040) (lf 3473723)) (node (node (lf 1543675923) (lf 1022399588180606988) (lf 1543675923) (lf 1543675923)) (node (lf 56630151012419) (lf 1153035863883120662) (lf 56630151012419) (lf 56630151012419)) (lf 1941613) (lf 3424633)) (node (node (lf 10805747853) (lf 1044959918455324698) (lf 10805747853) (lf 10805747853)) (node (lf 936861435992506508) (lf 1153035865627951152) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023635) (lf 125356405981189)) (node (node (lf 1324083581831888902) (lf 1022435876628267088) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 12618104419007622332438) (lf 9445881521099733975230) (lf 1035953267681312868)))) (node (node (node (node (lf 1138823) (lf 138549069316126) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 5903624713299868942348) (lf 3959808043) (lf 3959808043)) (lf 5973401673) (lf 3244301)) (node (node (lf 9887797105876965343236) (lf 112162668904506) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103916399583387) (lf 1044957168870948878) (lf 103916399583387) (lf 103916399583387)) (lf 9003074085041039229092) (lf 3457359)) (node (node (lf 12147925139) (lf 1022408384407977998) (lf 12147925139) (lf 12147925139)) (node (lf 7047028805) (lf 7674638256163890004000) (lf 7047028805) (lf 7047028805)) (lf 1958119) (lf 126452897726469)) (node (node (lf 105014166282391) (lf 124805576359972) (lf 105014166282391) (lf 105014166282391)) (node (lf 122609439662223) (lf 140750643249220) (lf 122609439662223) (lf 122609439662223)) (lf 1040503) (lf 14630469639))) (node (node (node (lf 1220741) (lf 119858847760428) (lf 1220741) (lf 1220741)) (node (lf 11142328842871013457958) (lf 1153029266142167052) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 1126021967331868826) (lf 3277079)) (node (node (lf 113811198828687) (lf 126457662455886) (lf 113811198828687) (lf 113811198828687)) (node (lf 139650796044462) (lf 140752387735572) (lf 139650796044462) (lf 139650796044462)) (lf 15638257833) (lf 3244381)) (node (node (lf 14563877015) (lf 1022413882368851988) (lf 14563877015) (lf 14563877015)) (node (lf 6107537483) (lf 999913477223612448) (lf 6107537483) (lf 6107537483)) (lf 15906709681) (lf 12079955975)) (node (node (lf 8191210140627843104918) (lf 124809469362224) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14027432137) (lf 140752388128836) (lf 14027432137) (lf 14027432137)) (lf 2072827) (lf 963882479503720524))) (node (node (node (lf 1253511) (lf 112161863598126) (lf 1253511) (lf 1253511)) (node (lf 8781442908838841073806) (lf 1153003977508569102) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 122609976598687) (lf 3260711)) (node (node (lf 5436219409) (lf 7896134307331279798330) (lf 5436219409) (lf 5436219409)) (node (lf 11953940561512800755716) (lf 122058542596118) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1958125) (lf 3359083)) (node (node (lf 102815008776339) (lf 124804636835862) (lf 102815008776339) (lf 102815008776339)) (node (lf 59929625468997) (lf 140748629180454) (lf 59929625468997) (lf 59929625468997)) (lf 974947) (lf 1144009971924451374)) (node (node (lf 1351717) (lf 1022431477776384068) (lf 1351717) (lf 1351717)) (node (lf 14564237461) (lf 140751984623704) (lf 14564237461) (lf 14564237461)) (lf 1720444884832141422) (lf 981902375571374166))) (node (node (node (lf 1812045835) (lf 927843789899939898) (lf 1812045835) (lf 1812045835)) (node (lf 837768498751226002) (lf 936853185627815950) (lf 837768498751226002) (lf 837768498751226002)) (lf 1585317652275527712) (lf 3375425)) (node (node (lf 10134659219) (lf 1022408384273760268) (lf 10134659219) (lf 10134659219)) (node (lf 98531217821732469624815622) (lf 140747555438614) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8389501005) (lf 3219847)) (node (node (lf 87971266199692) (lf 1022408385615937568) (lf 87971266199692) (lf 87971266199692)) (node (lf 1062963875027648652) (lf 140749300269104) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2056371) (lf 139650057355269)) (node (node (lf 783718705347707014) (lf 140752723771472) (lf 783718705347707014) (lf 783718705347707014)) (lf 135804653084887) (lf 17249059068) (lf 1135033558995271782))))) (node (node (node (node (node (lf 90119) (lf 837768497341087774) (lf 90119) (lf 90119)) (node (lf 11342766245) (lf 15235530844) (lf 11342766245) (lf 11342766245)) (lf 122609976631447) (lf 3514795)) (node (node (lf 10403029131) (lf 981896881033134156) (lf 10403029131) (lf 10403029131)) (node (lf 1098977826827436180) (lf 7674728318260832927758) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1892579) (lf 3195205)) (node (node (lf 12013723795) (lf 1022425976460066828) (lf 12013723795) (lf 12013723795)) (node (lf 127008023109831) (lf 720660608948895770) (lf 127008023109831) (lf 127008023109831)) (lf 1941709) (lf 3473789)) (node (node (lf 1302559) (lf 1022425977802244128) (lf 1302559) (lf 1302559)) (node (lf 12322920481182758551622) (lf 107764756742212) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2007157) (lf 12482723847))) (node (node (node (lf 1335435) (lf 8043699237328807100446) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 7674566187574735667212) (lf 12550758563) (lf 12550758563)) (lf 119311374549144) (lf 3244303)) (node (node (lf 1171471) (lf 126456320278586) (lf 1171471) (lf 1171471)) (node (lf 9224218816401005428890) (lf 7305631310497920057364) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 108203214782563847118798886) (lf 3359063)) (node (node (lf 1252017190627065862) (lf 1022425976594284558) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 14027399367) (lf 936853186835775520) (lf 14027399367) (lf 14027399367)) (lf 16040911055) (lf 837756401169678366)) (node (node (lf 105014032031895) (lf 1022425978204897318) (lf 105014032031895) (lf 105014032031895)) (node (lf 8781650092566125297806) (lf 140751448555600) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7986798679) (lf 16912523388))) (node (node (node (lf 188423) (lf 14362001452) (lf 188423) (lf 188423)) (node (lf 105015240155303) (lf 5903624714399380570126) (lf 105015240155303) (lf 105015240155303)) (lf 8389369947) (lf 3244315)) (node (node (lf 7600842271574514024582) (lf 138552827412566) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1597507) (lf 7305631311597431685142) (lf 1597507) (lf 1597507)) (lf 893027) (lf 3490145)) (node (node (lf 50031738740763) (lf 124809469132820) (lf 50031738740763) (lf 50031738740763)) (node (lf 13758980235) (lf 140748226527264) (lf 13758980235) (lf 13758980235)) (lf 17248690353) (lf 113258757996588)) (node (node (lf 270367) (lf 124808529936464) (lf 270367) (lf 270367)) (node (lf 6107586627) (lf 122059078991942) (lf 6107586627) (lf 6107586627)) (lf 68727329366109) (lf 1144026464598868044))) (node (node (node (lf 1384581) (lf 138550143057966) (lf 1384581) (lf 1384581)) (node (lf 3288719405) (lf 7674566188674247294990) (lf 3288719405) (lf 3288719405)) (lf 1144036915530088606) (lf 3522861)) (node (node (lf 10805715085) (lf 9298140911126400680014) (lf 10805715085) (lf 10805715085)) (node (lf 125907840344261) (lf 1153029266813255702) (lf 125907840344261) (lf 125907840344261)) (lf 2056431) (lf 3482023)) (node (node (lf 8043618172539877081226) (lf 1022405086678351898) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 114912724082829) (lf 891817191635730480) (lf 114912724082829) (lf 114912724082829)) (lf 679987) (lf 102266661453831)) (node (node (lf 125906229436579) (lf 140752723673156) (lf 125906229436579) (lf 125906229436579)) (lf 134154513055892) (lf 141304358953199) (lf 1144031962157006934)))) (node (node (node (node (lf 548875) (lf 1144013272002838558) (lf 548875) (lf 548875)) (node (lf 15637749925) (lf 17181728990) (lf 15637749925) (lf 15637749925)) (lf 9076798002144061571270) (lf 3211529)) (node (node (lf 11476787339) (lf 963883582035247182) (lf 11476787339) (lf 11476787339)) (node (lf 1414197357163462698) (lf 936826793993306126) (lf 1414197357163462698) (lf 1414197357163462698)) (lf 57731139018789) (lf 3162439)) (node (node (lf 7748434236364146507923) (lf 124809469067276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1646665) (lf 140750106083354) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 3383707)) (node (node (lf 17044242358287) (lf 124809469231136) (lf 17044242358287) (lf 17044242358287)) (node (lf 122609573945547) (lf 114361826508880) (lf 122609573945547) (lf 122609573945547)) (lf 16980549861) (lf 13825064965))) (node (node (node (lf 7158066364012550996100) (lf 8486529181489698734110) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068262641749675245580) (lf 882808890453426188) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 12765696388745191374874) (lf 3227925)) (node (node (lf 81605370723237347941498886) (lf 119860458373196) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16980091061) (lf 140750106034196) (lf 16980091061) (lf 16980091061)) (lf 9076870067985174806694) (lf 3490135)) (node (node (lf 711652314142883974) (lf 124804099964942) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 14564270277) (lf 1044939577892864032) (lf 14564270277) (lf 14564270277)) (lf 17248936169) (lf 981871589245796382)) (node (node (lf 122608365592731) (lf 124809469280294) (lf 122608365592731) (lf 122608365592731)) (node (lf 5436465229) (lf 14899724380) (lf 5436465229) (lf 5436465229)) (lf 974937) (lf 927843786880041018))) (node (node (node (lf 1237127) (lf 16912449580) (lf 1237127) (lf 1237127)) (node (lf 131403519221903) (lf 1153002877996924942) (lf 131403519221903) (lf 131403519221903)) (lf 122610245099727) (lf 3522847)) (node (node (lf 3288473615) (lf 138553095848026) (lf 3288473615) (lf 3288473615)) (node (lf 13624713411) (lf 1153009475603660822) (lf 13624713411) (lf 13624713411)) (lf 909411) (lf 3457381)) (node (node (lf 10671579283) (lf 1022405086409916438) (lf 10671579283) (lf 10671579283)) (node (lf 14698504387) (lf 1153035864822644772) (lf 14698504387) (lf 14698504387)) (lf 1153052362329948336) (lf 139647037456428)) (node (node (lf 88521290481808) (lf 17181925564) (lf 88521290481808) (lf 88521290481808)) (node (lf 1728707) (lf 999917878491414608) (lf 1728707) (lf 1728707)) (lf 1711436586065690716) (lf 981897977524863054))) (node (node (node (lf 1646737) (lf 14362771542) (lf 1646737) (lf 1646737)) (node (lf 3959840803) (lf 738668410388643854) (lf 3959840803) (lf 3959840803)) (lf 6241853473) (lf 3359035)) (node (node (lf 14027071633) (lf 9298194960918998990938) (lf 14027071633) (lf 14027071633)) (node (lf 1630279) (lf 1153030366324899862) (lf 1630279) (lf 1630279)) (lf 1859755) (lf 3252619)) (node (node (lf 10403094669) (lf 1022431474957811738) (lf 10403094669) (lf 10403094669)) (node (lf 130306155323533) (lf 999906881227489328) (lf 130306155323533) (lf 130306155323533)) (lf 2007251) (lf 113261778362446)) (node (node (lf 1026919682161262724) (lf 124809469542470) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 12618104419557713788998) (lf 140204310257855) (lf 1035947770123173978)))) (node (node (node (node (lf 1138821) (lf 117658348077086) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 5903597691702104670220) (lf 3154485291) (lf 3154485291)) (lf 9076798002144061472918) (lf 3326217)) (node (node (lf 7453250302387237781643) (lf 1026938374865059926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11585104749883086422042) (lf 1153040261392826382) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 130307766132933) (lf 3457357)) (node (node (lf 10268876947) (lf 1022399588314824718) (lf 10268876947) (lf 10268876947)) (node (lf 7047028807) (lf 140750240301082) (lf 7047028807) (lf 7047028807)) (lf 8523735119) (lf 3506559)) (node (node (lf 105014166282395) (lf 124807187562532) (lf 105014166282395) (lf 105014166282395)) (node (lf 122609573945487) (lf 127558248530024) (lf 122609573945487) (lf 122609573945487)) (lf 16443547829) (lf 14362402902))) (node (node (node (lf 303109) (lf 102266661453868) (lf 303109) (lf 303109)) (node (lf 1433647) (lf 140750105968652) (lf 1433647) (lf 1433647)) (lf 122610245066955) (lf 3162391)) (node (node (lf 96217938911371) (lf 117661569302606) (lf 96217938911371) (lf 96217938911371)) (node (lf 140200551866527) (lf 1153035863748902932) (lf 140200551866527) (lf 140200551866527)) (lf 1621353597059760200) (lf 3473755)) (node (node (lf 963857191810515078) (lf 140754333843470) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15638143177) (lf 999907979665391648) (lf 15638143177) (lf 15638143177)) (lf 16040730801) (lf 1144001175697211422)) (node (node (lf 122608365592719) (lf 1022431476434206768) (lf 122608365592719) (lf 122608365592719)) (node (lf 5436448785) (lf 140753059168360) (lf 5436448785) (lf 5436448785)) (lf 1040507) (lf 927853678659469317))) (node (node (node (lf 598033) (lf 12081020974) (lf 598033) (lf 598033)) (node (lf 131404458745999) (lf 7674521152677973508110) (lf 131404458745999) (lf 131404458745999)) (lf 122610245034143) (lf 3162407)) (node (node (lf 5435957261) (lf 139653278580836) (lf 5435957261) (lf 5435957261)) (node (lf 1613893) (lf 140750106050582) (lf 1613893) (lf 1613893)) (lf 811051) (lf 3457383)) (node (node (lf 14698111123) (lf 1022424877619511318) (lf 14698111123) (lf 14698111123)) (node (lf 51132727140421) (lf 999906880556400678) (lf 51132727140421) (lf 51132727140421)) (lf 958563) (lf 981880385338818606)) (node (node (lf 11476967587) (lf 15235530942) (lf 11476967587) (lf 11476967587)) (node (lf 14698569875) (lf 140752388227152) (lf 14698569875) (lf 14698569875)) (lf 1153060609606975676) (lf 1135020364855738446))) (node (node (node (lf 7379454317793767374980) (lf 16912908412) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12148170899) (lf 1153018271159943182) (lf 12148170899) (lf 12148170899)) (lf 193520221224992) (lf 3506491)) (node (node (lf 1812111379) (lf 1022401787203895308) (lf 1812111379) (lf 1812111379)) (node (lf 56630687948871) (lf 999917874599100438) (lf 56630687948871) (lf 56630687948871)) (lf 8389501029) (lf 3449251)) (node (node (lf 12684894357) (lf 140752723329050) (lf 12684894357) (lf 12684894357)) (node (lf 8707800064226900869260) (lf 999917876343930928) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023603) (lf 126455917895782)) (node (node (lf 1324114368157466630) (lf 124808529150032) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 122610110882003) (lf 9445881521099197104318) (lf 1135032459349426276)))) (node (node (node (node (lf 1204359) (lf 139648580960286) (lf 1204359) (lf 1204359)) (node (lf 3959775267) (lf 999880490532110348) (lf 3959775267) (lf 3959775267)) (lf 729175) (lf 3260685)) (node (node (lf 9887797121270128132100) (lf 113262180548666) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015911211163) (lf 140752387686414) (lf 105015911211163) (lf 105015911211163)) (lf 9003074083391570215076) (lf 3490127)) (node (node (lf 12147957909) (lf 1022413881966198798) (lf 12147957909) (lf 12147957909)) (node (lf 5973352521) (lf 1153018272367902752) (lf 5973352521) (lf 5973352521)) (lf 2089199) (lf 86870478651422)) (node (node (lf 122606352326807) (lf 124809469263908) (lf 122606352326807) (lf 122606352326807)) (node (lf 131406606491791) (lf 140750777466950) (lf 131406606491791) (lf 131406606491791)) (lf 974951) (lf 14630838362))) (node (node (node (lf 1351813) (lf 139650057355308) (lf 1351813) (lf 1351813)) (node (lf 11142328842871013425166) (lf 999907978323214348) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 1126021967331803290) (lf 3293463)) (node (node (lf 6420178585566483398790) (lf 138552290541646) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 139650796044446) (lf 855768601662275606) (lf 139650796044446) (lf 139650796044446)) (lf 15638241481) (lf 3318163)) (node (node (lf 10805780629) (lf 1022424877485293588) (lf 10805780629) (lf 10805780629)) (node (lf 6107553867) (lf 1153035864554209312) (lf 6107553867) (lf 6107553867)) (lf 17248919761) (lf 12080701484)) (node (node (lf 8191210140627843104910) (lf 140752723509296) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14027432081) (lf 999913479773749318) (lf 14027432081) (lf 14027432081)) (lf 2089211) (lf 981896878013235276))) (node (node (node (lf 1384583) (lf 113261375242286) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715651726) (lf 855768601125404686) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 140202699579551) (lf 3309863)) (node (node (lf 9731956877) (lf 9298086856935755857978) (lf 9731956877) (lf 9731956877)) (node (lf 13490495683) (lf 1044939577221775382) (lf 13490495683) (lf 13490495683)) (lf 1941731) (lf 3391851)) (node (node (lf 120407194820755) (lf 124809469149206) (lf 120407194820755) (lf 120407194820755)) (node (lf 51132458639373) (lf 1044957170481561638) (lf 51132458639373) (lf 51132458639373)) (lf 974931) (lf 1474565)) (node (node (lf 55528357404707) (lf 1022435875822960708) (lf 55528357404707) (lf 55528357404707)) (node (lf 134154915823812) (lf 140752388292696) (lf 134154915823812) (lf 134154915823812)) (lf 1720444884832141422) (lf 1026938371845161046))) (node (node (node (lf 1812062219) (lf 963872586918969402) (lf 1812062219) (lf 1812062219)) (node (lf 103915996995733) (lf 104463134851086) (lf 103915996995733) (lf 103915996995733)) (lf 827491) (lf 3408193)) (node (node (lf 10403094675) (lf 1022413881831981068) (lf 10403094675) (lf 10403094675)) (node (lf 127007486189767) (lf 1044957169407819798) (lf 127007486189767) (lf 127007486189767)) (lf 8389500973) (lf 3375485)) (node (node (lf 103364831690900) (lf 1022413883174158368) (lf 103364831690900) (lf 103364831690900)) (node (lf 1695823) (lf 1044957171152650288) (lf 1695823) (lf 1695823)) (lf 1859795) (lf 139650057412734)) (node (node (lf 8486285992611741450374) (lf 124809066020952) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 122610110881943) (lf 3195139) (lf 1144052852877934716))))))
set_option maxRecDepth 524288 in
private def p21907 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7c601f81f083db00fc0f641ef807e07ba176c04105d90a8e2e182a2854b170c15242a78b860a9a24fc485093d17562de85d499db01346764ab3807e2aca657c5c1195d31b60288c6c99f3071c5984cf7883e16ca67ac0bf011e02442794cf38b0a043c6774cf196462e442398b9299df13bc276809718b52fbe59182c316c91a7e0c2817f010e0292253c511094d17962db8517071217945f7869e99db03941c88ceb81220302674c04d00a20972673c0530821339619d83af0711338e1618b4899672a1411c8b54960f0f2c1f2434d869a02e404b4aa98a422a9e1a083a6948f2aa45238381154d2ace02f802103d92ac65248ab307022ac2565cb2514ca0e045934a69960e2b2c0c78a68989714841dd854e8c1716d4305470199661c022efc5b50bbd1a762c684f70b9716d42e546658dce19922e6c5b50b99177e2e58c4b0bbd19be373869c8c17182c3374ce189d6153a66fc24504960aa2668c05919a2028266ec51f0be5336e28e84aa99b3117c64a4cd7985219f2358c6b10e1e1b0423a4cd5838e2d22367c6e70d9d334e28884a48c231bbc3088058999f333c02c46cd8b1a13dc23f828703ba124c2e582478d9a1bdc38241ff848e07fa31bc6fb0c6d172622385c88c27184c02c462d8dfa18b2668c61b0c1d314609e812e8dd71bdc37585688c471bec3114a158b4e0fbc62884a48c371bf430d49f3828603b403b49b1942a26c425089f28fd7186c37e86388fd31fac3f480768c27184c08986e50c61333e30886ef0d4933360268262999708641494bf18b7a2fc2664c2930cf210d21f4c3d305a60c221f0c3e10ade0fa2663c27b04f23182638c5bf0a5631c233cc6790d061aea662c5bf0b5214942f94c25984a1ac2627c5c1189d330e2de8c4e998303b40e746ab8dee1aaa65fc3cd087532f6364869e8e1b1a0c33c46d78dce1b5a2efc70d0cde0a3e2db85df0ac20a3a2f0c5b70bc132ee61486fe997316ec1474c2d8b76051c5fb829109b230b265bc3c5085932d62dd8147086132ce38186c29963038c0604caf89da15fc2204cad84ca0b12655c2f7094932a63638c5c994f0b840174ca587760e92651c26705893286198807698cb170c5f582a717da09e413d8c64981f0ab46074c9f85d632761dd8372981f170c60746438df6190a624cc4900b12fae2e184f1044e08a45f54c9b878a0fc264cc5c3056a17da64bc5070a911b8e37184da992b147c2f84c938b5617c2631c5c30b0609e413d8c63088532462e1843d0b060aa2302c6050e01315e2dc833d09fa315a305c60b0dfe172a647c22309e532361a080bd074d322e1758372991315c42c183e2990f1c3c3584c5d8b7210c421784d118b9178e2db85e28baf16442eb45d9855a170c2c885050bb1321628b85e2990716d427f82670b9e32061628c318e021c0c33f46c78b6a1c34388860b0c0a1bfc3598c308c0f181c3634c7f820a04da63ec59107c531ee0ba837887a30f3c1e8802e98f3170c15b85f8882f08441354411882e15d42084c77869a0d240174c758b6e168c28885de98e7121c29383070b5a12ba638c2b50be531be1058207093931b6243848b03fd1b7630586dd09b531ae26d86ff0e1e1b7235cc6070d7131a627e84490b9316dc61185c918231bfc30586b10e1a3042611c33f0a2e16dc2aa85590bba308c2164c678e061aca632c35118c70d3c0174c61868e0d0c0174c2398461aca62fc6d50e2531762af85dc98b71224245802e98b316942ee46978dce1a5a62bc7110c0a1acc386860b0dfe11242e4855908593156625870c8dab1bdc36a423d843a08f236fc6df09b5314e0a38b0898a31b5c37386ac8bbb16dc2ee4c4f8b22175236dc68f0db531363588c4b8e1e1bfa335c6e70cd531263728612988f0b34185428b8082022c1b480a485070a0c2b8828a988b0144104824703f9040e1e9843c8203040c0808584854309cc1504c4387ee0ff42c24c4183aa07aa61fc59905090b4602982d106820c221ccc39905a20c2261ec2bb0a560afa61dc34509e530e6029832b00ed30de24385bf0b52161200dc051003530d6103805103aa080200dc201003601da347c6fb0d1d30ce2da866f0cee182c30386ff0d7230c621784310ab2132c2e84c2f81520642616c56708651ba619a80768ce71bfc305866f0dd20a3c26b8568898f131c2668569051e1bac37b8672985714b41d5416382be058c0174c298e1e19ba613cc0d08e9309638786c0984718143884363875e0cec1b14be997d2110a610c3af08f1307e2db8519043a178c6038292983b16f42ec449b890a126a60dc63b0dde189a60cc1dd04ca08c260bc265046530561e68c138b820d142204c118b6e145c19f85dd0abe10b2607c50d17e11a0638c82c50c1318243404297828e0a5a606cbf50d81302e2e083d3089e0d2c21d4c098b820f4c227834b0885300e24282eb093d19c62db8c030c161bfc5ff86710c0a1c442f085e30aaa13142e54bff8522156c5ff4c078e2230163818670980716dc337870d052215842f04c01875e11d25ffc293099a172a5fec5b70d621acc30586050dfe1c442e484c50bb92fee26d87110dbf1c0c36f4bf98b1213f42e54bf78b72051c1494bf58e1e1c325f9c4ff0b9d2fc62c885d897df181c38b4bed8882160c1534beb88822fa61ea83d7005d2f9e19d82f7070d) (ReplayFast.packedGroup 6 0x1b826ebc10f005d1c3e192870e9bab1a1c3894dd38496038c1354dd181c203126e7c1131b9b18b431c4dcb8a4e13ca532c18f14c9372611182a09b8f16242e64dc58c3e18c26e1c223055137062ce85e09b7f051c6c94dbd820a04c26ddc55f09a210b26dcc7170e12178c2f084c50aaa17426dbc1470ddd365616b841b1b2936d62cc85849b5f1aec35c870d0e2e36ba6d9c5270b5a0c1c2544db18e22301414b4daf8bc617842698561052936b628c85e29b57034c0504da98a560ad42fc4d6b84e635ac6cd42a185560a826cdc2ab1b35369e0918c3e9b4b0cf465a4da398ee13ca6d0c5d118aa17826afc5271abd367e2cb849a89ab13542164d9d89fe17426cdc2730545366636385e09b2f13642184a158a3628526cac59902460f926c9cc330521364609e81349b1f01bc1764d8d82b60afa6c5c06f039d36262cc812307c5361e1f183e11b0b16541764d8389b210d26c0c3cb081d35fe1e583e29afb09cc1424d7b89961742632c15b18c935e629684f29aef178460684769aeb0f8c6b9c3e702860cbc2134d7184e616126b7c5cd1adb1c0423b4d6b854e088c1604d698642333e66783b89acf1ae438b85e09acb16742c48bfc8db3048436c4d6389ee16342e84d6184520f426afc307074135761a28cbe9ab711145f14d598b5214942f84d5789fe172a5fecbfd085a132c26885d118aa17726aac41f08ed354e2e884c50bb935465fa842d09a217726a7c6b9085d353620d85b29a970f341ef4d4998aa172a6a3c2cd06112fce1e68d2317e60bac19b842702820f9a6a2c44b1a260ebc66fccdf0e11329e0918275194e0f9a6a1c5cb19760a426a0c7090c0e332a69fc3cb07bd34f60c48ae09a772cfc59c838114d934e610581fc9a6f1c242e84d3598ce10b2699c2d90cf60162698c58b09211a9e35386f09a5f12c42d94d2d838e34ae5a18b3907da2b3a173c50b05ce126a2b4c6b90ad132f604680be8db303f409746d38c0a1bca1fac2ab054d0e2e19f83c50da61b646338cbd0d2a10d41c5818f07e934a61f786ab0d693416682843097e7142c5f94ce399c62e02693c64505b134961a58cbe9a470f3417583de9a4304ac68fc6370c05322e2858c8a9a3b02340604d1b868a10ea68cc445067a1afa68bc44717c534562228cd29a27112c688c4fd0ba12ffe2858bfe978b107c5e24d0f8a1a330a686ccb51a1731342e646e5875e1b92684c5891a0f13f42248cd91a0b31342e84d0381ca0312680c66f0d6d33fe2948c9299fb107c5ef4cf587f6109a66fc60708e933661e2844919a70cf42164cd18b1e14242ea4ccb838e11da664c33f085932de082812e99570cf42184bff8b2a2fce175849a97db087414a4be98a5217c234dc69b0d560fba5f3c0e30189285610b868c874713a41d1470f859a0c3237ec03319a11b362da86cc8df716ec66446f7809a33d237ac481142913262e08be8898f132426346ef8b6a2ffa376c5a719551b9e2e18bec852f16ec14b46e58a262f9a253c481094d1b8e2e18cde8dc3120466946d18b7e33620ffc05103fd1b262dd8cca8d7f16e465b46af8b6a2fca149c5bb0525124623f8490894b120425241e3806e078a0f0c03703c10b6601c82d885b700e416d409f8066027a04dc03301350276019809c814300cc050412b808e04aa094c0470251049e02381268157011405540af808a02ba056c045015902ce02280b28163011405841f7809207da0fac04903e907e602481f8822b00d408a42dd80720b72089c03502250bee02582fa85fb012c17e42f980960be2353c70f0da11a4e38786a68c031b94300468b8dca1a2a32ec6e50cb9194e37286528c3f1b9430f46298dca18a2344c6e50d251a0e37786888cb71bbc32d463b8dde18ea317c6ef0c5d199e34186668c9f1a0c32746958d921aba326c6c90c991a3637386e28d0f1bdc37a467b8cf61a32336c67b0d29197e35f866c8caf1afc32f46558d7e19522ffc6fd0bfd191637e86868c2f1bf432246158df6195a2b4c6ed0ad1136e37084da80b3185c02c460f8c2a0162306c60f00b1180e3068058802b180c00a46018c0200522ffc5ff00291c0e0a382910ace16dc14984d90ac2134c2ee86b38e221c0c3598434990b16dc64242918b760a4214ac5bb052917462da85d08b9f16d42e74bf98b6a2fe2218c5b9086110d62dc8434885b16e4216442f8b7210ba219c5b90865124e23f8492892b11fc24a4ceb809a33aa628c04f18a133762df8cdc996301346584cdb890e336a554c3bb1551312e2838c4a87d3014c1f44c958b7e325264cc52b1931324e2df8c928baf16f42eb4c6f890a31ba623c053188d31fe0278c7e99f7145c62c41038b82040a150c5c305410e6602983989883081c62041fd80a207f2100c051040108160288204861b014c186430b80a60c2a184c053061117d62df85f48be716fc2f945f78b7e17da2f8c5bf0be117e62df85f88407014410141eb807e07aa21fc5c1087d10f62e0843c8553170c15444438b82110a21dc5c1087511062e08440997f170465f42d589120b52061c04d0185031e02680c6895f121c2574131809e04c2099c04f026504de0278136826b013c09a40c5809a031205fc04d017d030602680c0814b00ec052412f809e04ba24ec485093912b624384ac8957121c25544a9890e12a20f4c03f03d1)) (q (ReplayFast.packedGroup 6 0x184400482d89e5f09542794ea583163a92796c62f1c053cae07280c28dd308443744095812a024c2794f2984ea00ba793c02d03d503c607883c09e4b0e5c07283c09e4714841a08f218a0e13ca6b8c5c31ae13c7e29582b90be53c7613a827718ed3c6e283834115523c6612280e30ded0d8619d83609e2f1224243857f0ae6103c185c3270615306e76080f9183538863118637015a002c093426180de388212cc26109d609622c7c5090b1d3c5621f844107a611aa787cf0f03213c4e0708d1c9e230f4c228843a9e1f193438b4bc3952a2f3c1c08bc29e1b14742544f0b85ee12cc37a4e9981ea3a62784c5030939382e038806d039d022e184808b061904360868e0a9e0f0d6c601c07b1e0d142e2858c029e0f032c04e4f0583a207d2781c2c906220b62780c07f1d893a060d98e809dff0c9c1ca83089dfb0e740d18dfa8c430d643108ef09c0f04f47034c1b9836049a77dc49909853be619b84269def03d41f58dcc9deb068c0e74ef386da0f02778c0d706b20272777c0d706b63bb603e809c9dd716ac22d8eb89dd30f342204ee7828603840e74ee58286073a74ccdcf1d313b8e0a18ed49dc306640e74edf830e073a76ec5030a953b6e2f685fc9db304f42134ed7879a10f239bc7390e6e01da76ac333084d006600c801f00ed3b4e00b801d00ed36f60d48dbc9da30d7c04e4ecf866603bc1e04ecd859e0bb2765c33307260fec1844ec980960b24699408b8a4e12aa044c089011613ca6dec3ff1b793b1e24c82ec83ab081c0ea4ec5870202b2761c18f047202aa760c18f1bb9184e01a86129d7f0b2425082fa997b06ac65e4dbd827a36f275ec3cb08313aee18882c905f20b6432286909d7314a42fc4eb78b12172a75ac45b1b510a3e10c828e99ff116c67f424f88ae10ea122c245049e13ca11ac3ed025108be11784cd04693ace09e83ff026119560e886570caa078413381f48c1f012418b84a10c1e195c0fb4eb1806e011c1918c489b17050c6c58e1083c707440f14eaf873a3472002c6891892001417c4ead81f203ec2b484329d570f04754c50706f53a9e192839d1a8d1ba607886e89d4b01fc0554ea3858626ca750c08d18b537be0668dee9d3f013c0828c5b02a204ba74ec1c7100d3a6e066892a9d3303d40934df3890a122c6f94e978346098a74ac37f1ce93a46748860c9d27034c06d89089d2318b408a4e8f810a030a73ec3291cf93a360658c489d17123c4c24e898096011c4ac4e878ae615fc2438489082a104c1c9830a9d0b284c2d88a049d070cdc26149f593ea11cc23889fe93eb27dc23789f483db1214245820f03d93a061cb8dfa9cff0f142174e7d890e12241fd830c9cf70cb41764e71807a39c273cc0590cf60b7273bc98d058626ea73ac0eb078139ce4c982c3137d28064f78a0107da257a738c0ff010e316a737c5fb1929163e2c78c1c9cdb05640ab802e99af335c1624e6b83b609f20eac1d503d1379e1e28de69cd312bc69c84a896c7127c107849a946b28d45a5822d16c5399e1df80e706f1318e2c18c629ccb13c411382290991357e1a083bb1abd398631486489b6b0f2c6da45538b4a0f142a94d499a9217725fec3c51cc1154e2238bfc8aa3154c26e85508ddb12043764e638b0610e45f582a89cc3111c72fc5d1189a332272ec52908c231e272dc5a1088e107c2e88e598da616ca72bc4a50b660bbc20d840e9cab11442fc4c6388860d446314e5387a6103a728c3070b5a103a727c33b070d393662a8c8489230b5c2484c038b2a300a353c5b30d4e1292725c4b90a3a1522724c33105d9391e2238e4599921ae438485ce9c870bdc37a4e41843232e271fc4b117fd38f60ea81fc9ac3160c7158d61054d38ee1e584269c73050c71bc0ef039d046613b8119050938d61e68d889c67056c60a4be589422f9214ac145052938c617583e69c5f056c716c3d3182538960c78dfc9b970c3418482d11b95042609981078212041c2c2437d9c4a180a1bac37d09c20dd2715c279044e0a9a31ac3110592044c31a82d89c5312840fc4e27800e0272330c66d0cc1389631b8615024e07d40c38237017d388e0698033008e03d430945318a7614c427944978662141c24b46418a06130a2cbc597093d0ea6336864087470e8c1d4465f8a4a17e2134c60f0cbe09a2310c2d90cf61882710c06b084d387e03a8071084d38760938011802207d270dc635022538661e6815508792a9e2948aa69c2f15ac2ba83e29c2b14ac15c85f69c2704fc1f146358cf618d2708c143084d383e18b86108b27164c60e43db86ce0dbc27943d987b20f6c2c24497892e0bb26f6c0df1bd9383631786269c17042c2c24e0981ea044a703c401084d38166e281129c0703dc08946518c2a19426fec07b1bf937360898dcd0251380603583c09bfb02b46fe86249bff03e40a681290c76191a6fec61b013937ee04280df01810a3e5fa8c29051d37e62dd855d0d1a19d438a828e8abb15742b28df78bba37d66038cb89be708340f64df1888e36626f7c18d1bba03e4313863b025132860208ca08027312402c863d0cda04ac00982f89bdb02140524deb857a02f415f4de987a6104a6f3c5a1083e0fba6f2c2470921378e2b08cb89bc303e40934ddf819e033458e4ddd80fe02b26edc0db01a2298a6ecc63b024d1b862d18c7518be) (q (ReplayFast.packedGroup 6 0x315c6dc85e10d72157c68a4f458d861b046338bf51a2a157c2f04df1812a3d1269bcdc51c1132a63638ca91be2178c35c8555098a34da80ac2e507c1404e54f818d160134d628b8d3498570d2c6154e1d8b4a38727bec47505de3df2808c5050bf6330a807c3cd049d3e4e0aa8c14893b165424e4c9f8a060d0464f452d844214b270ecd671a3132762a685510a0a17f2120c20903b209040fe465b8c76196c70e46e7868232722b4c5b91a320f142b446499f261b9a300c6010c92052a7b1c22302a63d8a806c5071e7e16046638f9c85131664144500b8556048c6bec5991af940261dd8521192d35e61118d78a00f0f1466450058132305a801c0f50c2540061e58d889fff0cf43464ffd855e3ea27fdc6d30d393fb615785d69f3b170c7ce452d8b8214b261dc5c1187538960678e249f2b16ac7ca43778a0e0dda373c2ad02b60a9c2b88fed0dcd30e661c8077009a0e8a1bec04906f9329e2b88ca69ff314146614ff78a0e152a7fac4b917fd0b3e04882ce9fe70ccc1e04f7f8b523dfa7f8c3bb07413fbe63386be87e7012c02383f2985702f46154361875e0d827f6c4e118393fae36184749fd30bbc20d8f789fcf071c5a14dcd81ea37327f2c21d19713f2e2d68fca9f5316447d44fe389c22fc27f0c2cd05d93f7e20d8d889d2f069474b4fdd8a420e927edc3331fb309841e04e4f875e393a7ebc4470896214a248c54d06e612c42484d4d8b2a2ffc17584b11a9a0f7a6d1c5211b453f562238da09fa7141c1de82e50a9a0cdc1f04f6189fa3d827e8c14518293f3e20d83de9e770cbc1f3428b84c20a2a381c703180e3cea7e6c4130b5a311a7e5c30708313f2627084e90a9512ee28e84ac860312ec2d6851d060212a27e3c0a302a206027e2c0a3068e0de209cc13902653f0e2668d489f8332e465d85d08cdb010401d837a802b19b400a44d58e0a1bfc3758c8709a93efe08381368dbb087436e4e5388a2394a7deccbb19713eee2868c1c8dbb146c19d86dc9ebf0cfc7af449b8a06126a7dcc15906a2110a7dbc5170bb93c7e07080c08beb16ac78f85f4820705540814fb597263ece2d88b9a9f6316ac2c245f58bea30f47c8443f869610fa2eac5050bf6175221fc457087d040e22981029bf314046fc4faf8a3e17e27d6c4f1088137e628b833b1bf139562d58e54826304e40984bfb8a222fea7d5c2a90aee17e27d4c50518393e9e25c8db29f4b051c6d7842e9f4714841dd854c9f4302f45544f9f89f6125226bc26d1971133e26b84ce9f3b148c6474f1b9e36312a7cdc5bf0a56323a7ccc3451e2117d62d584510be93e5e54b818d15f12fa622a8be89f2b117c2fa4f9382b62faa7c8c4511925399622c82b702ca39927c7c5ab08be31e27c6c4591f1705546fb4f898a0e0eec7a34c8d8a3e11841dd8c8c95b729fc56d818d16550dde1dd834106ed3e1e0dc85ed03753e067c088469f0b0ae42308eb89f0707140be4f8190063dd44194f7f8a4a12a27bec3ad07453dd62d5852b1ee93dee230865e9eeb117c7ba4f798b56103a7bbc52b1eeb0ae42fc4f73868a0de27b8c15b04460fd27a5c4ff1aae099c10b8f4b0e0d3dbe2408513067e1a3260cc5030a9a306424e467382a6366a263c4c70ce6172a7b6cc291ecd3dae27685849ed33ca42c24f6789ae159465c4f65869610fa1fac27307e93d8e15982a49ec30cec3464f5f8a361a3232ec05100a612ba0fac1f50cba18f27aec61702953d6e38783a09ca716ac7294f5985862caa7abc21d05253d562cf84a49ea71204289868c9ea30f4c2c24f4f88661364149452d8a5a0d2c2794f4d8a1a164a7a5c66504653d2629285a909550e2e17b838b0dd91bee0a3833f0df53d1e1a083789e8b04340b34dc98566372261dc507187501ae038806b04d53d0e07480a4859f0b3c1a94f41867e1b7a732c2a909d613c42fc857508850dc61b4837109e5370e15a8dc2996313a42214c91992213c421f425b84b632c41314c6f98de0802631ce6518c60aa20f4c49f16c607a279fc22305660aa269acc59078a34d438840b5816a0e8a098c0fd02610fa61f483990881350e34e86ff18522fd42c684f71a860a4c2b084d30bb90f5e1ea8e6d087a10fc1eb8351005d0f561ea834f08753cf601780531cd13cd637f84d31e693cee0a385e30bc2134c268855f0df53c3e19583089e0314640548f0f0bb9341619e84491a09199e333870a9d5b0f247564bfb8b6e2fea002c31500093b261888ec89d870c8c3084c1b831e306a712c07f1d8515760658e24899f133c2ae4bf38b2a2fca734c5251cd13b1e0688f009d8b03447624ebf863a3afa6fec0cb1bf9004e10780129a070e5c6814593855e164a75ac3311d8d093e1a5824e9d5f16ac75a4e4b835a3aba376c5130dd938f62818e4a9bbf08340f54ddb81a2377a691c0dd1bb5168e2ca8d22894f168c25346d18b561b420ffc20903fd081e1038e3c9d1f037c747465f8b52197a79cc50d17e1351e1928d46988f0c946234c41807e3102734c5a91cd12fee2408bfb18e93ca613b8f289e6f07340e580769e6b30a465c42e7897e0b9a6fbc345087d133626284cd1bed3bee17680290149004e1988efa800b012c1f68013000a000c31e812a9a0706cc6814f33808e18426cfc1e91b3e07aa68ec0e5072e06b468e4f3189c20e9a004c0390d06) (ReplayFast.packedGroup 6 0x239e276848509be12241bc82ed00c2418c471c11b20e122464b38891075a13b424284df09120de4176832f08da262a448c17313010a9e27682ef09ca029c1d683a5008215fc26f848b0912051403f844108da0a9c225844711c61f3c1bc8fc5005e03cc448817913a224fc76248918b02369c44842a78afe13b40a2844105de139405383ad074a0a9c473907911210a9e236857f09da0514220831301a211141dc807f028a13b417784e5014e0eb41d280d10d421a8c311861b1d8e02740c3814713a20a9c481890f1226237e2f68468854f13bc2c0817920de0a9c46f49d1830e42244c5898f134b0ffc23249858be6118a4b5c48509120cb483a424993f20e044f74105809e041412449578afe15b41f1493f9cc2053238ec71d20f924962b9857f120b013c02984148e3b27441f589e3090e39f41ff89db1d12255c482804d00a224944d2893f130a3d4406689dd13ca0c5c250871d0e66180c851863712d6278607c812893bb24144e1c05f00c2412a49fc90500a2269402f806113c6278473e89db213a24fc276857f09be121c2b6816902ee110460e89df0942412c4f24905a13a24fc482898502ee270a42acfd710a9241684e893f007a046c62d807913a2278c1ff895713c20fac7a889e712d603e46ff81290c72186c4ee890501a6111404e49dd93a2278c1ff895707d63d4484e893f007a046c62d89e712d603e4094863d0c5240a42118e7d13b602144928ec71bde3a544ee49e7a13a279c49f49d1a13a24fc4e88caf13cf05c44e149df8fde111c3fe49d193c6277c23389e70bda2742851c9e3035e27424efc9e313be06944e849df930a278484e893f08e211bc4ee89df2143050476a4f51a13a24fc0c4818d12d603fc4924c6d81fa316a07fc04d01fd0926245848900763d42104c209049231b265ec24b1979427e3168e02a13b0444839509b8336073a84cc0490c19425e076906d827641b2849c16901fa424a84ac4ed09be0dcc6f65093809e33ba848c15118b5423e06680d9123d41c601e9070a0cf00f48335089a11206240c58916a11b1394277908b809a01441314ccd890e122c104820082c3058402884e509de0acc66681618b020582844c94f031e246207fc03d0916122404680ff005d364e0a384471b253f0610c8fc0a10f254c4b084a112b142164c78947121e388c4af5081a10227a283fd07f130d280e18b83151405420e2bf8d88a10327ec25089a8a0ff25f4250899082c3058479f507d8afe15b41ef49a19426279c24789a082c305740b08c5aa0f70cdc108904aa0f316041578da6a0ef23e44bf822d12f526ce19b904a932f0824636406d80de01b48254901932e26cc1168900a0eb0db417650738afe15b41f3440193da11c44f4430d890e1224200830c9d173a2c4bd507182ea05a4677502989da137c814506989161224834506f89be15b40bc8c1c937f26844df822d122541b60ce81cea0d7082c63650699cda32ba833c171023605ec6775065890a122c6ef50638afe15b4830c32f07c5417e00581129d430414750505d89fe3ada82dcb4717ba11cc5ea4f3189ba3cc25e8c47108de2f4282cc3cb18f935961e28d64a0af2f4c54c8381178d41565eb8bcb07022a7a829c5ab07a639921d5c34b075534be6978bfea0a301740309051084d3fae1d78feaa0a316ac1e58e649fd7111c7f58c670c0a34542ac8d10a09f073c534c1c714d132962908053009a0d04652504d80ba01842134b3b8a4a16a432e4b35831a2cd41c08b3a94b30e0452c4e65809e014c20c4cb182ca39942bb858319611bde12286f68cdb0fb458045df89e2138c336423f8b72391c2b18f5e847708fc269823a8a3314642ef4d11889234421d5c5290755129e63a8c5f094d3dae2ad85ca9ed316642e084ed06a23da2221c5c11ed6110a7e5c34b08aa32fa145c28b02f9149e24385ad060e149c7e58585095e041c735502981460dea7b6c5bb0b961c1c37f8f6d205131ae23f84f718d61a72825c487090a130a824c2190bbf177c824855b1be941262ee85550bbd411e35c87170d761c346f15045841e07aa113c279044e0aa2821cad7031a29ea820c2e307cd40fe19f84309f87081c24e4f51810e00ba6b3cd6708613cd62e08f508c17159c2ac84d3098a182c65c44cd8ace157c2ac84cd1f863cd42e5503d8b3200fc01e8286a07732ec7f2429584da0a5281cc2ef1bcd3c2e2898f0a9fe30d047f850378b3e236264bc51f192d0a5610e8294885f051c2174cb1996217e281ac4b30dd92fb63648cbb0d39192e0a3833f185e192c6338c05086a159c5f64ca38b420bdc28986a69863355c6188ca2a0672cac818cb470bda2d1267bc5a119ed129628a84a4942b11fc50a46dd8b761b7272bc1d70455152e2cf8e5681e31524078854a9e270654789502f89620bbc7bf46a789661a9a816c521074135466438d50942b13ec50a430386060e827d6c15b1f5a0fd220bd0091f12312c07484169bc7178c2f084d31bc540ae22c8f76a05308747af442f885e159c6df50278c0e19da6e7c0f51b9d409662a869c8717169c1c55023838e320a810c5231875407e1a584429adf071c6b7453d8a7a13ca80ec5071f39335e364826719ad34d619f8d349aef071c6bb501b8a520e8280cc1c71841405e2c8850d1e720f9c0bd837a9f9f3f3c23a4db9888a)))) (q (q (ReplayFast.packedGroup 6 0xc341f1428193220a0483288f28503121c4c28987062e25ac47c8033090a122c83281ef188225fc4be80d513020a0449c81150c5a42620f0c5b1131502c605780b11325027e1ee848509120bb41aa88f900822634318861f0ca6027c00681e0931b24e40268e09129e3a840be40a192d60cb42a2898d11f225fc06a848509120bb41aa83dd1272028430e862f02292636242848b208a41da4b4c2ed083313b426f8e668493122c244804d010a0922058c71d016225a407781431dc6073c49a85730afe121c0d1819b083226161ca8c4692d30cbc1ee893f008213b426f896906f10926124802e92d3039c27284ed0afe160424584891c2224d40268085005e0924060816b021e0c341ff83a0849315fc2c0819b032a043a058c71d01623a144a08489090a0cc4176857f0ada0f8c09f80ef0082121c26183bb00be311c47181cf0492066c78b8a01116d2506198889189da15fc24284df091215b41768c7b07c502c60588891126a0cb4077837f090a1224176857f0ada0f8c09f8487188e01040268249141d2246058848706fe311c0a180ef1dc6064c49a455d890e01340288927126624bc48e84a113bd064e2b9857f039e068c0cd841881630dfc02084ed0afe160426f848b091202c41ee893f06f224d40268dfb010a066c0ca8dd6816324d4070857f0ada384c0e781a3141d02be38e80af032602c2124c57309ca15fc0e788e7033e069460984151309064e38e80a70326224c2bf856d07c6121c1bf8c470aba09223a8c9fb070227c22aec57f09be1214244832f05da13b41bc816b0b021104448810f01ce050c020848b1f8a00bc02f80510aba073c0a1845f084d157627284ef090a121c2348e970986276c64e41938e3a15742bf856d07c6064c077896b1282017c242848b03d615fc2b683e301de050c0e781870ea206944af8e99128d1d462c0856d050e03bc846805100be09ac3a889b50472268a4a0c57f0ada0f8c0a180a7008215cc2c0857919e6239e0ff81ce83270cb4077814312d6239c0c981ce91cf013c0a180a7008233bc708812d039d22460cf89a48abb1c744b580a70082424c38e83dd090a122419682ed06aa25ac243837f188e029c2b984ed0afe15b420a855d0c3a300c483890b11ea24341f6890f02d2110447b846300fe063c6ff85d5088e1f94471455d8e3a0f74243837f188e1574500857f0ae6105405388e302461dc22aec63b0c5e0f742438c470afe15cc20a896b09ca13b40b4844108c611940d285f30a82061c2ae88f7120e278c47a455d808a00cc06589d50aba3b0c4f8455d819600cc02288908163121c1bf8c47130e0e044c4898f090a122419682ed06aa25ac47c8c030c3a18bc2bf856d016224e41f1817d1c1236f44a740b192d623e4065803300820f744c5831501623ccc4a740b182360484053804f1d3e33ba057c71d090e02bc0588987188e15741c9898e8abb121c62380a709ca13b44c483a71cfa262c153c46d131902c638e8485091202c4196896b05da0d5415389071bfa061c077855d12b204ec0e7455d98061874317855d1c1225b40b48940854f0cb44b580ef014e0104153861980a615cc2bf85810af215b4677811b07c60c3467942a780a639840ffc14f212102c638e80a71126029c058896902f22712058c4e509da15fc243856d188e0e9c73e83e2815f029c38e82a70c3202bc05881ff112705d447341ff815e02c417789d309da139405383a50b02121c245856d11e607fc8409065050e224a479c4e509be1532058c57f090a12242b6832d01de0bb41aa80b11bfa061c4798ee507c523ce058848509120cb417683551bfa061c07780b3827e073a058c96b008a244418b80b111fe033c05988f30276064c71b48f392d623d40b4900311e502ce067896b008223dc05988f5031e3b04313862f0c76278a059c0cf062e0114053804f19de03cc07e861311e502c64b58911016225ac0778041016608dc4cb88fd0942240c83688f71356029c2b9857f0b0215e4243856d121e06943998cc1027e33ca058c96b0162066448740b392d6029c02088f7135601fc05986270c5e18ec4f188f5009e33bc07980fd13c926ae077818f120641b447a40b181de3982057c0af0196033c4ee896b0a8a23fa057c48509120cc41768355135618743138c0313ba03bc4b5854511fe27fc05780b100fe061c47b8e618afe15b40e781691c1f050c1f149ff846e08e483588fc93571214244833105da0d544d581871bfa27744b589e78a82244a4f1ce0901f223cc11a89e2935718bc4d5800b00f601fc4ee896b11ee05a44f2c11311e526ae4d5848509120cc41768355090e02bc312861b013a277407781cf00e2130a4f1c3dd121527764848179138d26ae242848906620bb411b906b135626a411c89b70422276e27684df06f2039c13549ab846e41ac4b58545135600cc47e823911fd26ae4ed80ef046e41ac02288911dca26aa4edc0ef008a08e42a288911dca26e2448c3150c211866242848913120cb44b582ed11f20d54019807b0196027430e86190c4602bc11b889120d625f411c854512fd22460228e0f13210a9e44882a71319224615388910e3927464ff83ed12b9224605383ad1122239a4b4c0a711cd22460bc89c8854f029c1d6871d054e2244473816b02f225a249fc57f090a12242b6906105d9) (ReplayFast.packedGroup 6 0x13b41bc812f006a0d5402582ef0c1a0c5c10981ed050218743178e09063e15044ba8a0d1b7a047218fca0f12c636f44bb428180ea1c7405783dd127e0d5409784df09da0de410981ed013e12142458c031b560a042a09045137d0a064ba89331a3a2832109c9130a822442082c075013e1c744b5837d0e3a02bc097807512d6084c08282811c0618c4197830d0802012c01a831f13ed084e38e896b00ea04bc01a80af042618c420c89f712ba011c5038e7d063e100220cc71d12d601d404f837d88e20b0c4db4213825e01d410984711c12256a109c12f1c122572099c71d015e04bc03a862d1c060f7449f835502663824109896b050204144ad847112b90a0603a896f08e225c2109c0af11ee23d46de890e8267186c316813283df027c03a80db01b226da097c09f0e3a02bc1ee893d058601d2058c0af0e3a121c0978985016225b2097c927025b39f449840b1890e261468e89ee813f1c7405784df07ba24fc276809f06f2151403a81c50082121c058804d130a04bc68e8ea1141a27bc18b9084816304b4058812e83db034c7018dc51dd904be38e80af07ba027c7c18074825b137c38e80af07ba24fc276809f06f2151c50740b181621c7405784df07ba24fc276809f06f2151403a8e7d1b7a04b44788933124e245c18b8e22825b02c438e80af09be0f7449f84ed013e0de42a2835500ea03340968c030c3a18bc704854712c504b67448911120e23d418b9002821f333447e40b189be1c7405783dd127e13b404f83790a8e252204fc71d015e0f7403a896b03da027c0b9871d12d602bc03a810f025a11c44978971140e380c73e862b0802188c058412d80ea1c744b5810f0142027c0b980af125625bc02289f913fa39f42a1840113f60c5c097410f80ea027c0b980e90e3a25ac057832f07ba01042bf8581009a02141048c5b01e6043c09e830d00ee04b420082110426184c189831713f5027e03a81ef0e3a02bc1ee848b090a377c04f81150c62084c1408471140e39f44f6804b063f0c4c62442818e3a25ac4e34249862e3122109c1c900e907be03a871d015e0f744b581ed928611c44a241e181c632f2099d05f013904be07b86128243013c63640b183163b1a057c0750e3a02bc4b589f4815f02bc244871d090a0cc4176807509da137c1bc8545016226e423789ba816302bc38e833109be121424482ed09da0de42bf856d07c6046c0908041025e1c740578331090a1224176857f1b1207b426f84ed06f202c403a8545054e0d542438e870e1e04cc2a08a04826704cc116846f133904ce74486fd062a11bc4f640b1849201d2057c71d008215fc2b680b112d60f8c090811b015e04be244848b009e00bc74f812f026633bc05c81b31e2d02be058857f1b12121424581e103de01d4243871d065a3a1c38782131d1225ac124871d12d602bc03a80cd090a122419682ed06aa300c308861c83c302c42bf856d07c6046c03a871d12d60cb42438e870e1e084c12481e100ea034c01984870e3a0cb4743870f1d12121424482ed06aa25ac020848b009a00bc03c8280854f036406988fe8503183430d809d0493242c237890c8427280c4f5832313e10786496846f125d04b60258049134d045e4e889ec816327d403a40af806e00cc47d40a181b63a6a04fc035006e24ea03ac71d0162027c05080af00ea122c02680e1022e04b409f8485210607bc02084870912078403b811b042600bc0e780b70409078603a84df09ca0cb42a64075822e04b42a38891009a038409f80410916122403a826b023600bc05b81ce825b255c08bc0e10286045c0e7411d92c20c5c4ac411780820f7449f84ed09be121c0cd81a304920de44c28e890a8e27bc4af8a0d128e243c4de831701aa400a06fc1a1034617e2057c0a1013e02bc38e80df022e15fc2b68e0e822f045c48a81cf030e04740278e99122d047608b81cf008215cc2bf85810af215b4473812d02f20474679412d927e01042bf85810306028c62d810f023b067c4984117890a1224037896881bf010426f856d112605dc0b48caf02ea0cb460e88e30c321572050c09f01621c7405080df0a82224a06fc71d015e027c05089570662122424282ed028610640e78923034a24c2050c71d0662121424482ed013e010427684df01c2028406f811702860de412481ce822f1c7404f80a11281037e19883dd112102862a080b0813f02c4057871d0afe15b448c809f01be150c08b80a107c5045e38e80b1015e246406f809f0662412c4bf89390912121419882ed009a010427684df0916082c107897d12f60de4042802f01e6044c32a863281bf1214244809f06620bb4026804109da137c24583dd131604b44c48379063e037c042802f01e603f408b811d129e32840f6820b042225ec4be897f006e074406e837c825b150404fc12d0a8e0cb44b5828112f615fc2b6907703c2027c1f141e193220f740f0412d825a0f744c582a7131104b64c88989064224e409688f901ae23cc140897b041225f402480370c1a18b43298e0312cd194e0718cbd130504b64c4865301ba25fc096824b130504b6026848909160104042802f01be15fc2c08e8f017e04b40ff810e825b13942768487036604b47ad4653932226241908653009a12242458041010a00bc07986131271194e2bf856d0096011c4c3894f064a)) (q (ReplayFast.packedGroup 6 0xf96018831f0f350e26139903c861b162c01e80410e261a1c1864031867a0df427c8017046e00c4222841907ca127c20d841f0842150c28b83af190a1c5438887170d2e19bc633860706c60e1c1c484311842034c0258ea50c22189a2a1c03d00821f543e48591160d127e1f280170832111422182f90fa9110e6008c0d19090f9620c8445002e0df42ce8065007a0104034849f0bc23d1422187130e220acc3438c671a2a0f0c2ef84b1096617441f2841b084e11dc6d981c70e61127e24f84438886005c1be84190b3a178438987110d0e319c6028d151a320f0c2b385df096212cc2ae85428bbf162c01e80410b66106c1f285d18b3216443bc455d9b661e522a1ce41114d127e00b859d0bc2088c222833d0e22319c2188145055209cc3b0444388320be43a6441986fa005c27c859d0b163f521bec4190f410b762ce803d008216245fc87050dfe1a1c64385b319ee106c1f283c3079a0f2c68a87da8077005c2ed82f90bfa0be43d3801705ba16242ce84b1007e142c01d844306fa07bc24f87d086fb00fc02089a109ee005c291837d0f9a127e28b8d488887162400b859d088613dc7ea4443802e1f440f785c8807700ec020837685bb005c291803f0a160be401d804106ee110c0f785890b3a00f416e830d861a16ca16ec589007601041bb86f30de218145fa85d1088e0b742ef856d187632143e644438b3a00f402087f70faa162c64287130d0e16cc67b877908361f8c2cc8b0685f3019401e804100d2164417c4017802e0b742cc877e85f30f8471d83e685bb019401e804100d20b7417c4419807e01042ca84018a06127a1bec5df18750c961e6803d008216441f3431f80ca00f4020806907c2302c213430d88360f8216ec3cb05b90be601e804107cd005e00b82f90e450c2e1e583e685f3019401e804100d23dd416ec42707c1097e1e28e4680cf13f46824063831e2b3200bc187002e0194031803d0076010403483e10036073c21383cb07ce16441588184803700f40208599207a160c1f340178a560194031803d002e0104033806904460ad41f082dd18e236a4213845b07f6030412d825f0a8612a400d42dd807a0104153c56b0aea0f9a140cb0514ca2b12109c1c715950826087863c83eb16ac6f441ef89ee13fc3a541ed8b12396a0c9c4550181057627f8fc08267162c353412d80a2013427884e904c504861928fe0823b057413d8f3e821f00cc0228e8c81e7116c728405780aa015c0508175016305ec4c0405780ea0b5c2bf856d07be015c05880d700aa26240a180cb125603240e781a113a502c6064807505ae13b41998eab0162015c06a80cb123e0e5c4de40b180ae032c06480b101e602fc09640f381e61514666810f1266249c250891c81e7151419980f3021f050c19981931c2103ce03a8485090e24cc3d288d30f46123c4f9820d123502c602b80d500aa25fc2a38992815f01d416b907c80af015c483807505ae15fc2b683df1cfa243a02bc057014301d416b907280af23d402b83eb07da243c48580a111e20344850890880af015c484890f01a223c4050c05511f204fc0648ef480af015447c8075059223d402b80a111e2033c47f8545122205a447b80f9135604a431e868905fa128408740a180aa23e403a82c911ea032407f88f701f20284058837f00ea0b5c276857f09be15b41bd8ecf07bd028609f8ede80ab015c064807501a6033405780551d2623c42a28209122223f405f89070592128405088f501e623dc07c8189023a0bf41d48128823b02fc483807505ae13b41f6890f12160e5c1998eaa81e7347448740a180aa034c05780cd11e23a4c481824b1a06243a02ac055014201d416b909480ab033402a80af0a8e24d2058c057016102fe1ca81ee80ab01542b6807505ae0134738857f07cd0156026803b010a316c05782090a8a122c2428ddf00aa03242c0811d017e030c11b824b0dc607b40f780f302422662079c0f300ea13b42bf8487129a25444a98959210e07441648e29114e1104099865883df121c244830a824307b4042803b02423a044a38075091e013401d808518b603cc02b80c9014a0d5470d82dd00e907b605785450a8e284a05fc11d009a00ec0428c5b01e602bc2a2848b090a377c1bf8397072a02fa099c0750072121424381d1091e17fc0a488ea817f16042b685730afe110c057820900aa032403a803909de121424389af133e25cc4af89ef141a074405f82c9091e128475f882f11d61a440d885ff0552052447040bf830e02fc12589d6823b04740c381891bf60e5c4b9411d815e0214026803b18b60824064811d01860dfc1cb8395026626ba058c0b1025104ce0798127015e18f434489ef00ea3afc2a28a0c825f0b2417c411d810a013401d8c5b023a03cc093411d815e092c11b8209091612146ef863f0cae266478289a2820b07d409340b18c7a1a2417c40af854e423c026803b010a316c04fc07505ae15fc2b6811b07cd01d638e8075013e02bc153896b03dd02be08e8105025e1c7405783dd127e0d5403a80b103da243c73e8906816301d438e80af07ba0414099863909be24fc2768379025e0d5424380b1042603d4704818d0c6204a430f83eb18061c3c48342138e3a02bc197821313de0c344af42139cfa25646de896c823b01d438e80af07ba041409984df127e) (q (ReplayFast.packedGroup 6 0x35e21c5c513071504be188812e83eb11440fa462d88ae30aa30cc0cd1d49179615b8cb0875711541d545df8b3235c22cbc45120a51246283849089ab16e426a45698b723ab2287c5990d9910ce2da8f60882b16e47af43b39eb22daa04ec33519e900fe01c8ec8800f0d64004861d013a001c007803e83a7013402981d307460ecc233834b1fb90ece3d5804d00a6074c1398c0b082a0ecc39787290b3a10cc39a85930e4110ce62b8c750bba1ccc287844c876710540e98c0b0f560134029827308661efc1d9844b0fe2164c3b943b380ba016c00f801d009a013c2b487f10c5a0eca2b4c59d09fa1b8a219c41503a61eac026805304e610cc2b4862d00ba016c026804f039e17f42c7cafd153606345a34569888a111c31687c4886715a4219833d0f12051c6d78cb488671eb40a38fa51b5e365c2194569888a1c0c3d6444d8b5a1972221c2ad0b1d105665281d28767059c827427389ba13841d241d383a61f6439c859704e61ffc20a87c7068a0ecc64587fa8767074c39c87d904e61ffc20a83b30f8d10561d7844b0c310ece0e982730ffe165c1a28f150e9e05140ad8bed0f6909ce0e981f99ffa1e020e9c2730b2e008c030879303a6179439482ed079a07e42b4846b082a106c22141f98e52018401182ed08961cd42c883e702461c820e9c7930b2e074c1d983b103f20d1478a8659089a18cc2cb83451e2a014c021804d2006291c28385de8c671e4c0e9859704e607e41a28f150cb211341d883b308e206342838f73009a010c010805f03d629bc01b8c490c6205bc7048a4c889b113423886328cb305ac330463380a601340278a5107022b1a226c053009a013c52c8aea83a7018413980230bca0bb43c9861903a6165c0278633089a2b8a319c06104e6008c2f282ed0cb2074c3c9859700a6063464287170c0e11ec20d841508d618cc3de444d8852014c0278af515d20b2418885fd05b2171434186bd0899179613987930b2e0d1478a815b028a179434c87f90ce21eca34cc7a9204a3212330c5071ee519661398597004601340308a9108d60f4c32c8a8705da304c2838f73009a05cc53c46598b2e0134548846b07a6013c52b80531516074c16b81f918260dd40b78a4b06bb03d431a41f98f1a074e3c9851704e616dc0298051004601340308355075e0cec17686190cb233945488a8b14e624a454386990cde11ac1ae82c906221b7c38a83eb03a636b463a82fd0cc207e232cc3af009e196432981c7159119661d7861906aa017402d818d0d2219641af81cf16651a4602d801d0149196602e805b039e289a30cc04d009e18622f2c597068a143478a8f7302e63ce2139c2730ede165c13985e50cb118665788619151d196632c876a8bcb09cc2f2804d009e112c1d78af1151e186439046899c9a344a30cc05d00b6014c34842738e4a179430c84fd089609cc02e805b00a601340278689075e2bc45478691839e2cd2344c7af00ca173a30cc5970cb21e32139c5970d2209cc3dd86890e52017402d861884e709cc2f284850b2e014c027844b09fa1a9c39586e508d61f2c5e38afb0b4a0fb46bb46e58b323cd42cd86e38b123682353c5e50896165c2b4868988d60f4c7d645e5890a165c02687650b3214243eb87350d1209cc34887c5075e0cec7b8875b01522a442f2846b0b363cd2348c597068a056c78a46898eca142439a87d700ba016c029804d039e071c15f8aca8c670fb45df46198ad218cc0e786188cb30d1464545098a12164a20ac3d300a6013c6a5856b0829177e0b78f728b2f11a42ef85968cab2bb41c08af28ca7017402d81ce8bbf017402d85df039e194c39587cf0fae071c2238b448ca715a430c862f0c670134027847115220634579462f8e5e111c39a45df80ba016c0e785df0f9e1cbc0e386188bbf007c00e804d009e177c39581c714d62d14031844516121eec60781668c5b0ab45f845df809a013c2b484450c3211c45488af3031a177c394461980a6013459e8a6b07022cda2efcf4d0a1a2fc415687210e061e222e8c46d1679165e234805d00b6007c00e87390fe61f642b48445088e1f1c3ff8f39055a073c0b387b5038e314a2b4c053009a415a2aec33105d6130a1d0cd191a021b92195d009189608441dd852106820e8478d832b2095150e8048c4b04220eec28383411f120dcc07482d700ea3e741354519873e0e6c27942878b320a1a24fc3ff1b2110ce2af85671b621782060cced018a03041e0808f0a463c82210c18902510b6e164831105b5106617b8de687f30b0c5b343e581a63bb21c4c13d07f2109a1bec0170afa331c647432585862cc218fc31b05b10be601b8c48850b19dc38686b90e1610cc0f7c4cb0b9d04666438c291859010600b81230b320a1408c8583194d00fe01c8359063234ca00bc0170ea600fc18f837d0e8500fe19282f90ec200fc02084f50b2e07ba192c2f9043a0c921bec31f0f0a085c17c84ff064b3adc3b086ff185232e4136903c863f0e243b042f985f21e9a16ec5a10ad101a610e851880cb1bfc01ecc2917ea378a01dd0471a2900c60239002802f00ec3c582f900620b74258837d0966005c032803d008201a41f0831f084e36cc3f6401b808e348200bc01b002e1db43bc8c85061b31545fc42dd8062005c2ce837d061a0f9464287cd064a1f5416e85990ed9) (ReplayFast.packedGroup 6 0xa6c3a549b797922f945ae46cd8d9a0e9a4dac27504ee08ac3a541ef888e07ba380c4fd08960ebc38049afa04e11ea4d5c4471b26156c6b745c78b9e171c2e649a3888e268a0f7c4cd001a411c388842d0c0a07ba4d3c5071f4526966148fe49347308c60885cc93433544360499f89ee212a4c3cebb130d267667582449333050c660424d884610947694243848609342794997968a2bec0c68a989327337c2e7498f9ada173a4c6ca8515c2063c58b42fd85920c4417e468f8d1e0bf2210c0f90841257e8098b48800f035c00341338b3e04ca445c13b12bd16e62dc8f6e8e8713dc3a147bd888e1ef21a4c3cf11150c0e1a48302815b083c05646e58a423fc22f2c4590bc9149e22e85268b07160c3724965929637344b2498393062f8a4c5c1b907fe06fa192c32516d9022e6e581d90115178e03f85e2930b2af47048b0093072d242388bd692f7119c235897786963ba24bac5951c611ed63da8ee88d1b1a340f8492781a2037453b4915922a249a4b9d04316450a263988288874b0cbc0908ecd074925c65148b4706b62cfa49ac935167d25be0ec81fc92db2c8c2388b9492d742841ee8374922b036448a4929856205fa48cc929123125a6067800a92732c4453e818f15b120b63e284450fe1092e1258be690532cc469e8b168def0e6c37b48279272209c530818d1585209e0c5818914b90d1e4168829088e209a043c0870149025e1a380968f67137c27683728d1b1ecc61f404b8d7a1a3402547b38f660a0a4b3c5a10b3e23124b1c1431dc1257e0cf8cc0922f011c48b495784ea0a1a443c3d1110d0bb619782ec818f0244063488b8b2a4102443c595208200ba00cc0191da6059a16ac88b088e221a025c02f07a20b52022c04b00920114538493d927a255a4aec18d14f90c861908948922f012c48b495b88be11440b3495986be002249ec0d91279255e49e80dd01aa289a194c32919e920b6222844b105924a606c892892332464494495383122c5248cc0dd123100260048953001f00e4308861d06be3b440078d3292a71874713427d84fa059a4a8c037091e0c7473c494f94ee2c340c78ad2929b2a14598818d15c1252601a8e90928f383430c408d811a06ac0b3492d81b624b2475c3190c410a0614088ea80c7071c031494588da2de24a1cc3d1e5e0aea4a0c94117b20c5c5e0494186420c4c5e6493f9e0e2df249ec93d01a6036c515493d944a035c58e4927924e298c0658a24927724ec49e80d701a2285a49eca270196299a49dc0d301b6033450d41e583ca0a1a49ccb0b14da063c56749359526063457a493188e22df2497c58317fe07ac143492d819a2a4a495cbb108e22e9a494cddb1a4629d2483c9071491249e06980cd1431248e2378b7c923f2df448ec47116e9246e22387008e871a742c68de48a4b16fc29280950e8524660678a66922f011452a4915819e035450b491381ea04aa485cab908de2aea169cd4706120b4c1f34907831a2a82481c18d15bd09260258248834f069c63f48ff8276038484d46e78a0e1b9a47ecef7084d23de1948e06827300e469940fd81fa04e2479c3db014923ae55f8b05031a297a140c28103160624529400b8472002a031cb0900c629aa04dcd3701350d66475835914860d5c51e435986b20d6c5dd48eb977229041af8bd4800f0c64003422d845a2d92181c52908b60c0a358c41f0d62401a473c4451b49238616b83608d1b0b84017456389fe085c2da833f0a36158c34686b70e0e33242ac8d9c8ac7158c2ab8e5e91a7144c7214893878a34a48034891843213fc7b58cb8905f051c6438c291b062fda3fdcd1f024d0df62c0837c8fef111460143df8ae2160c1ef449989da13941d240ad89323c9c75a4001808e388405680010c051fb6075832d1de5018e0c5806284fb009c13e474d989e138477440b5816a1d3213ec02504f91f8e36084768417014410580768fb736cc43647d5891e212a26ec4e309ba422a3e8c0f701ea2afa3e6c33d088a10c22e3c4cb0ab2171c21647c98e2e181c61047bd828e32a23dac34f06a200ba3d9c27503d51ebe1d684b1192d1eb60aa8ee88f4f116470c4779869e1de2380c4790e02173a3d1c5fb1a1d1e862c283df05ae01d237ec6fd1b111e6e37f85ce84e709cc2a746fd85561bf23cac41f0cb51e2e79d83e28ec30384725465b81b635a42d945e381f2063c0a6410582b61d82055cd4f0dd9003637685e10bc61ae46dd400b8cb6189c055800b001a04123c2c1a519811e061fd84628ddb1c5c6e042918ace0a42312cf5d0c491a6e09182868cc3022405245a78b723ffa1a1c34305a9125633086ec848f13dc34e8247006e00e42c68494870f11546ae41ff8b4e0bdc289833f078a1a6c1c34017802e07fa0b0c01702c11dfe00b90688ef3005c7b4476d802e3cda3b0c01718c51d6e00b8c648ea7005c8064649802e19223a6c01718711d2e00b8da282c7005c0b143d7802e0f5a3a1c0171e791ce600b8f1c8e63005c7944723802e39b2374c0170dd11c7600b8e628dfb005c6b046e5802e329a34fc0170d3d1b8e00b8bea8d9b005c63b46bd802e31821e8c01707a11a9e00b8c5a8993005c264402f802e00ba03bc01700ed08b651b822d16991a662df8fb08cc3317c67d457b8afe15d42bd856f1f7d19762da8c6a8cb3162c65146338b86))))) (q (q (q (ReplayFast.packedGroup 6 0x28408d816902ea00bc755834d1c6d003e00780af000215cc27284df0a9215344cc80a111c6037c2fe404995063072007c001001201d40508175001e0d7c4f389da801f01d416b84ed09be02bc00080a102ea0dec0bb856d183a1dfc4d9820f20f6002448088548013000405081771391000603a82d7090a121c245800900be014402989c3000241fc4c887f503d63a2a000c0091386014c021805f00ea0b5c26f848b0002003c1aa8d9f12a1003e0078009090a00042bf805b009a013c030807505ae13b42bc8751088a0d7c25f80a102464134559804913b623d44788eab11f60634605845d091e20aa024c6910011003e0048117001e005e1f5904c800300244e18053009e015c02d806100ea28244f8849900020dfc1e08355007d00064e1804f12c20134499818d00a626ec02b80430001003e4e180531376013c02b8051008601d401c89ad13da282416484a10d1e180a004c07505ae0024814809f0d4d0026007898100ea1884024800f11f20d7c05780a1001242841f589df20ce0dfc05f8986801f0124004877f0c42003c05080af00ea137c2b6801706be01544878c1d137e419a00bc62100920024050811b0efe02bc26f856d00da30740c0801701fe272c7598347124206344aa406d814242841f5807513be419c1bf8397017e3aec4f74049815e188400780a1001242841f583330efe137c2b68e7502f60dfc60e804900ab1214243844b088a1ecc477404980ea3aec4e28e7d13950026310800f0142048c258807505ae139424284df0092276c2a68df300123a2c444400993b601d418e805508e2002448440498c4202840bd898108e2271a007c621015e01d40508049214201b44c88055016224445068e7d07fe26ec744800e816305ec4e6406d815e012483d85411ce5012605780a10282188403a87bb1322262483d806d066e082c18c897f12fa0124058800f11f11eee3dd847113f51eee02a80a1028201d483d806d066e082c3e0847113f226a44848e7d00921eea3e0c17b1d451eee4f4800e8c43188473b85471415188603a80af01421eec504831d091612244fb811b005e01e45038e7d13da0b24310890d02f627223ddd07b1ced1ece25988ec822f24944e1805300a2013c2438a09135a27b408b89568ea3121424387c309661f0224cc04d00a6126403a82d70f66270c4fd893306ae1d443dd47df8ca6117c2fe457f9386014c02785730afe12142438e65209a28043ef87e1096628323dfc82d088e112c3df4a8382ee02824f4c07506220c644f449df866601d416b84ed1d56277c02d906692a301544a84a8180c2016c1e0497f80aa262406e897e92af12843f041fd840e255c0fe46418a3e190252fc3cd1ae6297a52ac38114a914f64cd8fdc87370e6c29083971e32153a299c5330a79125e2818507092e39ec2a84a7d9cae255c11543db8a3e0f6a53cc4691c5a11aa28ccaa3031a293a063c4f30a32031a53ac41f102d07a628181e892072a0c4818b2e94e72e545c9846d172119062a886410a9d28f651e8bac8663361c19883e094c71644531905894e306d41924a6f99662db2535c4e319c1299e2908f310a9d299654c8b7b15f625a45ad4a358ade35fa3eacb9716962e2451a87d48adf15ac2b7841294c702846214a61846e0af252fc3cd07c521ee1d7887a949b0af45da47e382ca29323e4c7c919f5132e6a887e283db33dc0f686f309963fba52cd02f19ed295e25882ef1efe229a26ac3c509a929561898cce8ea7162472c46ef96c22a7c4b48b008b4f120428a85a6842f099c10b8230899b16242d94285899a0a143778c4d0ea5294e33a8fe48dbb30a47b386dc86ef0ddc38786e494a3165424d475385223d3a0b0c161056640740968752949b058408e82b31f3a089c1a8834f025a00ba25fc573097d292e25881dd1e11292634e85cb09fe212a0b1c163203d291e2c48e591b8d254e111826a8f431c741b940d582820ca2005ca3916da0354005471d89c213a42a4400b96da2b84542800b16a916064a98b2c89831c7422044bf8ada16042bf87a0844b130425f8076812f089404b4a4395022c540c78adc85a3351c1688ea894830eec2908edd1cf528f65d3846d176128a659482c316d1254e5148953158128ae27184eb0a9928a60c48adc81d303a433040019c420004301862700063762513cbdd15fa0fb45e44a259fc63ba2286c50d1ee5286e5128a1b08da11bc593499f89fe267a044c4f30112395a512ca1b174211c45944a1b97522e8c2398b2a94071fb41f045d18ba2280a50cc3c5015527f64fe905a93d727ac5f14a178a2213fc8244a1384424082507cc050c0a2242501ca03168928160398e0094072f4c2398bda93ff0f3421ec97b087927f65e88b4308da2cfa2e8c9fd0ba22d024fec46f08e22f3a312c0f90c4927d6075866093e7151c5bd46b3867e1acc7db49eb969211bc5ef49e58d721bb24f1c4fb182e12424efc0e51fe5275629a89d493bb2fd46e0499b89c213a42a7495180ea254401f899a83cb09d40f243db87b6153a4edc07506be0d5c48449d7980e3702060c0e50181275629f84f291e703ac47949d395de2c0c2508ad093a3141c7e28582897b0cdc199854c8953147425e84a8937f0ccc79249bd866e0ccc2a849bb80ea0c7418889f0937312f46d9474b809a014c1d1429b84f6) (ReplayFast.packedGroup 6 0x21a212dc67911cd074e07381ce818f0f2c2c885bd1812305476b844108a20d440e980c714c60c2c3c58ecd04b609ec13c888684b70f2c220834f0b7a0d446048c151dae11440e980c718fa298c398842507f60ffc15f825b1dce38e40e789170192201449c886d15620ec43e8861284b70afc0be8ded04dd031e1e58ed708a2031c1fe8a2502ee1b6422082ad1c6a0afc12d8ced04dd096e15f8a1a818f1d3451283cb088216f41a885911812305476b845103a613a4278811702021ed413c827f0db2174c2de8177018d074e54081d2818f39ac15f825b018e09be1408804847b149c6398db304ea34e2083c10708063642116d03b0b9507de2fd8c4e812f028c04b41b78b2a00bc17181e88297061c32940b3953611bc54b4017809e297400b814b0166293a0a5c1230ec9005e0278a5d00a62a341f68017152d04a60d286528167373c48940ad8a4239d204dc3ed0f2d012602481b702522c7c04d86910296253c07080b2813704a458f809b145a05e45b2409b955a04a458f8691029601245868b81129e03840db89c116fa073c70180730c621d4c30f8eef16e901265c08b7d03ee04a458f869115a606dc705816d02d205ac5568a2d022618c430f823d14ee01ec06586cd1806026c7688b7506aa08b45b88e37140a02b434682e3009108f60948b1f036e2df47738d1d16f211b45ba41f782521b7458f414b82522c7c3488ad3047a2de436e814b155a2e0413783ed16e62df418f8b0d02d61d8451682c903ed0c7e0948b1f0d222b4c11e8b790dba052c55681130c56190c311826f07da2dcc1f58b81036e0c7c2328429029a178c03c8f1f14ed0c7e1ce87c084df052c5568129163e1a446e68ad2829704a458f81b7027e09bc0a542c982522c7c077869115a60fac1f68b73064e0e4c35383991d5509be5be8945047b2df45b28129163e050c0db817702f238dc7738aad145a1b740fbcb750d9a29da0a5ce3716e904a64918b7902522c340e38b811b7a2b4c3d98129161a05c45b2412992462de40a58b7d123a42845be8b8112462de40a583dd16e207dc53b807f038e0fac1ff83fb15a62dcc07c81291bfe0b241888639088a349a0fbc91f12462de40db89c106661d4c5c0414b955a03dc701862b0c46190c5be892316f2071c0db89c1123a0ccc5c0875314ee01fc30c814b046e0a3415d8b6c83830d54163831e836f1dfc19281c114ee06dc5c041c183ee2c340e081af170107060fb8b0d03822b4c0d48b80838307dc586877f014e049434c81c083ef07dc09187ba83ef1e6c569818703ee1f6c32341f78f761e6c56984210f86185c07c807f030e178c0a58de10fd6146c3bf8b1f17de07dc11e866918ce0f920fbc1870efe2c7c6f0863f0cae2fbc10e882b197221bc137841f03ee24c40ff482b8cee1ae41f2c86f1a320f940bd8a2c8c2f1dfc58f879b15a6033460d4421828a029c3bf879b0376117c56980f900fe061c58f83eb084218e430b814b051a2db453087c28fef09fc08b47bb8f762ab43fb909f0c711fde0c38de08fb718ec6f047c3830e1dfc58f86190c4e18ec6f087ba8f8329dc1bf83931bba249c5ba47bb8f362b4a3d9ce9915591e6e3488a7117011dfe5b681a517011d4e1cb80c08dbb1a4456980f901ea1b74586469182762db40ce8691027623fc5b6819d20da38dc5ba8a7701ce28b43a9861d127d1d4e3a98f2d15591d4e36c819f1701082e19a820a8ea30b1c09c46f786fe3b0236ec16915591b367028f068d4f0e4c6a34699835e2db2348ccb71619121e24385031df51a3e09487eb0fed195632a8a5a8ccf11b45ef4473838a24d42398f9685cb0b941ba429f94d22b6c14f80188cc3056c3da46338fb621d2310c145104d041e0838c50846313fc6ab86670461180e3a9905c8bbf013c673458d820e04da2c2c3cb0b2210022abca791bed0a466148147052220ba20ac21d1eda155c2ad841514a5075625c8cdb03aa3c222c1cffd10d510b62238d0b08590dae09f813b14690d961b58365023114c627e853084bb29ac12e457f896213322bcc521074d15ce4de86408adb090c2a7454989fa13dc472453389fe13f442945318dba1bfa296c2ab1af90e6e1e58f78800300041cd4525800214c2279c0010a650f6e00083da818f000406340e9800203a2277c0010a5913b60008a1289cb000481044df800227d2260c00113a9022600080888537000414d44bf800226d2121c0010485126600088f281170004045448f80021bda084c0010211122e0008524891300044a14487800219821b8c00106e11216000863288af000480e40c180020302200c0010d310f660008df086f700047ce4095800202521a6c0011f350d1e0008c3a85a30004791427d8002177a122c00104890436000810c841f00046da41078002041a0f5c00107b10406000810082c700046214119800213ca08bc0010b09042e2cc81e7080103fe27184eb0a91037e29486cc817f14a432f8fab0e1e13c480d40b185c607aa057c58d1111028608c879a813f22e472888cc80eb2f9c00080e3133901b622b816280af3e24168405589823242024ca410aa1003e13b85828013042c13e40018ada137c276807505ae000400780a1001205dc0b48175183a32bc1bd87be801f000426f856d00920004057814300ea0b5c27684ef0916122400780ef0666)) (q (ReplayFast.packedGroup 6 0x16c0e7804d009e111c56d413381fa171404d85ed00ba016c026804f08b6118465281cf0f7e04cc56d872c826717143df805d00b6073c099815f8e5234243974133809a013c56d410d8796241207ec09b01e617f407e805d00b601842f6810d039e1cd40e3813308b6109c3f2841f165104ce029804d15961f5a086c6730ef503f62fe8b3b0bda1ff407e87f1021a117c23087e50fae107c1e281ff075e144c17b8f0b0f8a1bd471f87f8821b017402d804d009e017c03081cf0e6a006414040fd80ba016c029804d08b20eac0e7873504261f5a04dc04d00a60e8c3c9804d00a6013c32a80fd20a210445e1810d01362efa086c04d00a611b482b40fd8bfa03ce7d482af0ec902fe2348c7308cd02e6026804f0502209c76d8062816b0cfc2ad85670859022e65f834b1aba0f3416486d900e3385c6bf83e1081e1654090406d88c201b470a85fb08c201b47c28575017a3dd403888c7191a22cc07e841f1a32111435a8c870d561b047be8de680db01c423085290b7e022c03683410776141c55486e5016a17ec05f88d901723bac2d581b106f2219c28a82ef0112142c1e588d50826106c09940b990ce236428a86e505de141c1a08377118e022420f81330a16235205acaa90a5240242fb8c4b0422374a036d01100da02d423080711166356c05c40b580e222cc2f5807108c202d205ccd25119d02d669288cf088a2eba036c08b08c201c429485bf18f239bc4548867206e236445985bb043a120428a806d11aa162c25984f910ee166405a80b909b60cf446783cd087e0a5408b40b98daa1a1c2528cf70b660bbc463841b1b0102d603886750b4e3f2c467406d90ce22cc4548595017202d408b88770a06219c454821d0f5209d442784bf0a0200a47f2806d0cea169c46740b5915208741e580b48173165410e826d10ee083c08b80b5918e0f34467833d088a1afc35b85a70a02213a045c5290b52022c28184b91f8612aa045c4611ab217ec038808b116616a446a847f0b16057c46780b9060226e41838db307963af42078541027a02d205cc071118e346416e86b504da0e3443b408b88c235642fd80711abe231c372830505de2aa405c8f7b03562cec43b87311fea235460a88cf1bce1a4c2c586f103b101c623085bf00e203cc0868589047607cc2d4820710ba0d041dd850715521b940d580b9060a0bfc04587050d3a322c432408b85de21843aa86ab0d0e379c67b88630962022c264420781e601c408681f310c234240af886283e701c408680f3040e21744308d0903e60f34431420788c203cc103423b80e2043423080f310c23ae47bd857503e6081e372870f0dcd07ce42e8d09049e218a086c589057202f42308e151f0a16a42cd8575191a04342cc80f3017e14a40f988a1115a211c103850104321c1c38286650d0e08ec7ef85b28477211c46284b1096608f446141f38b32107c0f98589017a166410387050dfe1c243558687190e181c67b824f04b2111c11d42598962081c38386651092233429982190966232c11ecf09183230d42a3825883e7229c420860303e612c425988a3114a18b4387849a821b03cc0868f85191a15d4437886b049e342443842078b12355c5fc8842821b01c442b40f3817e01c47ba885b1eea16242d585bf0f4e218c2238857041e09b40ae883280e302fc03880f3021a081c3d38870840f16ac2df820f04da3f2c2c4822d09fe2122086c7a7114503ce22380f31b8e11842d585290b7e21a438286870e0e1b5c2c483cb1cca08dc2cc820f047a1ce445385150a9612c425988a50a062ffc08c889d042a13f42d340f3888e08741e585ab07d60dfc2df8dc70dfe30a465c826d0ac2083c200859510e6043443a863301e612c420d8a4680e3118405f807103e6111c10e85891b8e1c1437f87090d56321c6148607197209b411d886f040e0eec2838f4701323d2c423420782461c1c11b88ad09fa169c46285a9072a336c1038286872b12c425c850f118508ee20f8de70d7e11d41778339075a40b20f9c4471142371c6848705113a1aac81c86e480e302fc03887a711462304466858912ce087420f81f30966232c2ca83e5109107ce301884880e308dc0af88c10b1201c425884b919ee3fec465407188c208dc0af85a919b607cc038839509ea3cc475b8849014e1c1c133866b04750e56230823702be01c42d48cdb040e1624460865f0a5212742a688cb188a1a740ed870510e20e3634381d880e308dc2d48cdb040e11840af88c1083e356429f83bb093a15244578eb7089621c438485990c0e01c20ecc5a919ee12c466d82070d35057e230865f1ab216a42df834b1eca06ac0af85790756150429f84c1060a336c0ec848a821b1a7438386d709ee145425985a70e863aec7aa40718b5211842df83ad0a8214fc23e8cdb1efe0714182838d072a13040ec896f00e204240dd810d09150f961338603149608c2151c5990e62045a0dfc44709a903f612788ce817f14a47c782b708c2054c15181bd037e03f40be8ded077602fc37342a39cba15dc15b8153054615d42b585291f1e05dc6ba43998a3e0d1a148c14705221bfc6db844718650c962158292863f19d438a8de285c7051433842c9882215bc1e58fcd1a7d09fe593895d15b109e60e38b20818f3ea415788051f520abc06390110bb221e4438826f8e06) (q (ReplayFast.packedGroup 6 0x10a400c802105322eba010c0110156157c6cc8fa90e69007e0a9878902aa0514010801e803b40fc00e40218e1a1c640088005004231d43f7801b17c5008638687190cee1ae462e401f80220014028804d009e007c010802316b62bec54c896913e5008e0028fed19a22acc0298051009a013c5ad8afb15322f1c5a28b51019a00dc0e889690c1e2dec2a28be080430a143d4401f8d921d2200ec2850fad006e02980510a8212ea008c011003607e42fe40118022006c00285fb003a00d400f802116761ea403681b08043117c2ef401f80ba010a00ec5fb000a017402d801f003a073c0108ed520a2256c04d402180ba016c0e780210bf600142a38053009a018401180b907560f046ae85ed0f2e107c51440b980ba016c0e7801f003a059c05c8720804317ec002854101fa166400283ad00b6008402f80611c6a048c011810d00da0f0449783e2821b017402d801f003a073c0b380b90e6a1c7c396862f09fe107c4c940fd8bf6017400f801d1daa41444ad87df08be026e05c872480873b5422f9050806b001402d8053009a01841d58f8d0781004600d900b0bf61ea42fd8011000a016c029804d00c200d41e083ab00da1efc390875520461d0201ac035038a010c0e387248087013402781531f0d00d600283ad1c661d043cf84ff1235004615a8010804716ac086401b8f56006c80887a880372cec0268017000a0eb402d805300a2013c030801b19fe165c2d583cb07822414368841b00462d7457e8bc908ea1b14361868718ce18146b1803500861f4c25184a10999010e1c18cc9086215642af818f0e6612842d9403580ba016c02f80610fde1fa425185891a99008e2e2804d002e017402d804f00be0184223862f0f9e02a43ab8c711c720064413401b80462cec002805d00c21f84213801b194a1f2c01a84470fba38d43b8403586aa013400b805300a2010c02f8bc9136e0bd417885450aba01245dd80cf0271006e011800500b601841e088ad00da112c00d872c8047001402e83eb006a3b54011403587d6001402e8ed5088e001402e8053009e026c5778af908de19b456780351676001402e805b00c20f040958f8d1c6d026e22385c51676013400b800500b6018404d83ed17be03f41e0851f0256168c71a8347042a1dbc17b8383070a19743fa412b8fde0bdc3e740fd88aa32943df409b80a62f1201ac4611c6d008e029804f144d006e026800500ba013c71b858e802304b426e834c800b001404d8ba700a62e7c026801701a20044021801b156a00d452a844b1761006e002809b174e014c5cf8313009a005c0278ae1003603f40118b9d07ba28f207ec0d107721a8435186230c363b046018b1702de28e2011c3571761006e002809b00a6013400b8ba707022e7a002c005002304ac3d440058022001400d87d90136013400b805d00b6014402f806100461cdc054815f0eba0714291825d0e9e0994640905c8047014c04d804d0022001400d87d920aa06940d7802307d6114c3f9844701f9008e04d805d00c2109c4fe401b800a026c00d805f00c22cec32087930b2e2cec02e8053009a018482a84591982109c0af872d0e660bdc5e2401b80be026c0308b3b0c821714002805d00a6013402780230da233040998d3b125a057c39787330c5e06ac5e08af505e2120419f871b07d616242cf8569003506ae026801700a60e045e4415f809a014c69d8017009e24d40c6838115dd04ce02e8cc10136013402787cf0e56111c2c74023800a1e4c04d800500be018459d86410f2e008c64b805b02660ae41354133967612c4392879f07161e92011c05f00c22cec32085bf0b6a013400b805b00a6014400e8023009e0d4c09987cb115a1f743f08589067613f42248d110e0e1bfc7a98c87042a10c427989d3031e09ac15c872c82671e3459d80531a121f3c3f782f7075e2f02002c01101360174029804d009e01843a58521194a3f741398339069604cc0d5845b08c21e14213800502be11cc695400580ba0184213837f009a005c029804f0e5a071c7f38935159e2ce406880048357329402e805b009a013c02f80610f8e1fcc2c48d0908921e1468887e70dfe117464387370c4210c2099c04d00a61484139874b1ff20174029804f00c21ffc22d84610f0a109c3f28d2d0e69004604d804d00a600443a58521194a3f74139833906963fe40998dc10b3a1c4463387f100ba013402787bf0f0a1afc6b387e5028a117441387348267329402680531fba0d2c7fc8dc10b121c44302830d0f7e36743a2401181363fe4008412b81363fe2008c133190a1c4400887a90c0a16245244011813638f43d285030136013400b805b00be004411b81ab04d612c40248239094d004604d85031c7a12340268017009e06ac25884950dc2129c1c08af503b22d3c0098bb900221a1416d40118c6e1854008812a83b3078c3288f048357016c029805100be15444d8871d048609aa099c7d71b821c44302905d0e8d03f6026801700a6013c5e48afd17aa2c645a383811bdd026e07e85c50bfa026c099805d00b611640e784510bda01842138a1a8267026c07e81330356117c59d81b192ce1e5c3c987a50f3e0bdc20f8447112506ae2f6872500ba016c0e7801f003a0134027828102ce06ac14e82788357007400f805d00b6073c026804f0502059c150887100ba) (ReplayFast.packedGroup 6 0x78c76840398c72084456b804f14f6043c5c5864501f203645c88039066a0c9c5cd8b8d038612cc16d403984222b5c0278a7b021e2e2c18d80390c7a011c6248059044a078e0f68b98821f03645c88059139e0cb40f18b98809f016402780cb0449013e1088ad70c7a016406c8b9101de04fc0878b65009e2e6c7588b4d041a00d4196832717162e3401c8248821f084456b862900b203645c880ef027e38945a9820b17360c8c087822481b308c406c8b0f00b205d41ee8a37171601f406b83191de2186c02c8175146e00cc1088ad7008e1832118c3ad14e5084e1098ed081b305a402c40cd82d22c3a04ec16b161d01665cc8b23040e2e4c0a083dd17162e542388b9100b20c741888b9b013a2e3202cc20717262c8c5ca847117220f745c58039173203341088ad7008e184402c86270cf603641aa8f0305b22e341638eca81b3081c5c98b23172a11c45c8833317320334118821115ae37b40b78e7514f61bdc58740cd81b603345c88a7b072e0362118cb23172a08c42378b9284632e640a083dd17162c8c5ca8471172228dc1af81811a3a29ec601861d0d063c0c1948b8c8187034c0618a3681b3273c06c80d3019a2d9451b8a7b1bda3a3c1b3836f048908960ba8a3684232e64108819f093e0844539819f027108465918211170606d424f421b85860122109c61d0d063c0a103c207164508465c9820788de2e520fcc0f9008e062406d87fa8187033453d8ded019a29ec04280d916ca036c5c880c9139e0d9c1b78245018607ce1cb8b9883db273c06b80cb172229ec0f1c1a30ea5077e5ac8a9515ee25a45bb41d98806083a058c02d01610746240847f062e074436d84b6815b0db419680eb015a121a038c3cb00e107462418481062e0bea0e1c23507520fb417e41618022417209ac33f078a10b2098c27d057d005e22580170aaa3512097cd7b0d7d020e2b38fe4802b13ec2c582190a2212cc63a8bfb051e1b8438882cb0d96301469884930d9232e409781df010609c400a40df843237e205dc15302c1022e2c68d910db2385a013c1c3037a0384061402586821212004c0250bf60022012c8a917f21c2430386ff190e04d40ec81d10896022c09881c708f2037c1d68027004a02ea06fc5ab038e16fc23c83ad0606037c68a88a281bf0f0c0028868817702ec06f41d9826a116c09881d1826a3dd44084135826a228209bc3d31f72001209ac135011634242258825083e35045fc413580da031c44f400980123fe445440098b8a022c00440c78b12107c6a240099152228c6848009026a175c4544009914217d47ba813511520abc06380090b0904d64508f7519fe2044098cbf90e12181c2259019113d00ae0988d91026e04d42bd83e307c200ac0398d84836f1114358408b81164044454408b9f960f343d381b7011623742d58f1100ee21b2045c7a71f9606dc5fc87090c0e112c0e8841b0116406441141d18b1235120dbcbf90e12181c2c4844b083e351466588208363024c60a41ab888e171a0b1c00f02c5057e5028e368103020410e821b0c01052e6129018827304ec71b406185560182099c219046104b667b8dd518e904ae223858903d9022e228808a800b00141514129800a06da086c0050cc1037e00280de820b00141124055800a015207ec005053503ce00289d0817f0014144404b800a012a05cc0050df902ae0028104813700141be4041800a010203bc0050ef101a6002876c80c300143ad405f800a192202ec00507ad016e002873880a700143984051800a1c8a027c0050dd1003e002800e809b00143714043800a1af201bc00507a100be002802e806b001403b40239cfe10c419e88ac804324ac598401f8a3e046200ec9a108e9006e5ef866d1795001607980048033031c4bd4017984e1772002c0050ec900464ee86fe800b006400b8005003614dc27484e70022176c002805300a20134292851d0a4614d415e8b9f16aa2edc53784a10eb1006e00c8011000a014c028801d19d2151425d801f00361ea200fc0170f11007600c801700221e243d4875503de01a43cf84fd068e1e3200cc7a9002e004400c878900371d0450b87a4803313ac0298051089a12bc256859b09621d043cb841f0c05005e008805b0032366c1fa805f12a60aac14685db1ad6061c00d81290bfa0144026804f002e2c6c0248b61160201fc3128e248037176c2fe8bee8033006c00c900b0f11006600d80190ed2056c3b98447088a1dec607876a80370514010801d0e1a1c6400f8ff9002231d4002801b0eed0086002801f1fda14fc2c9401f8f520b8c008401d8d921cfa00cc01902a6055400f81450022008400e87b10ce21fc200ec789050a1bb450c86b90fca117400e4021803e00640d780230a0a00141d9854719850066010801f028a00442ed805d00b6014402f8061006a006439780bf0e6631d438886c718ce1cd421882ad0b220cf47dd8728806b0514008815b0e4e275c364871e8047017402d8ee08043017402d8187039e061c00885db009a013c010815b057e2b6a010c187003e017402d805f00c2006402f805b030e013c02e804d00c20a7c2e180110bb60014234838f0982163a00fc01f0042013c02689968043052c00fc05d00b6007c5d78197039d007e00f80110bb60084397815b057e2eba010c01f028a017402d805f00c2)))) (q (q (ReplayFast.packedGroup 6 0x8646fa85e08007176401f826f000500fe34a86ec80070f1420f85a51bce0fc41f985e10dda1c5438986070d9e19943438cf700ba00fc23d80dd000500fe34085e080070c5c01f8003024e18f462482f90e763e7c3ba4003800603e43598d6880bb0c5c2db81c905861784389805d0c7a049c04e80fb0d660744375405d98920be4019822f0e7500f635486ab18ce1c4c35f84d118b100667fe803d10da006402f805d1ffa037c41a40798ab609c467b8127049218f200cc0191f26160a02fc05f1ffa21a202ec01902aa2894157807910f1006603c81091ffa006401e8557028a03440e3883b0252370438b864d185e20c41a2805c821303440948dc10e2230142ce81c7003200f42ab8145068a017c7fe86c910fa3c04084412981a2071c00c803d0aae05141a2805f1ffa20fc4428cd700ba2162084c85b00bb13b402e80510872081a00cc0791ffa00f402f80d1038e0f3400c8fa9028a05c463e841b021220fc442888d112a1b241d789ae8213071c6e089dd0e221b04602847b02121b2441d83af1071042643d887c81a301e47d482af101e00f47d482af1016017c6428711180a200440380df0d9220240a28556819f04f4084403d9f96403c00c8d2508720514605900f1ffa017c2c88fa902da05c40b983e707c6106c06783ad077600f40688878807b20dc41f8801038e00f4360847a819f3ff420d8fa902e614340a2900f00be04a441b883f1072200439d8dc10e7a00f460f81c70e2e19f4360864d058a11ec0c880cf076a09a2094cffd08363ea40b9850d02e205b40ab8159028a302c807805f01a222344078885038e335c364897110b219dc2e9852309de19340948191014e0e92068c5831b821c4438b8c050c0e1934364887f0ece3a744038d5508f606441ad80d1076a252450e42258bfa16ac7d74017875e145c00b40d788a2035a0c9c4590325084616b88eb1f9d021e1f1818507c20f3c04340639c6e018a103c2e1202d07de5f18bd706ae2ef20f9c5230ad902de0a880b7012d00d619a80ef006907be2c485bb098d07b6004885a81af16ac1ea80d680e31b64038802a810b021412b8255093107862cc87f6829b01f40a641c380ca078446a406580ca07b40f788c30a3e16ac22f8f750bf2070c43241ed80ca07cc0f688ca83e707cc4528291103507ce03281ef118616ac1e5827d10e507be0f088d5004a019603288d6804b00940f788ca804b078446a884b133e111c684825f0d5e22c445d86ff0a0e01b4643881b085e408c452802510c907be0f088d503db212c28f83cd0f4e3f2c40d88bb038e1c044588c131c660d1c0a288a5042a0a4c0f1ccbb20b907867fe887280cb019445281e103c6232c0ad897683c7111c00687110c0a1abc42541e191760784465899f0b91078645d8065114a176c0ad85890d1222c47c9855680cb0784458858900c907860f08f9303de232a0f0c5db10361ef446581e105c6155a0f0c81b0f7a232c60588c30b4a17843888c050c0a2244425406580ca344a0e1c58900da22ec15b88a5043a146c4cf8a49082a08b438388cb0aca10cc22c8f8b116107062978539023106260918abc810f363c043410b8246141c1758bff12ea042c2a08fc5006d04de1e584008033006476b410f8e0a1c4c6a94105863a256207ecb7f15fe2d7c4b48a9c81eb163c0f08bb081e7141c19783370f41007e2df801e81cb16240958bfd09622ffc4cf40e3888e02d46df40db856200c206cc4af1e1e12aa06bc5c1026d032e2be80fc819309dc079404f873e013a023c595008d030e0a1836a813b06246f040798a0a07da02cc59f0f29013e071848e808f0ba4082849a80732eb42d88bb6806300c401c80c3164500e601880c900b22e4c1088ad7008e2e641f68b8d009e29ec7258efd0071013e02c803101a2033c5c88b650a8a3ed2023c03104222b5c023804f14f6032c0c7809d146d013e018804f1e2605ac51b80d703e62e42027c047030e01645cc80391bf60e5c53940398072060a023c211009e2b5a018c05914e601645c982070062036c5c6832700b22e4c1088ad7008e03bc1e0835500f20fac20e8d4706121d445c5407981b62e34193803101de0f041aa807914f6084456b8039155e03d46e68113031e18c4587861f1806036206dc0591726084456b8039155e03d402383150c2500c61088ad700722abc018805917260c545c68393173101e65cc805900f22e3453980591726084456b83ed139e347458780db03461d4c19a8fb281b700e4557821115ae0394591407980b200e4557821115ae01e406d8b2319e2347458780e58312373206dc9cf0346036c193875281b701645394079873a01645c9821115ae00e455780f507d63a9c5c581130c62187c34580db172233c477e81a31e3e28dc03c8ef081b703941938eff03820f0206cc16b146d016602c8b98819b251c7014059819a01645c8821115ae00e455780f5008e184c1878313171a0fec708896c819b01645c880db164601645c880c901a23b940d18a7a80b3016401c817f1c72050c199821115ae00e4557818711f901665cc805901de258a02cc039155e347410889731d322b5a027c0391b9a2aba01cc059019a016406c8b9101de04fc76f803904222b5c07c8211024e2b5a01cc0d91722016431c861b00722e4c19983dd17162e540ba8a3700fa) (q (ReplayFast.packedGroup 6 0x12a055c5f30aea16ac0558d89100902ae6c88ae1100a048c74c8ab4804f0f1437d40018002009c20f8126804f009c5ef85ef1759009e2f485eb175500060008025a0160152000c5ab004a009c1308e1f0002362c09585ef0093056c01f4001804e00942d580491b22098470f85a90b7e362c09585ef015620a44a68d1d000215cc28380f5018b112c22388ae8157402c40240498b5636441308e1f0b52119464c820304d603146c5804912be1bba012c027001a106c09385a90b36179403680ab0252233445c8603018e19642588025115d04a627f8447025222f43018d09096212cc455802597fe0092094c3c51c8902ae06880a500f20f141d081ff11a61ebc02640278b5617ac2f481272016009c0558054804f17ac2f385e90b5615dc03681531b860aa427182290252009a055d00b1b22362c40280ab001a16040a28871088e39fc35c87090d5d04ae64c826b19c504a670f82611db209ac25e41278b56402c4374109888e332c3618c670c0a04ba037c447078a332435a86ab0256379c20c8a56800f001c037813f084d03fe58d8b01031e2a7a023c0db0061001e1ee8177024605d44b58ee31dca011c06d87a7000e037c07f8109146103fe1ad835f1709011e09f8ef9008e05dc0918ee302d203fc1528018800f2e1c5c780071465011e0bb8123024e011c7728e1f01b609ac1598018824f011c77282b91c3e09aa023c13f02ea3b940d283dd084e387c77c8047024607c43ea410f82460062084c357145d025628381231b4e01042be80c9014614d404a818281d3138c27580e9145503ee15f84570581039621b80768007000c11240e3800624a206fc00305a903760018eda81b7000c2fe40d180062362061c0031151029600188ce8143000c463409d800623a2043c00310cd01e600188be80cb000c46d405d80060ac202ac00310ed013600188b2807f0134113805505520d3c1a8827b005d00ee27280a4802f000c40e400d80ba003401f801700da302c775845b100621240e390310796030c01d81cf1c6e210c0708aa680bb000c006803f109e112c22388431f32212200bc003108a0174006803f109e071c00b88491f321c04421401780060174006803f0b56213c07188410796005a02fc237030e071c8198dd114fe237c54d405d8006003428f803f07d6213c4018f811f1e040c4208849016a08742238fbd1b8d00ee001884f09fa003401f85ab00da200c0508841002f09f441a400d8006213c02e88510076211c00688491816211464287110c0a358c425883507a63624091841b12ea005c421405d8006213c02e88350b3200ec423800d10920f4c2e0844b1816210c2ab8d1b1b1205640b1405d8076211c006810310910036001884f088e214400686ff1ac6212c01d8847079601744228c9f1086315c63a8fa710990036001884f088e2fd4006405d8006213c22385c9184631a44cf88430b3a043c3438d4c8077000c428884f007621242238d64807721441f5805d00060fac427803b06963ba40a2815b0ce2210202ec00310a2213c225884317e638cc60a8065108205146a1403f80ba00fc424405d8006211c427805f10860174072884480bf000c684884e80bb211c001806d1006213c20f89ab106a402c420403f8006211c20f884f007e210c22580c717f22114384806d0c0e332c401403f807e0e1c422403f807e30541e68159106a16640078c36807f000c423884f018e210c20f884d0cb22fcc425403b80060f344228847109e00ec428803f108630545f9815900ca107c41a86590b32003c61b884c807f000c063884e8077211c42285db0076145c67d880308d61c546ae866f108600ac3e48ce5031a2bea01dc155007610fc422403b8006213c28b8cfb0e2a1c5c34b866f0c0e0f347c9884308961a2427e83611c9e33941b1858705e600ea00cc00301b500560e38c3080073ff441a8ffd0006404443c40039ffa000c00a8018807701ec10840198bb221a200ac01910e20c7c33286cf0e06133c10c85910b7a370438987110d0e301465c84d70ace156c01d8015101a160c01f888f193e0eec29083411f12225c04c89e2807f16747fc85050b22176c2db801906fe0cfc28b84630dbe13ec44b82e705d62ffc5b184b10a8201a42d9841b0ba1005610c8c051972156c2ce85b70796045c43587630ebe16b46a688750386144400a84fb1e81007610c8bf6800700fc001841f0b4200741e283eb0b22017468c84450d6a1aec64386ab0d0e1c343608de707e2355466581c50392017c7d482ad0baa20fc3be8885043201e465c405f8b220abc284812302fe1a7c130808680bb16447fe85d5111900fe7a680030f4621e201ec41f0b421ab437c8a5907dd00767fc85fb00323ff444d4003800600fc02e8583088637043888c050032007441e888104323fd45ff8cb9113212c42ad812c803b000c01f805d0b06110c6e087130d0e1aac3888c0518ce007401e8ff5193e229c20c887c807b169420f83c507e6326c6f385bd0e0600f421a814901f2049c31c805f1972085410c821f05a21cec41d82f30bfd017e20f85a50ab634ba01ec4d9064900761e2841f0b4a34d401e84cb003a379c64d81c906260ee4352863b013a39fa02ece1d00b900fe28480039ffa16942ec803f00ba0f1400189e51a29017600c8870807f156c2c5884b1106) (ReplayFast.packedGroup 6 0x14471a815907aa022c00b878b14be09842f681931df602ec13f8917020e240a01dc1590a3e3e4466e81a700a6048c71a83cd04fa337428f85f108b20aec2df8599022e09dc13a802f05be005c7c88be9009604847bf8a5f04c2387c0c983c100760804022893b019625044a440538b7e0f342cc81170096048413b82750a3e138c049802f05be02ac0298be901e1014e02985bf079a166408b827704ea024c01782df00963f2c3d381231c6a035c1ea8017019e38441308e1f0bda064c1e08201017609fc022890301d2041e49d8320815716fc1e68599022e012c090805304ee09d4049802f05be09f411583cd0b7e166408b827700ee09f4815810d1c6a114470f84c280a7024c2df83cd0b32045c13b827500ee09f428f84af1cd23dfc120902b04a2094c00b810d1caa331409180531b7a297c2a080bb04fe245c48c8949062602aa025c04b03620e62041c15701a1000e041810700060472041c083020e005c0e5811d1f5e049c2ba8d8900bd04d60bc80468007005c0018f94824f001c7d78427065e0a9a08ec0db1769041e5da8083148603840c38ee5023a15045d78107175504760c38083148603847728bab0b622eca083c46d174903d6676899a8177241c55240b581220e44795409b8b32041a041c581037a005a038c3bf0499005e02f801720162042024c4ff0019005e0068049103e005c507871100e215542f04071802e283c3888d570dfe30a46f14049900a01240188095002e417437f8c290e0e1a5c2cc84ff102601c41e68017089616640918fcb102a23841f340718432020c26b81368093026c146805d0b32005c10c8a0f016a1bcc82e86ff185232e41368561026e005c82e86ff190e1c1c332851f09fe01240388a750a0e15fc0b4409b816a026a03ac21904ce04d40ee8074816b0a3402e80d7002e058c0a281e30d91026e14682bb00ba166400b809b026e09b40f18e408137147c2df80831032141c00b821909fe111c35787070dfe1b3c6438c291972205c2ad80b50d7e205419c83bb193e090c24881c28107005c40c88171a12204a03ac6ff185232e4136828680e3147c024881910263bac68c881680bf02bc015c0550b1200ac40287a710e2111c03a88690b9a1bfc6438c2900be215c036886d0106332202fc055015e00ac40287a710e2111c2c485cd0dfe321c7ba806d10de401c436402b8056017c435834100aa02bc7e58871088e0a444348457001a408c42b405f815e00ac7e5887100aa1624683833d10de026c7578857002a0032015c187015e01542c4886d00be21ac27e8d1300e2351422583af0e0e1bfc384841b0d2e19bc643860706c2393c672847905ae0bbc05381c5031a062c65588711ca60f840158a6902e22b5202fc0af00aa017c7cc8bf31c6630540e18869028a1a7437f8c291eae215c295811d068d017e43680af00aa21c4223833f0136017c07a80ba8137015422385891a1a21a202fc0550b1221b44388507015e147c223805f0136370c0a28d0b207d017e02a8871088e21b4057805f10ad02be0938879015e01542c4886f0aa621c41e6843d02b605143388868824f21e402a8589024e21b40bb868910d505de09380af01b601540bb88711c5e00620bbc429088e11a45f1412781b605dc2278871024e150c00c412790f2049c02a417790f202bc06d80551a4a2844438832b024f36e443540af90f2049c43880550b12036c223855310de2f8c22e80ae824f01542c48f93201e040c436886f19f61c443028d1310d501d62ed805500da01d405d407180aa112c093807110e1049e02a8feb00aa112c28d885709a613f420d8d090b122fe44378e5f0e0e1bfc7ba85670d2e321c402812706c21f340f682d7028a088c15a83df055101c628d885700aa01c4063886e80e30ebc27e835508a23dd44c9841b00e207d20b4c3bb134e40147a341658b7e0592004ceaf001104ae294812a81e70ccc0794167830e37320b2c50707b5056e0ad89fe82c73ba41e68599024638d41f38a5f0515047610a8292821b10ec0b340df8b56387a065c5191555000600082b71f5d02ee42b805510e221b42b1800c815f268c43640759ec6372405d81531e7e0acc1138075133e032c05786ff01be173a057cc871ec6372405d81531e7e0acc1138075133e032c136810d10e2336405785cb0b4206fa086cdc910f237240a98f3f0aee3ddc22f886e8197054c1598227023a043203ac5770ae20acc291822303d207542818c6f0fc60dec06582cf04c5013e027807482af22f4462825f119905262258445014903be50f8a3f14760d74510403f82ca00fa076c0ef01d904fe49e8d1d122903b607680e114cd04d627f8133042e156c4d28662825f13f4225898e825b107c08440df8896037a095c45b074d02a67ef847680bf02a402f41298a622fe2004c45b1dd616fc004889d07760b4412a8aa6824f096c14b40f5800236a2055c3f91649012600b80ab01ea012472a85e90b7e205440288190b120cfc2cc8447085a17341e18709022e181c7ef84471fd611d440983ad0191040663386050355012607a84650092005c40880f5102e205423280c710260d1c10a8589001a355c37f8c291fa20a4a07ac0ab0bf2000c2ba8817002e20540638589102604d468d881880a7076c1e683e31c6a04040868e6a809709dc13a8053059a))) (q (ReplayFast.packedGroup 6 0x9b42c4815d0019009e013806d0011009e00480410a3e00a42df80530b52015c01e8079014a021c02c8015016e01540078599022e0f3c0138036807b01e402b80530b5201042dd803d1e1a351c52882ef005202940e1833f1bce016c356403d80ae00a402985bb097202940e1833f078a162c01e805b942a0032029c04100a6107c05040538082014a02bc0410141014e050807900ae014c0684059875e06da029c3c507421964469801509622ffc0e140418052029402c8053002e1b447ba85bb010e010410e833f00b619d402a810b001a28540e1405980a6005c7ba845f002a015c22280870082087428d805900b701542d585bf09ae083a02cc3af079619d433b866f0c0e393c7f4847480af00a40524053830e0022028c44b088a0272026c3cb0b5616fc1078d89019201c40074043883e168435486f31bce16cc17784b11e1901060368078805b0f741ba804c80470ef4172401f9a8e015c1de837480030054000801e800f053c0a88006803f01b415b81870a3e00a42df901507c2351c00f81a5033a065c03481a1004600b4106805f19120a1a016c5070082060c051836906e208ac044802d017e017a020c05d03ca0814020841f03bd010646080a1088e2992011c5a90951007e1f082b70a3e16fc00f836d06ca06140be805d012629f200fc5d101ba27f2003c50703ca29f4021801e8003005428f82611c3e0004003806904d63f4a000c015000217ac2f68e1f04c201b40c385070a3e16fc02f8599024607f40858095019e09ac25e82d3095e3a0c2a68051037605440b9800f122a07ac53280fd0046041407740019c3e098415b85bf01e6384421381410082038c0d78c950002260c05682a680830adc0298151035e01040b9800080a705f413580a314fa0592026c3590029009e0fd80d8804b112c00ac04d002a009445a401d9aaa016423a4015801201b428f801d0b2a009c2238015115a3e3c7ba8137113a2174136903b1b8d005608086f30d86111c2c48dc70b42107c6aa86ff08ea321c8038014804f00a4457401d805222bc0e180090a3e00744568f8f1eea009c44e401d8d3a1c2430386ff190e1c1435584f7048e111c73f85a1083e014c00e4027801201b401388aa80a7355425a899303f2326a013c4f7082a2172012c04d02c20032011cb5715ca2dbc4b48a88803b107c52340158f6e1ee432d40138b4213343698eb6801300742df805f00463bac22d80090026402c0314009803a008c77585ab002e017c012829100120aec1e5827c802700940138013018a008c00e8017115e16240298eaf001a00544314053804e004c00b81c7003a008c77580251b8e1c2c30482c50e12181c37f8c290e0e1b5c3cc879d08b6017c2cc837f11460aec11b805308fa0edc1da82691c8209b409b40538b5616fc20d85b10b5e083c1e5839b04da027c17781ef0c163d52011c017038e017c0138013004a014c0628dc70e12181c0118d551181008e0628dc70e12181c37f8c87002e071c1488ccb0046355420d814501722282029c05f004e004c012801d0a52402c2c4801700a6228409688a280a7005c14888c1083e01da013c05f002e071c0128031003a3f2c2948027004a00c400e8fcb19fe005c460829105562282013c589002e107c084812f115e0aac03b88a2804b00742df8017038e3f2c052802719fe0284012804d00be048c1dd82d12012327c20b80c904424114143402780aa00747e580a5004e014c2f5900b002e071c2df80c3028e018c02688e7088a009435d8c870142193c360820f032211e402d80a7075a04aa031c3411552141c2444053802e00740e38eeb0142107c5968d8b1755009e2cc8017014a071c29485bf08b617b42f480a1083e0094026834120160eec2838373018603241ec81eb028e2c4a012c3c5088a334c6128d54803b022c00b81c700be16640148025051a16fc052814700f2014c325804d010e147c283801d08ca16ac1e5813707b2362400780c90846030404b401d8052017c00b81c701160294012814700f2014c02685070a3e166414685bf001a086400e86fb004e19dc1e180a10c9a36242d581370322026c21283d90192029c031408b8052005c012829100be22e40e38701115e147c03b841b083e40044604077802e071c045867f0d8611ec1d68cad00ed022e507800c80ef048c283854f0192153408584b10a1e070a012c02900be402c0128017038e01dc451844702021b0c6aa88a080df227c03788a080ef071c1e588a3088e040436180a8804b00940614053888a052c3e640138052036a000c51f192601b46ac8c950aea15dc2b58e1f04c238540008185054e1e2c02e828704d6004c0588ff7092e03c2028c0b51e56023c260404f8246017a014c05f005216ac2bb856b079a147c0918e3507ce037c1438163016201440f381d7068e0bb2014c0290b7e0f342ca811700be0f3403b827502463ba41a4805080973d0c0be404589c2013c07a402980be048c01483cd0b320f9a01dc8ad014221844508129116d00a61e680771dd20f3403b85bf0b32045c02581211e2209d428f80530076392427981c10a4a411401485f119ba2fa40d381231c6a0a0c0b68173027e116400b82610326245c49a80451292032a022c3b1076a22aa01dc5bf079a01dc0298599022e012c0908f1104ea00ec26087a70246) (q (ReplayFast.packedGroup 6 0xc002401388ba000e00180a51552356c00a4007802600148078977002e001c0e3800d005300ec59840138206302c00940038336068c0ca81a10005000600088d080470004098401f800237aa00ec00101b5006e0008466801f0004464400980020192002c001000a0264004801301b6003c00e8023003e2f8c00d898317ae3844333401b8002036c5e5809900460d5470c802913d62ed45e58bdf062a061c0ce819703422c0400d8b1b153e08244f040298002036c04c803300523b8c76c817d169226140a9814f01a618c45da861f0492086c0468c030a8a2a7200ec001001e004c0048e19000a036c00a8be300a20d6c67e8fdb17ad003e00080090026036c1f5818700be048c55e8dcd16020f2c70c8a1117c6402c6c481d90032003c0a480148033000452640058002002406d8a45000204d4000800501b6002452280af000216641f5800901b6048c55e81150c621a2c4c189eb0fda03ac1998ff3177a0b4c1aa8f0317950016000800901b600145a480010012036c52280010269001600c8001038a002406d898313d60ccc52287ed1cea028c5088b0111ee3b641c483430806001405740198002002406d8019003a05bc522401d80020024009818701b6373455e4019800204940e2800901b6011c00c80010012004c0dd81bd030e036c4c1817d1d1e2594042401982f62912004c00100320024009818701b6013c00e802b08c600b4211842511fa2aec2388ab700be166418587ed02fa06bc55a402d800200ac23183eb003a013c00c8013030e036c6e6890a8057000402780090026036c2298155079a3e4c3d68351069e01040258331137a3f644cd401d8002013c004801301b62aac00e815508a6058c057401d8002007400c4029a14200b200cc0010012004c06d8029003206a401b8acf154605bc5118afd00f600f200cc0010052002400980db00562b3c551803f02f62bf4238846f15ea2be43f680eb214203541fb8ff30686046c7e3802f024638ac00c403f800200a406d802b15462b0c0048acf144601f457e803d81a611bc57c80d507ba2bbc573835f042500ae00080090026036c0d981b5007a00ac5d6846f176100ae000802b01b60024555800101b6004c00481b5132a06040218463007e043a021c40d080e078402f402b8002036c0048043155605ec01540438002036c0098009036606d401e802b02f6242a015c04f02fd00a6000801301b600ac01b80290002036c00981b3001229b40da803d016500a600080db002600ac01b8009159e00a400080db002600ac088800902fa00de0d481ad14b900ae000801301b600ac0d781a915c100ae00080a70222002400980db005600dc01e8a0313f901061a8834500963f2201ec0010372262c09e84631df23b5438e87ac806f0444004817c8057000408880090026036c0da8acf02fa00a60008ac301ee2bf4238846f15ea2be43f680eb1fe60ccc57383550c6a2bbc3c083fb07d10076009846307d6059a004c0010026067c0d2818701b6007423183eb00122b846e68ab48013000400e84630026068c0cf8199034a061c000817507d6036c0048b1715c22ec451c807f01f21a3c6ff401d8002004c0d2803f01b6006400981030332058a009c00101b6004c00e805f00c20afc014802b006e00ee0b68030806f000423580171e2a263420680e4805700042e08f13008a3c52014c0010026017c03082bf002e036c67c40278002011a00ec0010026036c5da8d8d1dae004e009800108d2036c5da800101b611a40138017003a141c01484e9005603fc0b68046805704e484b854e8053000407d40278002036c2348a111ba23c7c0478523023a024400e85070231007600080db08d2284400a815f17ae009c00e8dd1049603d40f9401d8002036c00e8001002e036c0e9816b027603fa013c00102be005423480db0a06009c0e980e703ee01cc77d40278002036c5eb8015003b29141ad8be28027000406d846919aa005a006c001057d002600080db1509001e0ad80018012000415b867300550006000800703da00240c38029018601b402488a3113e1e1c3c1858917f2391c383806707920f1c00640078026001c02a4013800e000480580c2800f00540038008801b020411f400780be003480580010052228c223900b0246166403680010b7e004c2d58f75041e0134185885b0192001c3f68f831905004e805806f00030024009803700da009c146801d00020d54684803a8003009c00984470092173c383866500da00dc2c4801d00be048c28f80150002003401e8fd3008236241e18e4700ea217a020ce11076500f610c812304ca01ac099823303ba02641438023084e322200ec0270092009c0098447006e01b401485cf0e0e1c1437f87090b121a1c6438607007a020c00682190b7222dc3c78791083e346400e403d804e004c22385cf0e0e1a5c03680370b12181402f85990b7e16a402188b71c8e0f0c08b800f002a3fac6ca8360801f02dc0074013806e01b402f8123004e00a4024803d118222e420f8eb7018e004c383801509621b5c05b8bff001e070c81a8287010631047a4403d804e017c02481230b12172c01e8075001900f60148862806f01b402f8027005216fc2d5820f0da23dd4136803710c622e47f281290b121c3400a870b0216292201bc027088e16ac2df805f041e) (ReplayFast.packedGroup 4 0x740028003004e000400b81c700be0aac0068b3102f23e240128bb080030014003800300120004008800f08ba002a008c4471b8e1c1434385891a1233dc00a84b12011002e00180070012345c0004009a01e0012003c0270b3a00140018007098a13f42ee80150e2640241dd86870962133420d89fd02f23e22003c0030b1200442e5400380be001c0048019000a002c00180a50026048c00d80151c3a028200dc50718960eec1a08417004208dc05e81af048626544a58937019a25e200cc0050016000c003845d0027402c00480a50dda2ed45a480190d72007c11b8fa1153e00543e680cd0311002e001900b002e071c0068b308007000c0058013023e14b40a1800d0071004e71b8cc10aa1000e0028007030e002c0e29009002a004c091800300522ad458b80f7022600c431581790c86053451c4003834a000a009c44517c606945d8400b800e0014005801300462ed400d802b1116102c47f853c805707140148017131a3b9c51e4023800a00ac0e78cc101da038429e801b08121014011402b823e14b400640138016005c7058005038a00d409c811f0a5a00340148bb5072e2632005c007000a14840c381cd0396004c77c802b0346067c0d289d9147a0eec29d85450416137c005402b800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21907 : (runProg 6 (evenMask 217) (s21907,get4 s21907 0) p21907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h28 h30 h31 h32 h47 h48 h60 h64 h78 h86 h91 h96 h106 h110 h112 h120 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21907 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4905 u26 26) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u91 91),(R Z6678 u47 47),(R Z967 u91 91),(R Z967 u91 91)⟩,Z2224,Z3323⟩,⟨⟨(R u1 Z192 1),(R Z5332 u26 26),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1331,(R (R Z7006 u31 31) u47 47),Z1331,Z1331⟩,(R u57 (R u53 Z2518 53) 57),Z3619⟩,⟨⟨(R u65 Z421 65),(R Z5990 u30 30),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1799,(R (R Z7291 u47 47) u64 64),Z1799,Z1799⟩,(R u53 Z2763 53),Z3874⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z6310 u30 30),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1984,(R (R Z7686 u47 47) u64 64),Z1984,Z1984⟩,(R u121 Z2943 121),(R Z4312 u26 26)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4968,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1062 117),(R Z6761 u47 47),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u60 (R u48 Z2259 48) 60),Z3380⟩,⟨⟨(R Z254 u14 14),(R (R Z5422 u27 27) u91 91),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1495,(R Z7044 u31 31),Z1495,Z1495⟩,Z2623,Z3689⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z6062 u30 30),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u4 Z1837 4),(R (R Z7444 u30 30) u31 31),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u120 (R u117 Z2835 117) 120),(R Z4060 u26 26)⟩,⟨⟨Z739,(R Z6398 u64 64),Z739,Z739⟩,⟨Z2024,(R Z7782 u31 31),Z2024,Z2024⟩,(R u60 (R u57 Z3002 57) 60),(R (R Z4346 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5088 u27 27) u86 86) u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1156,(R Z6873 u64 64),Z1156,Z1156⟩,(R Z2346 u110 110),Z3430⟩,⟨⟨Z329,(R (R Z5473 u27 27) u91 91),Z329,Z329⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z7185 u47 47),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u120 Z2705 120),Z3758⟩,⟨⟨(R u68 Z587 68),Z6142,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u117 Z1900 117),(R Z7480 u47 47),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 Z2902 120),(R (R (R Z4132 u27 27) u86 86) u91 91)⟩,⟨⟨Z756,(R Z6492 u64 64),Z756,Z756⟩,⟨(R Z2078 u112 112),(R Z7822 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 (R u117 Z3148 117) 121),Z4492⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5213 u27 27) u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1180,(R Z6931 u64 64),Z1180,Z1180⟩,Z2447,Z3506⟩,⟨⟨(R u68 Z365 68),Z5572,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u106 Z1743 106),(R (R Z7264 u31 31) u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u117 Z2740 117),Z3805⟩,⟨⟨Z639,Z6226,Z639,Z639⟩,⟨Z1945,(R (R Z7631 u47 47) u64 64),Z1945,Z1945⟩,(R u57 Z2922 57),(R (R (R Z4254 u26 26) u27 27) u91 91)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z6614 u110 110),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z7849 u47 47) u110 110),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R (R (R Z3234 u31 31) u47 47) u64 64),Z4604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4940 u26 26),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1002 68),(R Z6694 u110 110),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2232,Z3339⟩,⟨⟨(R u65 Z207 65),(R Z5357 u26 26),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1339,(R Z7013 u47 47),Z1339,Z1339⟩,(R u121 (R u117 Z2550 117) 121),Z3635⟩,⟨⟨(R u65 Z428 65),Z6006,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1813,(R Z7304 u47 47),Z1813,Z1813⟩,(R u117 Z2784 117),Z3878⟩,⟨⟨Z706,Z6326,Z706,Z706⟩,⟨(R Z2001 u47 47),(R (R Z7745 u30 30) u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u60 (R u57 Z2947 57) 60),(R (R Z4316 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5000,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),(R Z6792 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2295,Z3386⟩,⟨⟨Z301,(R (R Z5429 u27 27) u91 91),Z301,Z301⟩,⟨Z1499,Z7076,Z1499,Z1499⟩,Z2660,Z3718⟩,⟨⟨(R Z515 u12 12),Z6077,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u68 Z1853 68),(R Z7456 u31 31),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2846 117),Z4076⟩,⟨⟨Z744,Z6426,Z744,Z744⟩,⟨Z2028,(R (R Z7787 u31 31) u110 110),Z2028,Z2028⟩,(R u121 Z3036 121),(R (R Z4364 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5094 u27 27) u86 86) u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1161,(R Z6892 u31 31),Z1161,Z1161⟩,Z2356,Z3446⟩,⟨⟨Z334,(R (R Z5480 u27 27) u91 91),Z334,Z334⟩,⟨(R u1 Z1663 1),Z7196,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2723 53),Z3763⟩,⟨⟨Z619,(R Z6166 u64 64),Z619,Z619⟩,⟨(R u117 Z1909 117),(R (R Z7487 u47 47) u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u120 Z2906 120),(R Z4160 u86 86)⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R (R Z6554 u30 30) u110 110),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u57 Z2102 57),(R (R Z7829 u64 64) u110 110),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3179 u64 64),Z4518⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5313 u26 26) u27 27) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z6942 u110 110),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R Z2451 u112 112),Z3538⟩,⟨⟨(R u68 Z372 68),Z5794,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u106 Z1752 106),Z7272,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u117 Z2744 117),Z3833⟩,⟨⟨(R u78 Z679 78),(R Z6254 u30 30),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1957,(R Z7655 u31 31),Z1957,Z1957⟩,(R u57 Z2929 57),(R Z4260 u26 26)⟩,⟨⟨(R Z911 u86 86),Z6630,(R Z911 u86 86),(R Z911 u86 86)⟩,(R (R u106 Z2188 106) u110 110),Z3243,Z4626⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4952 u27 27) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),(R (R Z6708 u47 47) u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2237,Z3353⟩,⟨⟨(R u65 Z214 65),(R Z5365 u26 26),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z7024 u47 47),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,Z2581,Z3644⟩,⟨⟨Z440,Z6022,Z440,Z440⟩,⟨(R u4 Z1822 4),(R Z7364 u31 31),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2817 53),Z3882⟩,⟨⟨(R (R Z729 u31 31) u47 47),Z6342,(R (R Z729 u31 31) u47 47),(R (R Z729 u31 31) u47 47)⟩,⟨Z2007,(R (R Z7758 u30 30) u64 64),Z2007,Z2007⟩,(R u121 (R u106 Z2978 106) 121),(R (R Z4327 u27 27) u91 91)⟩⟩,⟨⟨⟨Z35,(R (R Z5057 u26 26) u86 86),Z35,Z35⟩,⟨(R Z1098 u30 30),(R Z6842 u30 30),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R Z2319 u47 47),Z3417⟩,⟨⟨Z306,(R (R Z5448 u27 27) u91 91),Z306,Z306⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z7138 u31 31),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,Z2666,Z3733⟩,⟨⟨Z541,(R Z6090 u47 47),Z541,Z541⟩,⟨(R u68 Z1860 68),(R (R Z7460 u31 31) u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u120 Z2891 120),Z4102⟩,⟨⟨Z748,(R Z6448 u64 64),Z748,Z748⟩,⟨(R u48 Z2035 48),(R (R (R Z7793 u31 31) u64 64) u110 110),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u60 (R u28 Z3072 28) 60),Z4392⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5101 u27 27) u86 86) u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1166,Z6902,Z1166,Z1166⟩,Z2439,Z3488⟩,⟨⟨(R u4 Z341 4),(R (R Z5487 u27 27) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u65 Z1698 65),(R Z7226 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2728 53),Z3784⟩,⟨⟨(R u78 Z627 78),Z6178,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u117 Z1917 117),(R (R Z7561 u47 47) u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u120 Z2910 120),(R Z4192 u26 26)⟩,⟨⟨(R u1 Z814 1),(R Z6570 u31 31),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7836 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R Z3183 u30 30),Z4530⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5319 u26 26) u27 27) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1254 57),Z6964,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u48 Z2469 48),Z3591⟩,⟨⟨(R u68 Z379 68),Z5954,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1771,(R Z7279 u110 110),Z1771,Z1771⟩,(R u117 Z2751 117),Z3858⟩,⟨⟨(R u78 Z684 78),(R Z6278 u110 110),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1969,(R Z7666 u64 64),Z1969,Z1969⟩,(R u121 Z2934 121),(R Z4280 u26 26)⟩,⟨⟨(R Z916 u86 86),Z6646,(R Z916 u86 86),(R Z916 u86 86)⟩,(R Z2212 u47 47),Z3258,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4958 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),Z6719,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2241,Z3372⟩,⟨⟨Z228,(R Z5392 u26 26),Z228,Z228⟩,⟨Z1476,(R (R Z7031 u47 47) u110 110),Z1476,Z1476⟩,Z2602,Z3682⟩,⟨⟨(R u78 Z472 78),Z6042,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u4 Z1831 4),(R (R Z7394 u64 64) u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2821 53),Z3886⟩,⟨⟨Z735,(R Z6366 u31 31),Z735,Z735⟩,⟨Z2014,(R (R (R Z7767 u30 30) u47 47) u64 64),Z2014,Z2014⟩,(R u121 (R u106 Z2982 106) 121),(R (R Z4337 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5076 u26 26) u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1135,(R (R Z6855 u31 31) u64 64),Z1135,Z1135⟩,Z2334,Z3424⟩,⟨⟨Z322,(R (R Z5456 u27 27) u91 91),Z322,Z322⟩,⟨Z1599,(R Z7166 u64 64),Z1599,Z1599⟩,(R u120 Z2693 120),Z3739⟩,⟨⟨(R u68 Z574 68),Z6110,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1871,(R Z7473 u64 64),Z1871,Z1871⟩,(R u120 Z2896 120),Z4120⟩,⟨⟨Z752,Z6474,Z752,Z752⟩,⟨(R Z2053 u56 56),(R Z7807 u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 (R u53 Z3122 53) 57),Z4471⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u12 12) u20 20),(R Z5207 u26 26),(R (R (R u4 Z158 4) u12 12) u20 20),(R (R (R u4 Z158 4) u12 12) u20 20)⟩,⟨Z1176,(R Z6913 u110 110),Z1176,Z1176⟩,Z2443,Z3500⟩,⟨⟨(R u4 Z351 4),(R (R Z5501 u27 27) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1734 u42 42),(R Z7259 u31 31),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2735 53),Z3791⟩,⟨⟨(R u78 Z634 78),Z6206,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1937,(R Z7624 u47 47),Z1937,Z1937⟩,(R u57 Z2917 57),Z4236⟩,⟨⟨(R u65 Z849 65),(R (R Z6600 u31 31) u64 64),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z2164 106),(R Z7842 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z3209 u110 110),Z4552⟩⟩,⟨⟨⟨Z175,(R (R (R Z5326 u26 26) u27 27) u91 91),Z175,Z175⟩,⟨(R u121 Z1279 121),(R Z6995 u30 30),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R u48 (R Z2478 u47 47) 48) u64 64),Z3596⟩,⟨⟨(R u1 Z398 1),Z5970,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1787,(R Z7286 u64 64),Z1787,Z1787⟩,(R u53 Z2759 53),Z3862⟩,⟨⟨(R u78 Z692 78),(R Z6292 u64 64),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1974 u110 110),(R Z7681 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2939 121),(R Z4306 u26 26)⟩,⟨⟨(R Z943 u27 27),(R Z6662 u47 47),(R Z943 u27 27),(R Z943 u27 27)⟩,Z2219,Z3263,Z4688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4906 u27 27) u86 86) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z968 u91 91),Z6682,(R Z968 u91 91),(R Z968 u91 91)⟩,Z2225,Z3327⟩,⟨⟨(R u1 Z193 1),(R Z5334 u26 26),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R Z1335 u92 92),(R Z7007 u31 31),(R Z1335 u92 92),(R Z1335 u92 92)⟩,(R u57 (R u53 Z2524 53) 57),Z3620⟩,⟨⟨(R u65 Z422 65),(R Z5994 u31 31),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1802,(R Z7292 u64 64),Z1802,Z1802⟩,(R u120 (R u117 Z2780 117) 120),Z3875⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z6314 u31 31),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1990,(R (R (R Z7740 u30 30) u31 31) u64 64),Z1990,Z1990⟩,(R u121 Z2944 121),(R (R Z4313 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4970,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1064 117),(R Z6763 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u106 Z2270 106),Z3382⟩,⟨⟨(R u78 Z263 78),(R (R Z5423 u27 27) u91 91),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1496,(R Z7052 u64 64),Z1496,Z1496⟩,Z2633,Z3690⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z6066 u31 31),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u4 Z1838 4),(R (R Z7452 u30 30) u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u120 (R u117 Z2836 117) 120),(R (R Z4062 u27 27) u91 91)⟩,⟨⟨Z740,(R Z6414 u31 31),Z740,Z740⟩,⟨Z2025,(R (R Z7783 u31 31) u110 110),Z2025,Z2025⟩,(R u57 Z3010 57),(R (R Z4350 u27 27) u91 91)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5090 u27 27) u86 86) u91 91),Z88,Z88⟩,⟨Z1157,(R (R Z6880 u64 64) u110 110),Z1157,Z1157⟩,Z2347,Z3441⟩,⟨⟨Z330,(R (R Z5475 u27 27) u91 91),Z330,Z330⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z7187 u64 64),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R Z2716 u124 124),Z3759⟩,⟨⟨(R u68 Z590 68),Z6146,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u117 Z1903 117),(R Z7482 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u120 Z2903 120),(R Z4134 u86 86)⟩,⟨⟨Z757,(R Z6538 u30 30),Z757,Z757⟩,⟨Z2083,(R Z7824 u47 47),Z2083,Z2083⟩,(R u121 (R u117 Z3149 117) 121),Z4496⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5214 u27 27) u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1181,Z6934,Z1181,Z1181⟩,(R Z2448 u112 112),Z3527⟩,⟨⟨(R u68 Z366 68),Z5655,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u106 Z1746 106),Z7266,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u117 Z2741 117),Z3806⟩,⟨⟨Z640,(R Z6230 u64 64),Z640,Z640⟩,⟨Z1948,(R (R Z7649 u30 30) u47 47),Z1948,Z1948⟩,(R u57 Z2926 57),(R (R (R Z4255 u26 26) u27 27) u91 91)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z6618 u47 47),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R (R Z7850 u47 47) u64 64) u110 110),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R (R (R Z3235 u31 31) u47 47) u64 64),Z4614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4941 u26 26),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),(R (R Z6698 u64 64) u110 110),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2233,Z3341⟩,⟨⟨(R u65 Z208 65),(R Z5361 u26 26),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1340 u92 92),Z7016,(R Z1340 u92 92),(R Z1340 u92 92)⟩,(R u121 (R u117 Z2551 117) 121),Z3637⟩,⟨⟨(R u65 Z430 65),Z6010,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1814,(R Z7306 u64 64),Z1814,Z1814⟩,(R u117 Z2785 117),Z3879⟩,⟨⟨Z707,Z6330,Z707,Z707⟩,⟨(R Z2003 u47 47),(R (R Z7747 u30 30) u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u60 (R u57 Z2948 57) 60),(R (R Z4322 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5030,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u86 86),Z6823,(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2304,Z3412⟩,⟨⟨Z302,(R (R Z5443 u27 27) u91 91),Z302,Z302⟩,⟨(R u78 Z1532 78),(R Z7081 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2661,Z3719⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z6078,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u68 Z1854 68),(R (R Z7457 u31 31) u110 110),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2847 117),Z4080⟩,⟨⟨Z745,Z6430,Z745,Z745⟩,⟨Z2029,(R (R Z7788 u31 31) u47 47),Z2029,Z2029⟩,(R u121 Z3037 121),(R (R Z4368 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5096 u27 27) u86 86) u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1163,Z6895,Z1163,Z1163⟩,(R u48 Z2362 48),Z3462⟩,⟨⟨(R u4 Z335 4),(R (R Z5482 u27 27) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u1 Z1672 1),(R Z7198 u110 110),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u53 Z2724 53),Z3775⟩,⟨⟨(R Z620 u14 14),(R Z6168 u64 64),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u117 Z1911 117),(R (R Z7528 u30 30) u47 47),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u120 Z2907 120),(R Z4166 u86 86)⟩,⟨⟨(R u78 Z785 78),(R (R Z6558 u30 30) u47 47),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z7831 u47 47) u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R (R Z3180 u30 30) u64 64),Z4520⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5315 u26 26) u27 27) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z6943 u47 47),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,(R Z2452 u112 112),Z3540⟩,⟨⟨(R u68 Z373 68),Z5823,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u106 Z1755 106),(R Z7274 u110 110),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u117 Z2745 117),Z3837⟩,⟨⟨(R u78 Z680 78),Z6262,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1962,(R (R Z7656 u31 31) u110 110),Z1962,Z1962⟩,(R u121 Z2930 121),(R Z4268 u26 26)⟩,⟨⟨(R Z913 u86 86),Z6634,(R Z913 u86 86),(R Z913 u86 86)⟩,Z2189,Z3244,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4954 u27 27) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1018 u92 92),(R Z6710 u64 64),(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z2238,Z3355⟩,⟨⟨(R u65 Z218 65),(R Z5368 u26 26),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z7026 u64 64),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,Z2582,Z3647⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),(R Z6026 u64 64),(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨(R u4 Z1825 4),(R Z7365 u31 31),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2818 53),Z3883⟩,⟨⟨Z732,(R Z6346 u64 64),Z732,Z732⟩,⟨Z2008,(R (R Z7762 u30 30) u64 64),Z2008,Z2008⟩,(R u121 Z2979 121),(R (R Z4328 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5058 u27 27) u86 86) u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1100 u30 30),(R (R Z6844 u30 30) u110 110),(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2320,Z3418⟩,⟨⟨Z307,(R (R Z5452 u27 27) u91 91),Z307,Z307⟩,⟨Z1593,(R Z7139 u31 31),Z1593,Z1593⟩,(R u60 Z2668 60),Z3735⟩,⟨⟨(R Z543 u91 91),Z6094,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u68 Z1862 68),Z7462,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u120 Z2892 120),Z4104⟩,⟨⟨Z749,(R Z6454 u30 30),Z749,Z749⟩,⟨(R u48 Z2039 48),(R (R Z7794 u31 31) u47 47),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R u60 Z3073 60) u64 64),Z4400⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5130 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1167,(R Z6908 u31 31),Z1167,Z1167⟩,Z2440,Z3493⟩,⟨⟨(R u4 Z345 4),(R (R Z5494 u27 27) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u65 Z1700 65),(R Z7237 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2729 53),Z3786⟩,⟨⟨(R u78 Z628 78),Z6182,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1919,(R (R Z7596 u30 30) u64 64),Z1919,Z1919⟩,(R u120 Z2911 120),(R (R Z4194 u27 27) u91 91)⟩,⟨⟨(R u1 Z823 1),(R Z6578 u31 31),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2121 121),(R (R Z7837 u47 47) u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3199,Z4536⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z5321 u26 26) u27 27) u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1268 121),Z6965,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u48 Z2472 48),Z3593⟩,⟨⟨Z387,Z5958,Z387,Z387⟩,⟨Z1776,(R Z7280 u47 47),Z1776,Z1776⟩,(R u117 Z2752 117),Z3859⟩,⟨⟨(R u78 Z686 78),(R Z6282 u47 47),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1971 u110 110),(R Z7672 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2936 121),(R Z4284 u26 26)⟩,⟨⟨Z917,(R Z6652 u64 64),Z917,Z917⟩,Z2213,Z3259,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4960 u27 27) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1036 53),Z6725,(R u53 Z1036 53),(R u53 Z1036 53)⟩,Z2242,Z3373⟩,⟨⟨(R Z249 u14 14),(R Z5396 u26 26),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1478,(R (R Z7033 u64 64) u110 110),Z1478,Z1478⟩,Z2607,Z3683⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z6046,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u4 Z1833 4),(R (R Z7396 u47 47) u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2822 53),Z3898⟩,⟨⟨Z736,Z6374,Z736,Z736⟩,⟨Z2018,(R (R Z7768 u30 30) u64 64),Z2018,Z2018⟩,Z2999,(R (R Z4338 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5077 u26 26) u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1150 u31 31),(R Z6860 u47 47),(R Z1150 u31 31),(R Z1150 u31 31)⟩,(R Z2342 u110 110),Z3425⟩,⟨⟨Z323,(R (R Z5458 u27 27) u91 91),Z323,Z323⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z7169 u64 64) u110 110),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u120 Z2698 120),Z3741⟩,⟨⟨(R u68 Z577 68),Z6114,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u53 Z1874 53),(R Z7475 u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u120 Z2897 120),(R (R Z4125 u26 26) u86 86)⟩,⟨⟨Z753,(R Z6478 u110 110),Z753,Z753⟩,⟨(R u120 Z2059 120),(R (R Z7814 u64 64) u110 110),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 (R u53 Z3123 53) 57),Z4472⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5208 u27 27) u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1177,(R Z6914 u47 47),Z1177,Z1177⟩,Z2444,Z3501⟩,⟨⟨(R u4 Z352 4),(R (R Z5508 u27 27) u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1736 u42 42),(R (R Z7261 u31 31) u110 110),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u53 Z2736 53),Z3793⟩,⟨⟨(R u78 Z635 78),Z6210,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1939,(R (R Z7627 u47 47) u110 110),Z1939,Z1939⟩,(R u57 Z2918 57),Z4248⟩,⟨⟨(R u65 Z851 65),Z6602,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z2176 106),(R (R Z7843 u47 47) u110 110),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3211,Z4590⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5328 u26 26),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),(R (R Z7000 u30 30) u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R u48 (R Z2479 u47 47) 48) u64 64),Z3613⟩,⟨⟨(R u1 Z401 1),Z5974,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1788,(R (R Z7287 u47 47) u110 110),Z1788,Z1788⟩,(R u53 Z2760 53),Z3866⟩,⟨⟨(R u78 Z695 78),Z6294,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1975 u110 110),(R (R Z7682 u47 47) u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2940 121),(R Z4308 u26 26)⟩,⟨⟨Z956,Z6666,Z956,Z956⟩,Z2220,(R u120 Z3292 120),Z4692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4937 u26 26) u27 27) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z969 u91 91),(R Z6686 u64 64),(R Z969 u91 91),(R Z969 u91 91)⟩,Z2226,Z3331⟩,⟨⟨(R u65 Z202 65),(R Z5339 u26 26),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1337 u92 92),(R (R Z7008 u31 31) u64 64),(R Z1337 u92 92),(R Z1337 u92 92)⟩,(R u121 (R u117 Z2538 117) 121),Z3632⟩,⟨⟨(R u65 Z424 65),Z5998,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1803,(R Z7298 u31 31),Z1803,Z1803⟩,(R u120 (R u117 Z2781 117) 120),Z3876⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z6318,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1996,(R Z7742 u30 30),Z1996,Z1996⟩,(R u121 Z2945 121),(R (R Z4314 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4971,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),Z6781,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u106 Z2272 106),Z3384⟩,⟨⟨(R Z277 u86 86),(R (R Z5425 u27 27) u91 91),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1497,(R Z7073 u31 31),Z1497,Z1497⟩,Z2634,Z3691⟩,⟨⟨Z493,Z6070,Z493,Z493⟩,⟨(R u68 Z1848 68),(R Z7454 u31 31),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2843 117),(R (R Z4064 u27 27) u91 91)⟩,⟨⟨Z741,Z6418,Z741,Z741⟩,⟨Z2026,(R (R Z7784 u31 31) u47 47),Z2026,Z2026⟩,(R u57 Z3011 57),(R (R Z4352 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5091 u27 27) u86 86) u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1158,(R (R Z6882 u47 47) u64 64),Z1158,Z1158⟩,(R u48 Z2350 48),Z3443⟩,⟨⟨Z332,(R (R Z5476 u27 27) u91 91),Z332,Z332⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R Z7193 u31 31),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,(R u53 Z2721 53),Z3760⟩,⟨⟨Z599,(R Z6154 u110 110),Z599,Z599⟩,⟨(R u117 Z1905 117),(R (R Z7483 u47 47) u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u120 Z2904 120),(R Z4144 u86 86)⟩,⟨⟨Z758,(R Z6542 u30 30),Z758,Z758⟩,⟨(R u57 Z2095 57),(R Z7826 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3158,Z4508⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5216 u27 27) u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1182,(R Z6937 u31 31),Z1182,Z1182⟩,(R Z2449 u112 112),Z3531⟩,⟨⟨(R u68 Z367 68),Z5681,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u106 Z1749 106),(R Z7269 u47 47),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u117 Z2742 117),Z3823⟩,⟨⟨Z641,(R Z6232 u64 64),Z641,Z641⟩,⟨Z1951,(R (R Z7651 u30 30) u64 64),Z1951,Z1951⟩,(R u57 Z2927 57),(R (R (R Z4256 u26 26) u27 27) u91 91)⟩,⟨⟨Z892,Z6622,Z892,Z892⟩,⟨(R u106 Z2186 106),(R (R Z7851 u64 64) u110 110),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R (R Z3237 u31 31) u47 47),Z4616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4943 u26 26),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1008 68),(R Z6702 u47 47),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2234,Z3351⟩,⟨⟨(R u65 Z212 65),(R Z5362 u26 26),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1447,(R Z7021 u64 64),Z1447,Z1447⟩,Z2560,Z3641⟩,⟨⟨(R u65 Z431 65),(R Z6014 u110 110),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1815,(R Z7342 u64 64),Z1815,Z1815⟩,(R u117 Z2787 117),Z3880⟩,⟨⟨Z710,(R Z6334 u110 110),Z710,Z710⟩,⟨Z2004,(R (R Z7753 u30 30) u64 64),Z2004,Z2004⟩,(R u57 Z2951 57),(R (R Z4324 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5034,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,(R Z6828 u64 64),Z1088,Z1088⟩,(R Z2316 u47 47),Z3413⟩,⟨⟨Z303,(R (R Z5445 u27 27) u91 91),Z303,Z303⟩,⟨(R u78 Z1536 78),(R Z7117 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2662,Z3721⟩,⟨⟨Z532,Z6082,Z532,Z532⟩,⟨(R u68 Z1857 68),(R (R Z7458 u31 31) u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2848 117),Z4088⟩,⟨⟨Z746,(R Z6434 u110 110),Z746,Z746⟩,⟨Z2030,(R (R Z7790 u31 31) u64 64),Z2030,Z2030⟩,(R u121 Z3039 121),Z4376⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5097 u27 27) u86 86) u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1164,(R Z6897 u110 110),Z1164,Z1164⟩,(R (R Z2373 u14 14) u42 42),Z3465⟩,⟨⟨(R u4 Z339 4),(R (R Z5483 u27 27) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u65 Z1689 65),(R Z7199 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2725 53),Z3778⟩,⟨⟨(R Z621 u14 14),Z6170,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u117 Z1913 117),(R (R Z7530 u30 30) u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u120 Z2908 120),(R Z4182 u86 86)⟩,⟨⟨(R u78 Z786 78),(R Z6562 u30 30),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7832 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R (R Z3181 u30 30) u64 64),Z4522⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5316 u26 26) u27 27) u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1235,(R Z6945 u64 64),Z1235,Z1235⟩,(R u48 Z2465 48),Z3550⟩,⟨⟨(R u68 Z377 68),Z5826,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1761,(R Z7275 u47 47),Z1761,Z1761⟩,(R u117 Z2747 117),Z3840⟩,⟨⟨(R u78 Z681 78),Z6266,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1963,(R (R Z7659 u31 31) u64 64),Z1963,Z1963⟩,(R u121 Z2932 121),(R Z4270 u26 26)⟩,⟨⟨Z914,(R Z6638 u110 110),Z914,Z914⟩,Z2198,Z3247,Z4630⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4955 u27 27) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z6712 u64 64),Z1023,Z1023⟩,Z2239,Z3357⟩,⟨⟨(R u65 Z219 65),(R Z5372 u26 26),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1472 u30 30),(R Z7028 u47 47),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2585,Z3651⟩,⟨⟨(R (R (R (R Z466 u12 12) u14 14) u26 26) u42 42),Z6030,(R (R (R (R Z466 u12 12) u14 14) u26 26) u42 42),(R (R (R (R Z466 u12 12) u14 14) u26 26) u42 42)⟩,⟨(R u4 Z1827 4),(R (R Z7367 u31 31) u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2819 53),Z3884⟩,⟨⟨Z733,(R Z6348 u64 64),Z733,Z733⟩,⟨Z2010,(R (R (R Z7765 u30 30) u64 64) u110 110),Z2010,Z2010⟩,(R u121 (R u106 Z2980 106) 121),(R (R Z4334 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R (R Z5073 u26 26) u27 27) u86 86) u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1102 u30 30),(R (R Z6845 u30 30) u47 47),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R Z2321 u47 47),Z3420⟩,⟨⟨Z316,(R (R Z5453 u27 27) u91 91),Z316,Z316⟩,⟨Z1594,(R (R Z7144 u31 31) u64 64),Z1594,Z1594⟩,(R u60 Z2680 60),Z3737⟩,⟨⟨(R Z544 u91 91),(R Z6098 u64 64),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u68 Z1863 68),(R Z7470 u110 110),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u120 Z2893 120),Z4116⟩,⟨⟨Z750,(R Z6458 u31 31),Z750,Z750⟩,⟨(R u48 Z2041 48),(R (R (R Z7795 u31 31) u47 47) u64 64),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u57 (R u53 Z3110 53) 57),Z4420⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z5136 u86 86),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1169,Z6910,Z1169,Z1169⟩,Z2441,Z3495⟩,⟨⟨(R u4 Z346 4),(R (R Z5497 u27 27) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1706,(R (R Z7253 u30 30) u110 110),Z1706,Z1706⟩,(R u53 Z2731 53),Z3787⟩,⟨⟨(R u78 Z629 78),(R Z6194 u30 30),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1924,(R (R Z7604 u31 31) u64 64),Z1924,Z1924⟩,(R u57 Z2914 57),(R (R Z4196 u27 27) u91 91)⟩,⟨⟨(R u65 Z840 65),(R Z6582 u31 31),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2126 121),(R (R Z7839 u64 64) u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3205 u110 110),Z4546⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5322 u26 26) u27 27) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1270 121),Z6976,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R u48 (R Z2475 u47 47) 48) u64 64),Z3594⟩,⟨⟨(R u1 Z389 1),Z5962,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1777,(R Z7282 u64 64),Z1777,Z1777⟩,Z2753,Z3860⟩,⟨⟨(R u78 Z689 78),Z6286,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1972 u110 110),(R Z7677 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2937 121),(R Z4289 u26 26)⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z6654,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,(R Z2215 u47 47),Z3260,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4964 u27 27) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),Z6733,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u48 Z2247 48),Z3375⟩,⟨⟨(R Z250 u14 14),(R (R Z5419 u27 27) u91 91),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1481,(R Z7034 u47 47),Z1481,Z1481⟩,Z2608,Z3684⟩,⟨⟨(R u106 Z476 106),Z6050,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u4 Z1834 4),Z7428,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u120 (R u117 Z2833 117) 120),Z3954⟩,⟨⟨Z737,(R Z6386 u110 110),Z737,Z737⟩,⟨Z2021,(R (R Z7775 u31 31) u64 64),Z2021,Z2021⟩,(R u60 (R u57 Z3000 57) 60),(R (R Z4339 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5080 u26 26) u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1151 u31 31),(R Z6862 u64 64),(R Z1151 u31 31),(R Z1151 u31 31)⟩,(R Z2344 u110 110),Z3427⟩,⟨⟨Z327,(R (R Z5459 u27 27) u91 91),Z327,Z327⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z7171 u47 47) u64 64),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u120 Z2699 120),Z3745⟩,⟨⟨(R u68 Z581 68),Z6122,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u53 Z1879 53),(R Z7476 u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u120 Z2898 120),(R (R Z4127 u26 26) u86 86)⟩,⟨⟨Z754,(R Z6482 u47 47),Z754,Z754⟩,⟨(R u120 Z2068 120),(R (R Z7816 u47 47) u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 (R u117 Z3136 117) 121),Z4480⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5210 u27 27) u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1178,(R Z6916 u64 64),Z1178,Z1178⟩,Z2445,Z3503⟩,⟨⟨(R u4 Z353 4),Z5533,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1738 u42 42),(R (R Z7262 u31 31) u47 47),(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u117 Z2737 117),Z3801⟩,⟨⟨Z637,(R Z6218 u110 110),Z637,Z637⟩,⟨Z1941,(R (R Z7629 u64 64) u110 110),Z1941,Z1941⟩,(R u57 Z2920 57),Z4252⟩,⟨⟨Z864,Z6606,Z864,Z864⟩,⟨(R u106 Z2177 106),(R (R Z7845 u64 64) u110 110),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R (R Z3232 u47 47) u64 64),Z4592⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5329 u26 26),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1282 u91 91),(R Z7003 u31 31),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R (R u48 Z2480 48) u64 64),Z3614⟩,⟨⟨(R u65 Z415 65),Z5978,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1789,(R (R Z7289 u64 64) u110 110),Z1789,Z1789⟩,(R u53 Z2761 53),Z3868⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z6298,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1976 u110 110),(R (R Z7684 u64 64) u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2941 121),(R Z4309 u26 26)⟩,⟨⟨(R Z964 u91 91),(R Z6670 u64 64),(R Z964 u91 91),(R Z964 u91 91)⟩,Z2221,(R (R (R Z3313 u96 96) u112 112) u124 124),Z4704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4938 u26 26),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z999 68),(R (R Z6690 u47 47) u110 110),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2228,Z3337⟩,⟨⟨(R u65 Z206 65),(R Z5355 u26 26),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1338 u92 92),Z7010,(R Z1338 u92 92),(R Z1338 u92 92)⟩,(R u121 (R u117 Z2544 117) 121),Z3633⟩,⟨⟨(R u65 Z427 65),Z6002,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1808,(R Z7303 u110 110),Z1808,Z1808⟩,(R u120 (R u117 Z2782 117) 120),Z3877⟩,⟨⟨Z705,Z6322,Z705,Z705⟩,⟨(R Z1998 u47 47),(R (R Z7744 u30 30) u110 110),(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z2946,(R (R Z4315 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4994,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),Z6787,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R (R Z2293 u112 112) u124 124),Z3385⟩,⟨⟨Z281,(R (R Z5426 u27 27) u91 91),Z281,Z281⟩,⟨Z1498,Z7075,Z1498,Z1498⟩,Z2635,Z3716⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z6074,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u68 Z1851 68),(R Z7455 u31 31),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2844 117),Z4068⟩,⟨⟨Z743,Z6422,Z743,Z743⟩,⟨Z2027,(R (R Z7786 u31 31) u64 64),Z2027,Z2027⟩,(R u57 Z3013 57),(R (R Z4362 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5093 u27 27) u86 86) u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1160,Z6886,Z1160,Z1160⟩,(R u48 Z2351 48),Z3445⟩,⟨⟨Z333,(R (R Z5479 u27 27) u91 91),Z333,Z333⟩,⟨Z1659,Z7195,Z1659,Z1659⟩,(R u53 Z2722 53),Z3762⟩,⟨⟨Z615,(R Z6158 u47 47),Z615,Z615⟩,⟨(R u117 Z1907 117),(R (R Z7485 u64 64) u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u120 Z2905 120),(R Z4148 u86 86)⟩,⟨⟨(R u48 (R u32 Z768 32) 48),(R Z6546 u30 30),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u57 Z2100 57),(R (R Z7827 u47 47) u110 110),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3175,Z4512⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5220 u27 27) u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1184 32),Z6940,(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R Z2450 u112 112),Z3534⟩,⟨⟨(R u68 Z371 68),Z5730,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1750,(R Z7271 u64 64),Z1750,Z1750⟩,(R u117 Z2743 117),Z3830⟩,⟨⟨Z651,Z6234,Z651,Z651⟩,⟨Z1954,(R Z7653 u31 31),Z1954,Z1954⟩,(R u57 Z2928 57),(R Z4259 u26 26)⟩,⟨⟨Z899,(R Z6626 u64 64),Z899,Z899⟩,(R (R u106 Z2187 106) u110 110),Z3242,Z4620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4951 u26 26),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),(R (R Z6706 u47 47) u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2236,Z3352⟩,⟨⟨(R u65 Z213 65),(R Z5364 u26 26),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z7023 u110 110),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,Z2576,Z3642⟩,⟨⟨Z436,(R Z6018 u47 47),Z436,Z436⟩,⟨Z1818,(R (R Z7361 u30 30) u64 64),Z1818,Z1818⟩,Z2806,Z3881⟩,⟨⟨Z716,(R Z6338 u47 47),Z716,Z716⟩,⟨Z2005,(R (R Z7755 u30 30) u110 110),Z2005,Z2005⟩,(R u121 Z2977 121),(R (R Z4325 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5042,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1097 u30 30),(R Z6840 u30 30),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R Z2318 u47 47),Z3415⟩,⟨⟨Z304,(R (R Z5446 u27 27) u91 91),Z304,Z304⟩,⟨(R u78 Z1545 78),(R (R Z7136 u30 30) u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2665,Z3722⟩,⟨⟨(R Z540 u91 91),(R Z6086 u110 110),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u68 Z1859 68),(R Z7459 u31 31),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u120 Z2890 120),Z4092⟩,⟨⟨Z747,(R Z6438 u47 47),Z747,Z747⟩,⟨(R u48 Z2032 48),(R (R (R Z7791 u31 31) u47 47) u110 110),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u60 (R u28 Z3062 28) 60),Z4380⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5100 u27 27) u86 86) u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1165,(R Z6900 u64 64),Z1165,Z1165⟩,Z2438,Z3467⟩,⟨⟨(R u4 Z340 4),(R (R Z5486 u27 27) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u65 Z1692 65),(R Z7201 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2726 53),Z3780⟩,⟨⟨(R u78 Z626 78),Z6174,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u117 Z1914 117),(R Z7556 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u120 Z2909 120),(R Z4188 u86 86)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z6568 u30 30) u64 64),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7834 u47 47),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R (R Z3182 u30 30) u64 64),Z4524⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5318 u26 26) u27 27) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1253 57),(R Z6955 u110 110),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u48 Z2467 48),Z3589⟩,⟨⟨(R u68 Z378 68),Z5830,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1765,(R Z7277 u64 64),Z1765,Z1765⟩,(R u117 Z2748 117),Z3854⟩,⟨⟨(R u78 Z683 78),Z6270,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1966,(R Z7664 u47 47),Z1966,Z1966⟩,(R u121 Z2933 121),(R Z4272 u26 26)⟩,⟨⟨(R Z915 u86 86),(R Z6642 u47 47),(R Z915 u86 86),(R Z915 u86 86)⟩,(R Z2210 u47 47),Z3256,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4957 u27 27) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),Z6716,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2240,Z3359⟩,⟨⟨Z225,(R Z5384 u26 26),Z225,Z225⟩,⟨(R Z1473 u31 31),(R Z7030 u64 64),(R Z1473 u31 31),(R Z1473 u31 31)⟩,Z2598,Z3675⟩,⟨⟨(R u106 Z470 106),Z6034,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u4 Z1828 4),(R (R Z7369 u31 31) u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2820 53),Z3885⟩,⟨⟨Z734,(R Z6362 u30 30),Z734,Z734⟩,⟨Z2012,(R (R Z7766 u30 30) u47 47),Z2012,Z2012⟩,(R u121 Z2981 121),(R (R Z4336 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5074 u26 26) u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1129,(R (R Z6847 u30 30) u64 64),Z1129,Z1129⟩,Z2332,Z3422⟩,⟨⟨Z321,(R (R Z5455 u27 27) u91 91),Z321,Z321⟩,⟨Z1595,(R Z7162 u64 64),Z1595,Z1595⟩,(R (R Z2689 u20 20) u56 56),Z3738⟩,⟨⟨(R Z545 u91 91),(R Z6100 u64 64),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u68 Z1864 68),(R Z7471 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u120 Z2895 120),Z4118⟩,⟨⟨Z751,Z6470,Z751,Z751⟩,⟨(R u48 Z2045 48),(R (R Z7796 u31 31) u64 64),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u57 (R u53 Z3116 53) 57),Z4469⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5193 u26 26) u27 27) u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1175,Z6911,Z1175,Z1175⟩,Z2442,Z3498⟩,⟨⟨(R u4 Z347 4),(R (R Z5498 u27 27) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1712,(R (R Z7256 u30 30) u64 64),Z1712,Z1712⟩,(R u53 Z2732 53),Z3789⟩,⟨⟨(R u78 Z632 78),Z6202,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1935,(R Z7609 u47 47),Z1935,Z1935⟩,(R u57 Z2916 57),Z4224⟩,⟨⟨(R u65 Z843 65),(R (R Z6590 u31 31) u47 47),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2128 121),(R (R Z7841 u47 47) u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3207 u110 110),Z4548⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5325 u26 26) u27 27) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1271 121),(R Z6981 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R u48 (R Z2477 u47 47) 48) u64 64),Z3595⟩,⟨⟨(R u1 Z392 1),Z5966,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1782,(R Z7284 u47 47),Z1782,Z1782⟩,(R u53 Z2758 53),Z3861⟩,⟨⟨(R u78 Z690 78),(R Z6290 u64 64),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1973,(R Z7679 u47 47),Z1973,Z1973⟩,(R u121 Z2938 121),(R Z4296 u26 26)⟩,⟨⟨(R (R Z941 u20 20) u27 27),(R Z6658 u110 110),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,Z2216,Z3261,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4965 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1041 53),(R Z6745 u47 47),(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R u60 (R u48 Z2248 48) 60),Z3376⟩,⟨⟨(R Z253 u14 14),(R (R Z5420 u27 27) u91 91),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1487,(R (R Z7035 u47 47) u64 64),Z1487,Z1487⟩,Z2611,Z3686⟩,⟨⟨(R u78 Z478 78),Z6054,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u4 Z1836 4),(R Z7433 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u120 (R u117 Z2834 117) 120),(R Z4052 u86 86)⟩,⟨⟨Z738,(R Z6390 u47 47),Z738,Z738⟩,⟨Z2023,(R (R Z7781 u31 31) u64 64),Z2023,Z2023⟩,(R u60 (R u57 Z3001 57) 60),(R (R Z4340 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5087 u26 26) u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1154 u31 31),(R Z6866 u47 47),(R Z1154 u31 31),(R Z1154 u31 31)⟩,(R Z2345 u110 110),Z3428⟩,⟨⟨Z328,(R (R Z5462 u27 27) u91 91),Z328,Z328⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z7179 u31 31),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u120 Z2704 120),Z3756⟩,⟨⟨(R u68 Z583 68),Z6138,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u53 Z1885 53),(R Z7478 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u120 Z2899 120),(R (R Z4128 u26 26) u86 86)⟩,⟨⟨Z755,(R Z6490 u64 64),Z755,Z755⟩,⟨(R u120 Z2072 120),(R Z7820 u47 47),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 (R u117 Z3142 117) 121),Z4484⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5211 u27 27) u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1179,(R Z6923 u31 31),Z1179,Z1179⟩,Z2446,Z3505⟩,⟨⟨(R u68 Z361 68),Z5540,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u106 Z1740 106),(R Z7263 u31 31),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u117 Z2738 117),Z3803⟩,⟨⟨Z638,(R Z6222 u47 47),Z638,Z638⟩,⟨Z1942,(R Z7630 u47 47),Z1942,Z1942⟩,(R u57 Z2921 57),(R (R (R Z4253 u26 26) u27 27) u91 91)⟩,⟨⟨Z871,Z6610,Z871,Z871⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z7847 u47 47) u64 64),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R (R Z3233 u31 31) u64 64),Z4600⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5331 u26 26),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1320,(R (R Z7005 u31 31) u110 110),Z1320,Z1320⟩,(R u57 (R u53 Z2512 53) 57),Z3615⟩,⟨⟨(R u65 Z418 65),Z5982,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1797,(R Z7290 u47 47),Z1797,Z1797⟩,(R u53 Z2762 53),Z3873⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z6302,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1977,(R Z7685 u47 47),Z1977,Z1977⟩,(R u121 Z2942 121),(R Z4310 u26 26)⟩,⟨⟨Z966,(R Z6674 u110 110),Z966,Z966⟩,Z2222,Z3319,Z4732⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21907 ok21907)
