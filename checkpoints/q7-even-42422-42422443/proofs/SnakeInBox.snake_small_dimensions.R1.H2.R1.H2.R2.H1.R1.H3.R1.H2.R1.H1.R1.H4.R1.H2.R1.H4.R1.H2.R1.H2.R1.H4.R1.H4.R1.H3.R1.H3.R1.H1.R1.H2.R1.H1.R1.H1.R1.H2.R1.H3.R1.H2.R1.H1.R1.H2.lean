import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s32552 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457387) (lf 8560262131081817030716) (lf 90117)) (node (lf 3288670247) (lf 1026943867054456860) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301381) (lf 8412724217184495861838) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023323630321834) (lf 990876589946519566) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1646745) (lf 138546786828293) (lf 1646745) (lf 1646745)) (node (lf 11879702697) (lf 117655797940268) (lf 11879702697) (lf 11879702697)) (node (lf 1761491) (lf 16845488142) (lf 1761491) (lf 1761491)) (node (lf 9224480056518695862450) (lf 828743699457835028) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659219) (lf 1026922978548154426) (lf 10134659219) (lf 10134659219)) (node (lf 11584834534455804051482) (lf 9371972905825460846638) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101272265) (lf 1044959919126413348) (lf 15101272265) (lf 15101272265)) (node (lf 3416479) (lf 7969714100451206758426) (lf 3416479) (lf 3416479))) (node (node (lf 33537051025421) (lf 139646432804892) (lf 33537051025421) (lf 33537051025421)) (node (lf 15369609413) (lf 1035951066443415606) (lf 15369609413) (lf 15369609413)) (node (lf 9003074083391570215076) (lf 81373255860236) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391803) (lf 8560036937906308562980) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204359) (lf 3539315) (lf 8560262135479863541828) (lf 1204359)) (node (lf 12416589993) (lf 95661135872044) (lf 12416589993) (lf 12416589993)) (node (lf 1695823) (lf 9298194958719975735382) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 8560036925811680657422) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 117656670355500) (lf 13624369291) (lf 13624369291)) (node (lf 31339638464533) (lf 1144052852273938476) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832672917) (lf 16845537300) (lf 14832672917) (lf 14832672917)) (node (lf 8121147495) (lf 693636810148102166) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147957909) (lf 1144026464464650316) (lf 12147957909) (lf 12147957909)) (node (lf 33539064438813) (lf 9371783757939645825076) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699579599) (lf 1022425979412856888) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293453) (lf 122056125956122) (lf 3293453) (lf 3293453))) (node (node (lf 1288063580436119574) (lf 927840484519739420) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 8486466157489772093574) (lf 8486421110491804434490) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076843046387410583718) (lf 7969714092754625363980) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342663) (lf 14765293604) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1351813) (lf 3359103) (lf 127557845188696) (lf 1351813)) (node (lf 26941055082509) (lf 102258474139692) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609439694991) (lf 1135032458745413732) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040714415) (lf 9529966606) (lf 16040714415) (lf 16040714415))) (node (node (lf 113811198713999) (lf 1135002772535476270) (lf 113811198713999) (lf 113811198713999)) (node (lf 6936804533563976614036) (lf 7527109347266800336942) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 1022418280818081818) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543863466033208) (lf 6789149499130388987926) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5972893717) (lf 123154362990688) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705583) (lf 8486511179185817124916) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025179345) (lf 1022431477910601798) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522847) (lf 90170691190816) (lf 3522847) (lf 3522847))) (node (node (lf 11208532131) (lf 138546787041308) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 9298167921729048674362) (lf 15638012103) (lf 15638012103)) (node (lf 108807751456828358694338600) (lf 101164465455116) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490135) (lf 1044957170481561638) (lf 3490135) (lf 3490135)))) (node (node (node (lf 598041) (lf 102263507337244) (lf 598041) (lf 598041)) (node (lf 97318524510375) (lf 1135009369000722476) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436448785) (lf 124803965501452) (lf 5436448785) (lf 5436448785)) (node (lf 811059) (lf 990876590349172756) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 1144013270325116980) (lf 5436088337) (lf 5436088337)) (node (lf 1515577) (lf 8265069182209072152622) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 1022431475360464928) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1139548161054572732) (lf 1044917583901868054) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 237595) (lf 138547391594616) (lf 237595) (lf 237595)) (node (lf 4765294659) (lf 963882476215304246) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 2056412) (lf 1876195) (lf 1876195)) (node (lf 3457327) (lf 7969876233336327274528) (lf 3457327) (lf 3457327))) (node (node (lf 1026919682362613892) (lf 112158239719452) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13893198019) (lf 963882478497087564) (lf 13893198019) (lf 13893198019)) (node (lf 614443) (lf 14899314700) (lf 614443) (lf 614443)) (node (lf 3514795) (lf 14899609648) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155655) (lf 3375473) (lf 127555966140476) (lf 155655)) (node (lf 3825541157) (lf 1144037459110920220) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301325) (lf 1035941172046774350) (lf 121510062301325) (lf 121510062301325)) (node (lf 893005) (lf 6493974567954688507918) (lf 893005) (lf 893005))) (node (node (lf 1006739467) (lf 139646903238684) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 1035951066443415596) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1022407285298987028) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 103364025614356) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403111059) (lf 1135009369739460666) (lf 10403111059) (lf 10403111059)) (node (lf 103916399648939) (lf 1144009971320422446) (lf 103916399648939) (lf 103916399648939)) (node (lf 23220338714) (lf 1022431475763118118) (lf 23220338714) (lf 23220338714)) (node (lf 3547567) (lf 87971265249306) (lf 3547567) (lf 3547567))) (node (node (lf 33537050976269) (lf 918829986595848220) (lf 33537050976269) (lf 33537050976269)) (node (lf 98530627489893313900199942) (lf 1035953265466703926) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 82472767504396) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522875) (lf 828752495550857252) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3424633) (lf 127556503011396) (lf 1597579)) (node (lf 3154485291) (lf 1008901980485435436) (lf 3154485291) (lf 3154485291)) (node (lf 12322920481182758551622) (lf 8486529217773582450784) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 909359) (lf 8560081961807954444302) (lf 909359) (lf 909359))) (node (node (lf 80999653353768227677749252) (lf 8926461996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 93091568025196665124454420) (lf 810743598491795502) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098999269854691476) (lf 1022408384944848918) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8523800663) (lf 8559982887014198624278) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546404981246148614) (lf 113258624122958) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570810925) (lf 8412634130898297126964) (lf 68723570810925) (lf 68723570810925)) (node (lf 139653010940110) (lf 12348842040) (lf 139653010940110) (lf 139653010940110)) (node (lf 3195157) (lf 108861986488346) (lf 3195157) (lf 3195157))) (node (node (lf 2214830105) (lf 1035926877187244060) (lf 2214830105) (lf 2214830105)) (node (lf 5436416071) (lf 7896134307331279798330) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 6789140486433576091660) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490125) (lf 990888686185218086) (lf 3490125) (lf 3490125)))) (node (node (node (lf 319495) (lf 3473791) (lf 15571075176) (lf 319495)) (node (lf 90673421184014633310388236) (lf 123151745204268) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8191291231262545068174) (lf 1144040757646000230) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657385143260479536) (lf 118756785979406) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 7600842263877932630150) (lf 918833288956182580) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002857884217955877012) (lf 8412553062806469427246) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 1022431474957811738) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 990883187553255446) (lf 2089211) (lf 2089211))) (node (node (lf 10268893333) (lf 1035953267547095140) (lf 10268893333) (lf 10268893333)) (node (lf 8523341879) (lf 8486529193584326639668) (lf 8523341879) (lf 8523341879)) (node (lf 123709890961569) (lf 15235334214) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227941) (lf 7969822190140798730272) (lf 3227941) (lf 3227941))) (node (node (lf 12013854883) (lf 963872580610506780) (lf 12013854883) (lf 12013854883)) (node (lf 14564335817) (lf 9298194943326812946490) (lf 14564335817) (lf 14564335817)) (node (lf 1049465172316979368) (lf 936825693676224524) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3277145) (lf 101166881374256) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1187975) (lf 112155286536199) (lf 1187975) (lf 1187975)) (node (lf 131403384938639) (lf 1026932871938015276) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858316945) (lf 124809469067276) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007267) (lf 6936696429023057936404) (lf 2007267) (lf 2007267))) (node (node (lf 11879456911) (lf 113258623778870) (lf 11879456911) (lf 11879456911)) (node (lf 66524279136281) (lf 8412679163596036030510) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769431) (lf 1044959918857977888) (lf 66526963769431) (lf 66526963769431)) (node (lf 210015244697710) (lf 114359276273686) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 483355) (lf 95660598984732) (lf 483355) (lf 483355)) (node (lf 14161584323) (lf 1135019264605519926) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 5903597691702104670220) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 108862389141536) (lf 3244337) (lf 3244337))) (node (node (lf 88858040197222780681601030) (lf 1008919572671741980) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 1008918474770874444) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056429) (lf 81373390077966) (lf 2056429) (lf 2056429)) (node (lf 3457381) (lf 114361557975096) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 14899970110) (lf 548875)) (node (lf 7046897705) (lf 1144039658134208540) (lf 7046897705) (lf 7046897705)) (node (lf 130305886822541) (lf 8486511197877514797142) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693613) (lf 990879888481452046) (lf 7315693613) (lf 7315693613))) (node (node (lf 9597722763) (lf 95666571690028) (lf 9597722763) (lf 9597722763)) (node (lf 12148170915) (lf 1035953265466703916) (lf 12148170915) (lf 12148170915)) (node (lf 14832787605) (lf 1022420479438716948) (lf 14832787605) (lf 14832787605)) (node (lf 16980549861) (lf 107762072190996) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161240211) (lf 1008918475777507404) (lf 14161240211) (lf 14161240211)) (node (lf 1126003273486450842) (lf 1008905279020384308) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101305037) (lf 1022425978875985968) (lf 15101305037) (lf 15101305037)) (node (lf 3227913) (lf 101165404979226) (lf 3227913) (lf 3227913))) (node (node (lf 4228128795) (lf 1026916379263352860) (lf 4228128795) (lf 4228128795)) (node (lf 127007486189767) (lf 126451891093558) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777095) (lf 7674539165976971395084) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195205) (lf 846766894060372004) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 127556637229126) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 98959670804524) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300615) (lf 9298194964217533874272) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735119) (lf 8560117990604973473806) (lf 8523735119) (lf 8523735119))) (node (node (lf 918813498284261508) (lf 95666437537838) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915996995749) (lf 927837185984872494) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 1022431474689376278) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 7305631311597431685142) (lf 7986667575) (lf 7986667575))) (node (node (lf 117657878806662) (lf 1035945571099918422) (lf 117657878806662) (lf 117657878806662)) (node (lf 16980091067) (lf 9371864822732938641460) (lf 16980091067) (lf 16980091067)) (node (lf 53332287299617) (lf 1044959920737026108) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326229) (lf 122060555894810) (lf 3326229) (lf 3326229))) (node (node (lf 6509830161) (lf 102258474139676) (lf 6509830161) (lf 6509830161)) (node (lf 5973286981) (lf 9298086856935755857978) (lf 5973286981) (lf 5973286981)) (node (lf 7047274537) (lf 90169349013516) (lf 7047274537) (lf 7047274537)) (node (lf 3457359) (lf 828753595062485030) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1368199) (lf 8925839388) (lf 1368199) (lf 1368199)) (node (lf 34637904994347) (lf 138546787041324) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092016033906830) (lf 1022398488668962828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974965) (lf 127552879132686) (lf 974965) (lf 974965))) (node (node (lf 1140973581) (lf 1026919680013271092) (lf 1140973581) (lf 1140973581)) (node (lf 34638441930775) (lf 9371783754641110941742) (lf 34638441930775) (lf 34638441930775)) (node (lf 118211661586583) (lf 15234973722) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436585663037500) (lf 990893083158052886) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10805780629) (lf 1135032459349426276) (lf 10805780629) (lf 10805780629)) (node (lf 12685025441) (lf 1144013269855305780) (lf 12685025441) (lf 12685025441)) (node (lf 8302034753247350751392) (lf 13959454800) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227943) (lf 999902482107170848) (lf 3227943) (lf 3227943))) (node (node (lf 88253503491431971867082756) (lf 102262634922012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 9372080998813587701818) (lf 1663051) (lf 1663051)) (node (lf 909421) (lf 107761535320076) (lf 909421) (lf 909421)) (node (lf 3440987) (lf 120958090723376) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1187973) (lf 117656670355484) (lf 1187973) (lf 1187973)) (node (lf 1071953480082866318) (lf 1144026463994478636) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1008921229322191048) (lf 1022399588314824718) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023635) (lf 999887088138846228) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 126452763508790) (lf 14026940557) (lf 14026940557)) (node (lf 11511308765289616048152) (lf 9371909855430677545006) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769369) (lf 1022413883442593828) (lf 66526963769369) (lf 66526963769369)) (node (lf 1720444884563640382) (lf 1044957169407819798) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12483518602) (lf 112155286667292) (lf 12483518602) (lf 12483518602)) (node (lf 11953832472922519257092) (lf 113257751363638) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130307766132933) (lf 6051198665889813790732) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408183) (lf 114359947362336) (lf 3408183) (lf 3408183))) (node (node (lf 127005338427555) (lf 1135020364117164060) (lf 127005338427555) (lf 127005338427555)) (node (lf 12249124497688531386380) (lf 9371972922318135263308) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056431) (lf 7674521152677973508110) (lf 2056431) (lf 2056431)) (node (lf 3424615) (lf 14765457464) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 108864805060676) (lf 1204357)) (node (lf 15637749927) (lf 138546787581980) (lf 15637749927) (lf 15637749927)) (node (lf 8707800064226900869260) (lf 8486529212276024311894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 8560027918612425900046) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403045515) (lf 3624239111) (lf 10403045515) (lf 10403045515)) (node (lf 837768498751226002) (lf 126451891093548) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16443449541) (lf 1022435872601735188) (lf 16443449541) (lf 16443449541)) (node (lf 16443547829) (lf 14765162516) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182728842672787832836) (lf 112159112495180) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1548349) (lf 7896044232040197341236) (lf 1548349) (lf 1548349)) (node (lf 138553499295948) (lf 15235153968) (lf 138553499295948) (lf 138553499295948)) (node (lf 3178765) (lf 103364428267546) (lf 3178765) (lf 3178765))) (node (node (lf 1812127759) (lf 1144009971319816220) (lf 1812127759) (lf 1812127759)) (node (lf 127008023109831) (lf 7600977394952135344186) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805189808295) (lf 6493974566855176880140) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162439) (lf 11006361636) (lf 3162439) (lf 3162439)))) (node (node (node (lf 303109) (lf 3441021) (lf 14899871824) (lf 303109)) (node (lf 26941055131685) (lf 1026919677798285356) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858267791) (lf 9372081019704308629600) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 103363622961166) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 1008901983103090734) (lf 5301739535) (lf 5301739535)) (node (lf 103916265447573) (lf 1035923578652377134) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788950) (lf 1044959918186889238) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528305946681) (lf 999887088273063958) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3825410071) (lf 1026943869269082208) (lf 3825410071) (lf 3825410071)) (node (lf 34638576148527) (lf 963869284357554228) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401054597152) (lf 811070) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490077) (lf 14899429402) (lf 3490077) (lf 3490077))) (node (node (lf 123156108083344) (lf 123151745204252) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047159881) (lf 963872582892437562) (lf 7047159881) (lf 7047159881)) (node (lf 7047258153) (lf 7674638245168773726220) (lf 7047258153) (lf 7047258153)) (node (lf 3359063) (lf 846767993571999782) (lf 3359063) (lf 3359063)))) (node (node (node (lf 598023) (lf 98964972404764) (lf 598023) (lf 598023)) (node (lf 34637770711055) (lf 1008908577555300396) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523155985) (lf 1022407284762116108) (lf 44535523155985) (lf 44535523155985)) (node (lf 974947) (lf 82473304375316) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 98964972961844) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730989123407855654) (lf 8412634127599762243630) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1022413883174158368) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664395965) (lf 999902481436082198) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14563942553) (lf 126452763656294) (lf 14563942553) (lf 14563942553)) (node (lf 12617973920) (lf 1026922976333217846) (lf 12617973920) (lf 12617973920)) (node (lf 1013430876934635680) (lf 1044959922616074328) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3522861) (lf 122056528609312) (lf 3522861) (lf 3522861))) (node (node (lf 810740302977712260) (lf 963882476215304220) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 614467) (lf 9298086866831360507980) (lf 614467) (lf 614467)) (node (lf 909387) (lf 118756651761676) (lf 909387) (lf 909387)) (node (lf 3318163) (lf 114361021104176) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1253521) (lf 125351036682247) (lf 1253521) (lf 1253521)) (node (lf 3288719405) (lf 1144027563506122796) (lf 3288719405) (lf 3288719405)) (node (lf 1008921229187940496) (lf 1022431474152505358) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056371) (lf 8560027921910960783380) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 139646903238710) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 9371954891426951331886) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987383320) (lf 1022424878559035428) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 140204511772894) (lf 720660606935629850) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 18143888236557) (lf 125351036813340) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369543875) (lf 117655797940278) (lf 15369543875) (lf 15369543875)) (node (lf 9003074085041039229124) (lf 7674512144379207122956) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211577) (lf 1044956070567280672) (lf 3211577) (lf 3211577))) (node (node (lf 1035923583082487942) (lf 1035945568885194780) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121510062301387) (lf 1135019264605880396) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859755) (lf 5903651735997144842254) (lf 1859755) (lf 1859755)) (node (lf 3260777) (lf 12616974396) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 155653) (lf 3506539) (lf 118759872987196) (lf 155653)) (node (lf 3825541159) (lf 1035951066443415580) (lf 3825541159) (lf 3825541159)) (node (lf 130306155323589) (lf 1008919574282502222) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 999883789201260558) (lf 1941613) (lf 1941613))) (node (node (lf 1646761) (lf 138547391594524) (lf 1646761) (lf 1646761)) (node (lf 11879702673) (lf 1135024762163740716) (lf 11879702673) (lf 11879702673)) (node (lf 1728707) (lf 1022399588717477908) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 7969822183543728963604) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 102263507845178) (lf 10403094675) (lf 10403094675)) (node (lf 11584834534455803985946) (lf 1035923579860729902) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101272217) (lf 15235055652) (lf 15101272217) (lf 15101272217)) (node (lf 3449251) (lf 990879889286758426) (lf 3449251) (lf 3449251))) (node (node (lf 18143888187405) (lf 810743593928343580) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412634141899923931268) (lf 123153356161078) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 5903633720499123699724) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 6789194542823244169252) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335431) (lf 3252619) (lf 122060556238916) (lf 1335431)) (node (lf 15637815465) (lf 918829986595848236) (lf 15637815465) (lf 15637815465)) (node (lf 44535523139655) (lf 1135024762164019286) (lf 44535523139655) (lf 44535523139655)) (node (lf 909415) (lf 91268994875406) (lf 909415) (lf 909415))) (node (node (lf 7453250302387237781643) (lf 123154228576300) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661720085) (lf 810743594062610478) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443285653) (lf 1022401787874983958) (lf 16443285653) (lf 16443285653)) (node (lf 8121147479) (lf 7674539171474529533974) (lf 8121147479) (lf 8121147479))) (node (node (lf 810731505810817156) (lf 1144026463994478599) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570860077) (lf 7600977391653600460852) (lf 68723570860077) (lf 68723570860077)) (node (lf 1144037465621446862) (lf 1022431476971077688) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3326221) (lf 1044919782925123610) (lf 3326221) (lf 3326221))) (node (node (lf 1288063580436119566) (lf 963869282075574300) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 8486466157489704943750) (lf 918836586618650682) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 990879888347234316) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375437) (lf 14899511332) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1613957) (lf 3383707) (lf 127558248792168) (lf 1613957)) (node (lf 33538393350157) (lf 112155286749228) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609439662223) (lf 1144039658134372452) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449747505) (lf 107761669537806) (lf 7449747505) (lf 7449747505))) (node (node (lf 113811198697611) (lf 1144009971790233646) (lf 113811198697611) (lf 113811198697611)) (node (lf 9002857885867424759972) (lf 7600896323561772761134) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653084887) (lf 1022420479841370138) (lf 135804653084887) (lf 135804653084887)) (node (lf 113643491687329514818043960) (lf 6936723451720333836310) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3825475609) (lf 1135030260326170720) (lf 3825475609) (lf 3825475609)) (node (lf 8523341883) (lf 1008905280631341108) (lf 8523341883) (lf 8523341883)) (node (lf 123710025179297) (lf 1022435875957178438) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178785) (lf 6789149504627947126816) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 139646432886812) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 9371954898024021098554) (lf 14027399365) (lf 14027399365)) (node (lf 128108608659657) (lf 846753699920838668) (lf 128108608659657) (lf 128108608659657)) (node (lf 3178841) (lf 127554489745446) (lf 3178841) (lf 3178841)))) (node (node (node (lf 598057) (lf 102258473926663) (lf 598057) (lf 598057)) (node (lf 97318524510351) (lf 1144016568389681196) (lf 97318524510351) (lf 97318524510351)) (node (lf 6510223433) (lf 1022425976460066828) (lf 6510223433) (lf 6510223433)) (node (lf 679987) (lf 8559982885914686996500) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 102263507337270) (lf 5436219409) (lf 5436219409)) (node (lf 31339772813353) (lf 927837188803641390) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061472918) (lf 1022435873407041568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1139548160517701820) (lf 10066837526) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3959660571) (lf 138546787581959) (lf 3959660571) (lf 3959660571)) (node (lf 5570601027) (lf 1008918473160097846) (lf 5570601027) (lf 5570601027)) (node (lf 1892579) (lf 1859806) (lf 1892579) (lf 1892579)) (node (lf 3506479) (lf 990899680899006496) (lf 3506479) (lf 3506479))) (node (node (lf 1368103) (lf 1135019264605519900) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 9298122895628379537484) (lf 13893197963) (lf 13893197963)) (node (lf 13355938164704931299370) (lf 127552744914956) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3375461) (lf 846777889176649784) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548871) (lf 3408241) (lf 13288128574) (lf 548871)) (node (lf 7046766629) (lf 1035953265466703900) (lf 7046766629) (lf 7046766629)) (node (lf 130306155323533) (lf 9371981930616901648462) (lf 130306155323533) (lf 130306155323533)) (node (lf 892973) (lf 720654009865863182) (lf 892973) (lf 892973))) (node (node (lf 1812045835) (lf 139646432673799) (lf 1812045835) (lf 1812045835)) (node (lf 3959857203) (lf 123153356161068) (lf 3959857203) (lf 3959857203)) (node (lf 14564352197) (lf 1022408384810631188) (lf 14564352197) (lf 14564352197)) (node (lf 8389566565) (lf 120956211675156) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013723795) (lf 1144016568860000314) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 9372080992216517935150) (lf 103916399648923) (lf 103916399648923)) (node (lf 23220273178) (lf 1044959919260631078) (lf 23220273178) (lf 23220273178)) (node (lf 3383707) (lf 990882088310046746) (lf 3383707) (lf 3383707))) (node (node (lf 10478020867438799962124) (lf 927837185984806940) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 98531217785703672605851654) (lf 125352379449398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108202919607636519910162470) (lf 5903651734897633214476) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3350935) (lf 990893084097576996) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3449251) (lf 114362497499206) (lf 1335443)) (node (lf 3959791659) (lf 1026916379263352876) (lf 3959791659) (lf 3959791659)) (node (lf 12322920481182758551566) (lf 1026943868396666976) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735143) (lf 96766553096206) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000833945388945089052676) (lf 138547391594540) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103916265447603) (lf 9371756733043346669614) (lf 103916265447603) (lf 103916265447603)) (node (lf 1098997070428668052) (lf 1130494776001740822) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8523800631) (lf 84672461881366) (lf 8523800631) (lf 8523800631))) (node (node (lf 83573018345606) (lf 1135020364721520718) (lf 83573018345606) (lf 83573018345606)) (node (lf 68723570810909) (lf 8486421107193269551156) (lf 68723570810909) (lf 68723570810909)) (node (lf 1144037465621446862) (lf 15235219512) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3227925) (lf 114359544709146) (lf 3227925) (lf 3227925))) (node (node (lf 2214830097) (lf 98964099989532) (lf 2214830097) (lf 2214830097)) (node (lf 5973286983) (lf 8265069188806141919290) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498665) (lf 6936714439023520940044) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359055) (lf 8560081975002093977638) (lf 3359055) (lf 3359055)))) (node (node (node (lf 581639) (lf 3506559) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651596) (lf 125351036895276) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781587041621250719886) (lf 9372081023002843512934) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577299093589848621104) (lf 14765113358) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 927837190414786694) (lf 927840488210939956) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 9002857885867424645268) (lf 8486340039101441851438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 1022435873004388378) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056379) (lf 91269531746326) (lf 2056379) (lf 2056379))) (node (node (lf 10805780631) (lf 125352379449349) (lf 10805780631) (lf 10805780631)) (node (lf 8523341871) (lf 1026919679140855860) (lf 8523341871) (lf 8523341871)) (node (lf 123709890896033) (lf 1022435876628267088) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260709) (lf 999900283083882528) (lf 3260709) (lf 3260709))) (node (node (lf 1351717) (lf 1008908577555300380) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 9371981919621785370682) (lf 15638077641) (lf 15638077641)) (node (lf 1049465172316979368) (lf 120955674804236) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342681) (lf 999902483180912688) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1253511) (lf 112159246352412) (lf 1253511) (lf 1253511)) (node (lf 792729753094504590) (lf 1035940071326973996) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 123709085573321) (lf 1044959917515800588) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007251) (lf 7231844334202947633172) (lf 2007251) (lf 2007251))) (node (node (lf 14026940559) (lf 117656670355510) (lf 14026940559) (lf 14026940559)) (node (lf 66524279119913) (lf 8486466139891008454702) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426882121) (lf 15235022880) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884563640382) (lf 118757322850326) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 102264984453258) (lf 98959536521244) (lf 102264984453258) (lf 102264984453258)) (node (lf 13624729795) (lf 1144026463994478646) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 7674485122781442850828) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375413) (lf 7969930276531855818784) (lf 3375413) (lf 3375413))) (node (node (lf 88859811084653856798556166) (lf 1026933971449659420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 9371954907919625748556) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 5682272792713718054926) (lf 1941707) (lf 1941707)) (node (lf 3506533) (lf 118759604551736) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548883) (lf 3506545) (lf 1802302) (lf 548883)) (node (lf 11342766245) (lf 126451891093532) (lf 11342766245) (lf 11342766245)) (node (lf 130306960629901) (lf 1008923972329013334) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501005) (lf 999887087736193038) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403029131) (lf 98964972404780) (lf 10403029131) (lf 10403029131)) (node (lf 12148170899) (lf 125352379449388) (lf 12148170899) (lf 12148170899)) (node (lf 14832836805) (lf 124804502372372) (lf 14832836805) (lf 14832836805)) (node (lf 2072821) (lf 114359142055956) (lf 2072821) (lf 2072821))) (node (node (lf 7748434236364146507923) (lf 1026932871938015237) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126003273486385306) (lf 98964100005940) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16980386013) (lf 1022431476434206768) (lf 16980386013) (lf 16980386013)) (node (lf 3260681) (lf 846761396502233114) (lf 3260681) (lf 3260681))) (node (node (lf 2214780943) (lf 1035923578652311580) (lf 2214780943) (lf 2214780943)) (node (lf 127008023060679) (lf 138546787582006) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805324288199) (lf 990876589812301836) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227973) (lf 999902482375606308) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 3375485) (lf 8560262142076933308496) (lf 1089541)) (node (lf 12550758563) (lf 837768490630152236) (lf 12550758563) (lf 12550758563)) (node (lf 114912858300559) (lf 9371981940512506298464) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735087) (lf 101164599672846) (lf 8523735087) (lf 8523735087))) (node (node (lf 112159649513604) (lf 837765197128482862) (lf 112159649513604) (lf 112159649513604)) (node (lf 103915996995733) (lf 963865983540707374) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106587207) (lf 1022435872735952918) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783975) (lf 7674566193072293806102) (lf 17114783975) (lf 17114783975))) (node (node (lf 1253401) (lf 117656670634070) (lf 1253401) (lf 1253401)) (node (lf 139100906021045) (lf 8265069185507607035956) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556769360) (lf 15235252284) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162391) (lf 1044956070164627482) (lf 3162391) (lf 3162391))) (node (node (lf 10625756950164750401552) (lf 112155286749212) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7047028805) (lf 8265105217603160948794) (lf 7047028805) (lf 7047028805)) (node (lf 66527500754985) (lf 6936723446222775697420) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490127) (lf 990893084231794726) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1630343) (lf 95666437472284) (lf 1630343) (lf 1630343)) (node (lf 34637904994343) (lf 139646432886828) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 1022399588180606988) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 5903633724897170210836) (lf 958563) (lf 958563))) (node (node (lf 2214731791) (lf 1026919677798285319) (lf 2214731791) (lf 2214731791)) (node (lf 31339772698647) (lf 7600977388355065577518) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 16845586458) (lf 135804653068487) (lf 135804653068487)) (node (lf 208915598835772) (lf 999900282412793878) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 12416393365) (lf 1144039658604183652) (lf 12416393365) (lf 12416393365)) (node (lf 12416589985) (lf 9372080995515052818484) (lf 12416589985) (lf 12416589985)) (node (lf 1013431976714764448) (lf 15235416144) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375405) (lf 103364830920736) (lf 3375405) (lf 3375405))) (node (node (lf 88255274414894044026257412) (lf 1135009369000722460) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302231115) (lf 7896134317226884448332) (lf 5302231115) (lf 5302231115)) (node (lf 893003) (lf 8560226075896518934540) (lf 893003) (lf 893003)) (node (lf 3473755) (lf 11811668016) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1253509) (lf 123151744991239) (lf 1253509) (lf 1253509)) (node (lf 1071953480082833550) (lf 963883575726948396) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 941365585509941392) (lf 1022401787338113038) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023603) (lf 8560009907512451268628) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 8926462006) (lf 11879587985) (lf 11879587985)) (node (lf 12416622761) (lf 8412724199592309817390) (lf 12416622761) (lf 12416622761)) (node (lf 12691792317210438467608) (lf 1022418281489170468) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140204310388959) (lf 14899396630) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 102264984453258) (lf 113254932512796) (lf 102264984453258) (lf 102264984453258)) (node (lf 97926681079912863791333380) (lf 1008923970718318646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132901) (lf 6493920523659648335884) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424567) (lf 999917875270189088) (lf 3424567) (lf 3424567))) (node (node (lf 783718705347707014) (lf 1144027563506122780) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12249124496039062568972) (lf 1035940072535146572) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958091) (lf 990874390923231246) (lf 1958091) (lf 1958091)) (node (lf 3457383) (lf 14899675192) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 7969930296323065118788) (lf 1335429)) (node (lf 11879653541) (lf 139646433427484) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898132620) (lf 1026938370838528086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 90169483231246) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476787339) (lf 102263507337260) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 1144040757645852716) (lf 1482805) (lf 1482805)) (node (lf 14564237461) (lf 124809469132820) (lf 14564237461) (lf 14564237461)) (node (lf 2007221) (lf 14899380244) (lf 2007221) (lf 2007221))) (node (node (lf 10182836929063844724740) (lf 1135019265209892940) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33539064504365) (lf 8264979113515059462196) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025162959) (lf 1022420481854636088) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195149) (lf 936833390257618970) (lf 3195149) (lf 3195149))) (node (node (lf 4228079639) (lf 98959670804508) (lf 4228079639) (lf 4228079639)) (node (lf 7896134315035445444742) (lf 7896125300132025040954) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394310) (lf 6936696424625011425292) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211591) (lf 114360215797796) (lf 3211591) (lf 3211591)))) (node (node (node (lf 565253) (lf 3473789) (lf 127557308317776) (lf 565253)) (node (lf 26941055131661) (lf 98964099989548) (lf 26941055131661) (lf 26941055131661)) (node (lf 131406606508239) (lf 1035953266674679908) (lf 131406606508239) (lf 131406606508239)) (node (lf 16040911023) (lf 120955809021966) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 1026916381478387758) (lf 5301985295) (lf 5301985295)) (node (lf 101716973625493) (lf 95665565122606) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419007622332438) (lf 15234940950) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 66527500640313) (lf 8560009908611962896406) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972893719) (lf 1035951068523839584) (lf 5972893719) (lf 5972893719)) (node (lf 4228341815) (lf 9298122882434240004148) (lf 4228341815) (lf 4228341815)) (node (lf 123710025212121) (lf 1859646) (lf 123710025212121) (lf 123710025212121)) (node (lf 3359007) (lf 127553684439066) (lf 3359007) (lf 3359007))) (node (node (lf 2617548835) (lf 125351036895260) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 9298122885732774887482) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738601) (lf 8560081960708442816524) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408215) (lf 103365233573926) (lf 3408215) (lf 3408215)))) (node (node (node (lf 335889) (lf 98959536390151) (lf 335889) (lf 335889)) (node (lf 91277957943850287122169894) (lf 1026922976333217836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6510223439) (lf 1022408384273760268) (lf 6510223439) (lf 6510223439)) (node (lf 974931) (lf 5903651739295679725588) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 98964099989511) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407855638) (lf 918829989548884014) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 1022418281220735008) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104127525053) (lf 103364159832086) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14564139161) (lf 126451891093511) (lf 14564139161) (lf 14564139161)) (node (lf 12617908384) (lf 102262634922038) (lf 12617908384) (lf 12617908384)) (node (lf 1859683) (lf 15235481688) (lf 1859683) (lf 1859683)) (node (lf 3359023) (lf 1044923081460006944) (lf 3359023) (lf 3359023))) (node (node (lf 1026913085091496068) (lf 1008918473160097820) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893214411) (lf 9371873843126332932172) (lf 13893214411) (lf 13893214411)) (node (lf 909355) (lf 122060555780108) (lf 909355) (lf 909355)) (node (lf 3375457) (lf 118759067680816) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1384593) (lf 8926461980) (lf 1384593) (lf 1384593)) (node (lf 3288703017) (lf 1008923970718318636) (lf 3288703017) (lf 3288703017)) (node (lf 1728595) (lf 1022435872199081998) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 90169885884436) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 918836587491065914) (lf 1543675923) (lf 1543675923)) (node (lf 34638710399019) (lf 8486529190285791756334) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272279) (lf 1022431475628900388) (lf 15101272279) (lf 15101272279)) (node (lf 140204511707358) (lf 7231844337501482516506) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 33537319477275) (lf 126450682658844) (lf 33537319477275) (lf 33537319477275)) (node (lf 13758963909) (lf 1135024762163740726) (lf 13758963909) (lf 13758963909)) (node (lf 9003074085041039229092) (lf 990873291277369356) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277113) (lf 14765260832) (lf 3277113) (lf 3277113))) (node (node (lf 1035923583015338118) (lf 117655797940252) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 1144026463994839116) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056395) (lf 693632412101591054) (lf 2056395) (lf 2056395)) (node (lf 3359083) (lf 107764756545596) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 548869) (lf 3539307) (lf 14765490236) (lf 548869)) (node (lf 7046766631) (lf 123153356161052) (lf 7046766631) (lf 7046766631)) (node (lf 114912724033677) (lf 9371954909019137376334) (lf 114912724033677) (lf 114912724033677)) (node (lf 893029) (lf 84671925010446) (lf 893029) (lf 893029))) (node (node (lf 7379454317793767374980) (lf 138546786828295) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318457376912) (lf 1144031961552699436) (lf 97318457376912) (lf 97318457376912)) (node (lf 1728659) (lf 1022401787740766228) (lf 1728659) (lf 1728659)) (node (lf 8389599349) (lf 101165002326036) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013707411) (lf 102263642062906) (lf 12013707411) (lf 12013707411)) (node (lf 11584825526706189451290) (lf 9371981913024715604014) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1008925627905540248) (lf 1130506871703568422) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3482023) (lf 999887088541499418) (lf 3482023) (lf 3482023))) (node (node (lf 33537319477269) (lf 95661135872028) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630279) (lf 1135030259721961526) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 6789077436038792790028) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473723) (lf 8560081973902582349860) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204363) (lf 3375481) (lf 14765555780) (lf 1204363)) (node (lf 15637881001) (lf 927837185984806956) (lf 15637881001) (lf 15637881001)) (node (lf 44535523139599) (lf 1144031961552978006) (lf 44535523139599) (lf 44535523139599)) (node (lf 1040495) (lf 7674638246268285353998) (lf 1040495) (lf 1040495))) (node (node (lf 1155085) (lf 123154362794028) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 6862999539014284247086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269854691524) (lf 1022405086409916438) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8121147447) (lf 990876590483390486) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 1008919575154917454) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 7896125296833490157620) (lf 68723570860061) (lf 68723570860061)) (node (lf 123160269340878) (lf 1022435875017654328) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162383) (lf 10335272986) (lf 3162383) (lf 3162383))) (node (node (lf 1288063580033433614) (lf 1008905279020367900) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 1646665) (lf 9298077849736501100602) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 999887087601975308) (lf 1908841) (lf 1908841)) (node (lf 3440973) (lf 127554355527716) (lf 3440973) (lf 3440973)))) (node (node (node (lf 122887) (lf 3408255) (lf 1818844) (lf 122887)) (node (lf 33538124849165) (lf 113254932594732) (lf 33538124849165) (lf 33538124849165)) (node (lf 131406606491791) (lf 9372081021903331885156) (lf 131406606491791) (lf 131406606491791)) (node (lf 7047094321) (lf 108861181181966) (lf 7047094321) (lf 7047094321))) (node (node (lf 783705509597364358) (lf 98964972421172) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424759956) (lf 7896044228741662457902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 1130506870898262042) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543862660726840) (lf 747680005676646422) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5972959257) (lf 1144037459580928096) (lf 5972959257) (lf 5972959257)) (node (lf 4228309039) (lf 9298167918430513791028) (lf 4228309039) (lf 4228309039)) (node (lf 123710025113761) (lf 124809469542470) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211553) (lf 7674638256163890004000) (lf 3211553) (lf 3211553))) (node (node (lf 12013838499) (lf 918836583665713180) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 9298185936127558189114) (lf 14564270277) (lf 14564270277)) (node (lf 128108541542600) (lf 999902480764993548) (lf 128108541542600) (lf 128108541542600)) (node (lf 3211609) (lf 6936804530807277813808) (lf 3211609) (lf 3211609)))) (node (node (node (lf 79791760605869320014184452) (lf 102263641554972) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524477583) (lf 963882476215304236) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553310987325458780586000) (lf 1022431474018287628) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13651122103079349665842) (lf 84672327663636) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 9731956877) (lf 102263641554998) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136309) (lf 9298086850338686091310) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 124809335013408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9335178535360133824700) (lf 107762206408726) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 221203) (lf 139646903238776) (lf 221203) (lf 221203)) (node (lf 13356277955) (lf 1026932871938015286) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 2056414) (lf 1859779) (lf 1859779)) (node (lf 3522863) (lf 999906880153747488) (lf 3522863) (lf 3522863))) (node (node (lf 56628540137507) (lf 1144026463994478620) (lf 56628540137507) (lf 56628540137507)) (node (lf 1679437) (lf 9371909871923351961676) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 5903624714399380570126) (lf 1958125) (lf 1958125)) (node (lf 3391845) (lf 103366441533496) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 155659) (lf 3441009) (lf 13959299134) (lf 155659)) (node (lf 3825606697) (lf 125352379449372) (lf 3825606697) (lf 3825606697)) (node (lf 130306960629957) (lf 1135020364117508174) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389501029) (lf 7674566188674247294990) (lf 8389501029) (lf 8389501029))) (node (node (lf 2885787659) (lf 139647037456412) (lf 2885787659) (lf 2885787659)) (node (lf 3959873587) (lf 1135030259721961516) (lf 3959873587) (lf 3959873587)) (node (lf 14564352149) (lf 1022413882368851988) (lf 14564352149) (lf 14564352149)) (node (lf 8389566517) (lf 122055723302932) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161207443) (lf 927853682350473292) (lf 14161207443) (lf 14161207443)) (node (lf 103916399583387) (lf 837768490630168628) (lf 103916399583387) (lf 103916399583387)) (node (lf 190221015138330) (lf 15235072038) (lf 190221015138330) (lf 190221015138330)) (node (lf 3178761) (lf 90170288537626) (lf 3178761) (lf 3178761))) (node (node (lf 2214813719) (lf 963865983540641820) (lf 2214813719) (lf 2214813719)) (node (lf 98531217821732469624815622) (lf 1135032458745249846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563297027211302) (lf 6051225687487578062860) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3547567) (lf 8560118002699601379364) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3473785) (lf 14765572166) (lf 1597587)) (node (lf 3959808043) (lf 95665565057068) (lf 3959808043) (lf 3959808043)) (node (lf 12322920481182758518798) (lf 9371972933313251541088) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7449927759) (lf 828740400922951694) (lf 7449927759) (lf 7449927759))) (node (node (lf 81000834017446539126980612) (lf 139646903238700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973740197) (lf 837765192095285294) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269451923604) (lf 1022413882503069718) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986798679) (lf 6789122477532624715798) (lf 7986798679) (lf 7986798679))) (node (node (lf 963853893275631750) (lf 1008923973201428566) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570745373) (lf 918833288083767348) (lf 68723570745373) (lf 68723570745373)) (node (lf 139652943757518) (lf 1130511271226540092) (lf 139652943757518) (lf 139652943757518)) (node (lf 3277077) (lf 8560262112390119358490) (lf 3277077) (lf 3277077))) (node (node (lf 6509830173) (lf 1135006070465789980) (lf 6509830173) (lf 6509830173)) (node (lf 7047028807) (lf 8486430117691059191866) (lf 7047028807) (lf 7047028807)) (node (lf 8121032807) (lf 990882087370522636) (lf 8121032807) (lf 8121032807)) (node (lf 3408207) (lf 96768163708966) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1171591) (lf 3539327) (lf 1171591) (lf 1171591)) (node (lf 1433647) (lf 126450682740780) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297806) (lf 1144052852273938552) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1657385143260282928) (lf 1044957168870948878) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 927837190347636870) (lf 963869285229969460) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 31339772796967) (lf 837765196256067630) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609976631495) (lf 124809469181978) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072701) (lf 96767089967126) (lf 2072701) (lf 2072701))) (node (node (lf 12416393367) (lf 125353252028516) (lf 12416393367) (lf 12416393367)) (node (lf 12685090993) (lf 1035926878395613236) (lf 12685090993) (lf 12685090993)) (node (lf 123709622460577) (lf 124809469624400) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309861) (lf 8560118000500578123808) (lf 3309861) (lf 3309861))) (node (node (lf 55528357437477) (lf 1026922976333217820) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638143177) (lf 1135009369001230394) (lf 15638143177) (lf 15638143177)) (node (lf 128108541313192) (lf 122055186432012) (lf 128108541313192) (lf 128108541313192)) (node (lf 3359067) (lf 8560136023695180660784) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1384583) (lf 113258623778844) (lf 1384583) (lf 1384583)) (node (lf 1071953480082866342) (lf 112158239719468) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 123709085573265) (lf 15234859020) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007219) (lf 7674566191972782178324) (lf 2007219) (lf 2007219))) (node (node (lf 10805715085) (lf 123154228576310) (lf 10805715085) (lf 10805715085)) (node (lf 11511025036863824265240) (lf 963865985822670894) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526426882073) (lf 16845635616) (lf 66526426882073) (lf 66526426882073)) (node (lf 210015244697662) (lf 122060555862038) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 10403070090) (lf 3624239132) (lf 10403070090) (lf 10403070090)) (node (lf 8338874188302428700867) (lf 963883575726948406) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 5682263784414951669772) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424565) (lf 990906277968871456) (lf 3424565) (lf 3424565))) (node (node (lf 88859811120685952419553286) (lf 1035941170838618140) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124497688531386436) (lf 8486529206778466173004) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941675) (lf 5903633721598635327502) (lf 1941675) (lf 1941675)) (node (lf 3359079) (lf 122060556140600) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 1818686) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1135033558256893980) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898132676) (lf 9298167937122211463254) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389500973) (lf 8560009904213916385294) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476770955) (lf 3624239109) (lf 11476770955) (lf 11476770955)) (node (lf 12550824099) (lf 1135032458745249836) (lf 12550824099) (lf 12550824099)) (node (lf 16443482329) (lf 1022425976996937748) (lf 16443482329) (lf 16443482329)) (node (lf 16980549813) (lf 118757188632596) (lf 16980549813) (lf 16980549813))) (node (node (lf 1220629) (lf 1026932874152804428) (lf 1220629) (lf 1220629)) (node (lf 9224218816401005428890) (lf 1135006070465806388) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139103322218701) (lf 1022435874480783408) (lf 139103322218701) (lf 139103322218701)) (node (lf 3293449) (lf 990895282449776666) (lf 3293449) (lf 3293449))) (node (node (lf 4228128791) (lf 95665565057052) (lf 4228128791) (lf 4228128791)) (node (lf 127007486173379) (lf 139646433427510) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805324288167) (lf 8559982881516640485388) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260741) (lf 103365099356196) (lf 3260741) (lf 3260741)))) (node (node (node (lf 106501) (lf 3391869) (lf 118761215164496) (lf 106501)) (node (lf 12550758539) (lf 963869282075574316) (lf 12550758539) (lf 12550758539)) (node (lf 122609573945543) (lf 1135030259722158176) (lf 122609573945543) (lf 122609573945543)) (node (lf 7449731119) (lf 999902480899211278) (lf 7449731119) (lf 7449731119))) (node (node (lf 112159850864772) (lf 918829990421299246) (lf 112159850864772) (lf 112159850864772)) (node (lf 99517816152213) (lf 1008901980485500974) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 124809334931478) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 7969714098252183502870) (lf 17114783959) (lf 17114783959))) (node (node (lf 1677910037) (lf 1135024762768031830) (lf 1677910037) (lf 1677910037)) (node (lf 16980091061) (lf 927840487338524724) (lf 16980091061) (lf 16980091061)) (node (lf 193520556769312) (lf 16845865020) (lf 193520556769312) (lf 193520556769312)) (node (lf 3211543) (lf 14765211674) (lf 3211543) (lf 3211543))) (node (node (lf 15100813465) (lf 113254932594716) (lf 15100813465) (lf 15100813465)) (node (lf 5973352521) (lf 8412679170193105797178) (lf 5973352521) (lf 5973352521)) (node (lf 8121032805) (lf 8560036924712169029644) (lf 8121032805) (lf 8121032805)) (node (lf 3178833) (lf 8560118003799113007142) (lf 3178833) (lf 3178833)))) (node (node (node (lf 204807) (lf 95666571690012) (lf 204807) (lf 204807)) (node (lf 26941189316623) (lf 918836583665713196) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 1022401787203895308) (lf 53331750412365) (lf 53331750412365)) (node (lf 958547) (lf 6789077440436839301140) (lf 958547) (lf 958547))) (node (node (lf 3288473615) (lf 1035926879268028468) (lf 3288473615) (lf 3288473615)) (node (lf 34638307680279) (lf 7896125293534955274286) (lf 34638307680279) (lf 34638307680279)) (node (lf 122609976533143) (lf 1022407286104293408) (lf 122609976533143) (lf 122609976533143)) (node (lf 208915598770236) (lf 101165136543766) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 14563877013) (lf 1144039658738401380) (lf 14563877013) (lf 14563877013)) (node (lf 103366442483872) (lf 918836583665713206) (lf 103366442483872) (lf 103366442483872)) (node (lf 1013431976714698912) (lf 124809335472216) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440941) (lf 972865486348337184) (lf 3440941) (lf 3440941))) (node (node (lf 88255274414894044227608580) (lf 1144016568389681180) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 630859) (lf 8412643151291691417676) (lf 630859) (lf 630859)) (node (lf 892971) (lf 114358605185036) (lf 892971) (lf 892971)) (node (lf 3490139) (lf 107763951239216) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1384581) (lf 125351036682245) (lf 1384581) (lf 1384581)) (node (lf 1071952929991475342) (lf 1026933971449659436) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1008921229322190992) (lf 1022405085873045518) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056419) (lf 87970862596116) (lf 2056419) (lf 2056419))) (node (node (lf 14027071633) (lf 138546787041285) (lf 14027071633) (lf 14027071633)) (node (lf 12416622745) (lf 1008901982096457774) (lf 12416622745) (lf 12416622745)) (node (lf 12691900403601495359512) (lf 1022420480512458788) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1148555360443678942) (lf 127553416003606) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 102264984453258) (lf 117653515894812) (lf 102264984453258) (lf 102264984453258)) (node (lf 11953940559313576148996) (lf 1026938369496236086) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108474179749) (lf 6936642381429482881036) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473719) (lf 118757993938976) (lf 3473719) (lf 3473719))) (node (node (lf 8486285992611741450374) (lf 1008923970718318620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124497688531337228) (lf 9298194953222417596492) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958059) (lf 999881590177972238) (lf 1958059) (lf 1958059)) (node (lf 3506535) (lf 127555697705016) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 1597573) (lf 3473779) (lf 8560226106682844512324) (lf 1597573)) (node (lf 12416524453) (lf 1144052852273938460) (lf 12416524453) (lf 12416524453)) (node (lf 8707854107422429315212) (lf 9371972927815693402198) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484301) (lf 7305658328797149446158) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624270987) (lf 112159112134700) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286629) (lf 138546787581996) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443449493) (lf 1044959918052671508) (lf 16443449493) (lf 16443449493)) (node (lf 2023543) (lf 127553281785876) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931263069331460) (lf 1135019265344110668) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 33539064504349) (lf 837768494790950964) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862871) (lf 1130506872911527992) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244301) (lf 972862187813453850) (lf 3244301) (lf 3244301))) (node (node (lf 4228079631) (lf 837768490630152220) (lf 4228079631) (lf 4228079631)) (node (lf 8486430125394151096454) (lf 8265060181606887161914) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394278) (lf 7231844329804901122060) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227975) (lf 122060555976740) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1155205) (lf 3506557) (lf 14765719640) (lf 1155205)) (node (lf 24741897609229) (lf 1135006070465789996) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609573945487) (lf 9298194966416557129828) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718415) (lf 122055320649742) (lf 17114718415) (lf 17114718415))) (node (node (lf 81605370723237347941498886) (lf 1035923580733145134) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702591025317) (lf 1135002771930923054) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110882003) (lf 16845553686) (lf 122610110882003) (lf 122610110882003)) (node (lf 13872496543863466164312) (lf 87970996813846) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214797333) (lf 1035951068658057312) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705591) (lf 9371909858729212428340) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212113) (lf 2056254) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408159) (lf 999889287967440928) (lf 3408159) (lf 3408159))) (node (node (lf 2885984291) (lf 126450682740764) (lf 2885984291) (lf 2885984291)) (node (lf 14027399367) (lf 8486511182484352008250) (lf 14027399367) (lf 14027399367)) (node (lf 8121032777) (lf 96766418878476) (lf 8121032777) (lf 8121032777)) (node (lf 3424599) (lf 120957419634726) (lf 3424599) (lf 3424599)))) (node (node (node (lf 598033) (lf 98965106622492) (lf 598033) (lf 598033)) (node (lf 91277957880799342247591950) (lf 1035930175722176556) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5436465169) (lf 1022418279878557708) (lf 5436465169) (lf 5436465169)) (node (lf 974899) (lf 6936669407425293664276) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 98965107179572) (lf 5435957261) (lf 5435957261)) (node (lf 93696104703966975552176150) (lf 9371864819434403758126) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8191327264458147414166) (lf 1130506871300915232) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1139548161054703836) (lf 972859988790198294) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1269787) (lf 1135033558861054054) (lf 1269787) (lf 1269787)) (node (lf 12349472928) (lf 1135009369000722486) (lf 12349472928) (lf 12349472928)) (node (lf 827491) (lf 127558584336488) (lf 827491) (lf 827491)) (node (lf 3408175) (lf 10737926176) (lf 3408175) (lf 3408175))) (node (node (lf 8412526037914533249156) (lf 1026932871938015260) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980291) (lf 8412679180088710447180) (lf 13758980291) (lf 13758980291)) (node (lf 811083) (lf 1044956069225103372) (lf 811083) (lf 811083)) (node (lf 3408225) (lf 1044956071641022512) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1646737) (lf 8053293063) (lf 1646737) (lf 1646737)) (node (lf 3288702993) (lf 1026938369496236076) (lf 3288702993) (lf 3288702993)) (node (lf 712787) (lf 1044959917650018318) (lf 712787) (lf 712787)) (node (lf 1859763) (lf 91269397528596) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 918836587625283642) (lf 1812111379) (lf 1812111379)) (node (lf 34638710399003) (lf 1026916380605972526) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564384969) (lf 1022435873675477028) (lf 14564384969) (lf 14564384969)) (node (lf 1148555360443678942) (lf 7305631313796454940698) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15944730714125) (lf 8053424156) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840344261) (lf 1144031961552699446) (lf 125907840344261) (lf 125907840344261)) (node (lf 8707908163813707907236) (lf 999880490532110348) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309881) (lf 14899478560) (lf 3309881) (lf 3309881))) (node (node (lf 1384489) (lf 1135024762163740700) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 9372081008709192351820) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056363) (lf 7305604285601620901902) (lf 2056363) (lf 2056363)) (node (lf 3391851) (lf 108864268189756) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 14899707964) (lf 90119)) (node (lf 3288670245) (lf 1135030259721961500) (lf 3288670245) (lf 3288670245)) (node (lf 130306960662733) (lf 9298185947122674466894) (lf 130306960662733) (lf 130306960662733)) (node (lf 1024109) (lf 6125039686479826386958) (lf 1024109) (lf 1024109))) (node (node (lf 1138699) (lf 138547525812252) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 1026943867054456876) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 1022405086275698708) (lf 14430134467) (lf 14430134467)) (node (lf 8121131109) (lf 846758097967349780) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161191059) (lf 1135009369605242938) (lf 14161191059) (lf 14161191059)) (node (lf 11584834533905444192282) (lf 1135002771931463726) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 23220338762) (lf 1022425978204897318) (lf 23220338762) (lf 23220338762)) (node (lf 3514795) (lf 8560009910810986151962) (lf 3514795) (lf 3514795))) (node (node (lf 33537319477261) (lf 837765192095219740) (lf 33537319477261) (lf 33537319477261)) (node (lf 56630687948871) (lf 1144037459110920246) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 6936651388628737638412) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506491) (lf 96768029491236) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3408249) (lf 14899773508) (lf 1335435)) (node (lf 1400875) (lf 963865983540641836) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 9372081014206750490710) (lf 44535523106831) (lf 44535523106831)) (node (lf 909391) (lf 990888684574605326) (lf 909391) (lf 909391))) (node (node (lf 42334217805837) (lf 125353251864620) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593337364) (lf 7527082325669036064814) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990910679371776148) (lf 1022407285433204758) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8523800679) (lf 999883789738131478) (lf 8523800679) (lf 8523800679))) (node (node (lf 5838921751) (lf 1026933973664432206) (lf 5838921751) (lf 5838921751)) (node (lf 33538661785629) (lf 8265060178308352278580) (lf 33538661785629) (lf 33538661785629)) (node (lf 139653010940118) (lf 1044959920468590648) (lf 139653010940118) (lf 139653010940118)) (node (lf 3178773) (lf 107762474844186) (lf 3178773) (lf 3178773))) (node (node (lf 1318945) (lf 1026919677798285340) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 9371864826031473524794) (lf 4899528773) (lf 4899528773)) (node (lf 7047274597) (lf 87970325725196) (lf 7047274597) (lf 7047274597)) (node (lf 3457357) (lf 6789194543922755797030) (lf 3457357) (lf 3457357)))) (node (node (node (lf 188423) (lf 3441023) (lf 15571058792) (lf 188423)) (node (lf 90673421238059478307651620) (lf 117653515976748) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092566125297862) (lf 1135033558257041510) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657385143260479568) (lf 114358739402766) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 927820697673220230) (lf 837768495663366196) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002839869819446395028) (lf 8264979110216524578862) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 1022425977399590938) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072827) (lf 7305658333195195957270) (lf 2072827) (lf 2072827))) (node (node (lf 5973155865) (lf 1144037459715145824) (lf 5973155865) (lf 5973155865)) (node (lf 69823216672815) (lf 9371954894725486215220) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709890961617) (lf 1044959921408114758) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244321) (lf 96767761055776) (lf 3244321) (lf 3244321))) (node (node (lf 11476983971) (lf 927843783054671900) (lf 11476983971) (lf 11476983971)) (node (lf 15638012101) (lf 1035930176930496570) (lf 15638012101) (lf 15638012101)) (node (lf 128108541542568) (lf 103363488743436) (lf 128108541542568) (lf 128108541542568)) (node (lf 3227993) (lf 8560118009296671146032) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1106053) (lf 112159112134684) (lf 1106053) (lf 1106053)) (node (lf 131403519221903) (lf 1008918473160097836) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085573325) (lf 1022435872064864268) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023669) (lf 6789122476433113088020) (lf 2023669) (lf 2023669))) (node (node (lf 10805715087) (lf 112159112134710) (lf 10805715087) (lf 10805715087)) (node (lf 66524279136297) (lf 8265105211006091182126) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777753) (lf 124809469231136) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 990900779739562006) (lf 2089087) (lf 2089087))) (node (node (lf 221195) (lf 1144052852743716988) (lf 221195) (lf 221195)) (node (lf 13624713411) (lf 112158239719478) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 15571116136) (lf 1859747) (lf 1859747)) (node (lf 3211569) (lf 107762877497376) (lf 3211569) (lf 3211569))) (node (node (lf 56628540203047) (lf 963883575726948380) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 8412724216084984234060) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941731) (lf 8559955861018387841038) (lf 1941731) (lf 1941731)) (node (lf 3424613) (lf 12348538936) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286731) (lf 3457393) (lf 14496235582) (lf 286731)) (node (lf 7046832169) (lf 1135032458745249820) (lf 7046832169) (lf 7046832169)) (node (lf 121509793800333) (lf 9372081009808703979598) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 7969714093854136991758) (lf 7315693645) (lf 7315693645))) (node (node (lf 5033271307) (lf 95666437472300) (lf 5033271307) (lf 5033271307)) (node (lf 12550840499) (lf 1144037459110920236) (lf 12550840499) (lf 12550840499)) (node (lf 14832787653) (lf 1022418280415428628) (lf 14832787653) (lf 14832787653)) (node (lf 7852564533) (lf 9932619796) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013756563) (lf 963882479369502796) (lf 12013756563) (lf 12013756563)) (node (lf 1126003273486450858) (lf 918833285130797108) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 190221015138330) (lf 124806381420592) (lf 190221015138330) (lf 190221015138330)) (node (lf 3211529) (lf 96767358402586) (lf 3211529) (lf 3211529))) (node (node (lf 2214813711) (lf 1008901980485435420) (lf 2214813711) (lf 2214813711)) (node (lf 98531217821735768226848774) (lf 1144039658134208566) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726957799) (lf 6936669403027247153164) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178821) (lf 101166076067876) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597603) (lf 3187075) (lf 14899789894) (lf 1597603)) (node (lf 12550791339) (lf 1144009971319816236) (lf 12550791339) (lf 12550791339)) (node (lf 12322920480632667160590) (lf 1035951067651424352) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449927727) (lf 999900281875922958) (lf 7449927727) (lf 7449927727))) (node (node (lf 79174300680324) (lf 810743599364210734) (lf 79174300680324) (lf 79174300680324)) (node (lf 101716973740181) (lf 918829986595913774) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269854576788) (lf 1022418280549646358) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7986798647) (lf 720658407912374294) (lf 7986798647) (lf 7986798647))) (node (node (lf 117657945956486) (lf 1026938371710943318) (lf 117657945956486) (lf 117657945956486)) (node (lf 12685107381) (lf 9298077846437966217268) (lf 12685107381) (lf 12685107381)) (node (lf 1843297) (lf 1130522266342981692) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 118757591285786) (lf 3293461) (lf 3293461))) (node (node (lf 6509830169) (lf 1144013269854748700) (lf 6509830169) (lf 6509830169)) (node (lf 5436416069) (lf 927843785873408058) (lf 5436416069) (lf 5436416069)) (node (lf 7047274569) (lf 999889286625263628) (lf 7047274569) (lf 7047274569)) (node (lf 3440975) (lf 6936804525309719674918) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1237127) (lf 8926461959) (lf 1237127) (lf 1237127)) (node (lf 26941189349415) (lf 8053506092) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125265038) (lf 1022395190134030348) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1657384043480219696) (lf 14899331086) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1187857) (lf 1008905281503756340) (lf 1187857) (lf 1187857)) (node (lf 34638441930791) (lf 9297996778346138517550) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976631447) (lf 1044959918455324698) (lf 122609976631447) (lf 122609976631447)) (node (lf 208915598835820) (lf 6936804516513626652694) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 14563877015) (lf 125352379449351) (lf 14563877015) (lf 14563877015)) (node (lf 12685090977) (lf 1135006070466347060) (lf 12685090977) (lf 12685090977)) (node (lf 1013431976714764496) (lf 1044959922079203408) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162407) (lf 101165807632416) (lf 3162407) (lf 3162407))) (node (node (lf 55528894341157) (lf 1035930175722176540) (lf 55528894341157) (lf 55528894341157)) (node (lf 8560262142083443769540) (lf 1144016568390189114) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108407095464) (lf 9395748876) (lf 128108407095464) (lf 128108407095464)) (node (lf 3391835) (lf 103365904662576) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1646727) (lf 113258757996572) (lf 1646727) (lf 1646727)) (node (lf 8781442908838841073806) (lf 1135019264605519916) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085556937) (lf 1022398488803180558) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023651) (lf 7969714097152671875092) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 125353251864630) (lf 11879456909) (lf 11879456909)) (node (lf 11511308765289750364184) (lf 9298122879135705120814) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 66526963769417) (lf 1022408385884373028) (lf 66526963769417) (lf 66526963769417)) (node (lf 210015244632126) (lf 14765178902) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 12483518610) (lf 102258474057756) (lf 12483518610) (lf 12483518610)) (node (lf 1613893) (lf 1026933971449659446) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 5903624713299868942348) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473717) (lf 999913477223612448) (lf 3473717) (lf 3473717))) (node (node (lf 127005338443943) (lf 113257751363612) (lf 127005338443943) (lf 127005338443943)) (node (lf 12248998395249496195084) (lf 1026932873280389196) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958115) (lf 675618013592076302) (lf 1958115) (lf 1958115)) (node (lf 3408231) (lf 1044956072177893432) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 15570108478) (lf 1138821)) (node (lf 12416524455) (lf 1144040757645852700) (lf 12416524455) (lf 12416524455)) (node (lf 8117504253868195217548) (lf 9371954913417183887446) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 87970459942926) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624254603) (lf 8925921324) (lf 13624254603) (lf 13624254603)) (node (lf 12550824083) (lf 1144039658134208556) (lf 12550824083) (lf 12550824083)) (node (lf 14832836757) (lf 1022431474555158548) (lf 14832836757) (lf 14832836757)) (node (lf 2007269) (lf 122060555845652) (lf 2007269) (lf 2007269))) (node (node (lf 83417800140907063963435012) (lf 1035940073407561804) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126002723126591642) (lf 7527109350565335220276) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980353229) (lf 1044959919931719728) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 999902481704517658) (lf 3326217) (lf 3326217))) (node (node (lf 4228128783) (lf 1135002771930857500) (lf 4228128783) (lf 4228128783)) (node (lf 127008023044291) (lf 1144052852273938486) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 84671790792716) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342661) (lf 122056797044772) (lf 3342661) (lf 3342661)))) (node (node (node (lf 172037) (lf 3416479) (lf 14765654096) (lf 172037)) (node (lf 837765199679471754) (lf 1008905279020367916) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405666967751) (lf 1144037459111116896) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718439) (lf 8560136005003482988558) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 963865986695086126) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 1026916379263418414) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419557713788998) (lf 124809469149206) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577781975) (lf 990879889018322966) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797335) (lf 1026943867054456837) (lf 2214797335) (lf 2214797335)) (node (lf 138551150198964) (lf 9298086853637220974644) (lf 138551150198964) (lf 138551150198964)) (node (lf 193520556703776) (lf 124809065988158) (lf 193520556703776) (lf 193520556703776)) (node (lf 3277079) (lf 1044957169676255258) (lf 3277079) (lf 3277079))) (node (node (lf 15100813457) (lf 117653515976732) (lf 15100813457) (lf 15100813457)) (node (lf 7047094345) (lf 8486466146488078221370) (lf 7047094345) (lf 7047094345)) (node (lf 7047258185) (lf 6789194529629104635916) (lf 7047258185) (lf 7047258185)) (node (lf 3244369) (lf 101166210285606) (lf 3244369) (lf 3244369)))) (node (node (node (lf 335879) (lf 98959536390149) (lf 335879) (lf 335879)) (node (lf 34637904994319) (lf 963872580610506796) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465229) (lf 1022405085738827788) (lf 5436465229) (lf 5436465229)) (node (lf 958515) (lf 999881590580625428) (lf 958515) (lf 958515))) (node (node (lf 5435957263) (lf 98964099989509) (lf 5435957263) (lf 5435957263)) (node (lf 34638307581975) (lf 8265060175009817395246) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 1022408385615937568) (lf 135804653068439) (lf 135804653068439)) (node (lf 1711436585663037500) (lf 846759197478977558) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12416458905) (lf 126451891093509) (lf 12416458905) (lf 12416458905)) (node (lf 12617973936) (lf 1008908577555300406) (lf 12617973936) (lf 12617973936)) (node (lf 1013431976446263456) (lf 124809469689944) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3457325) (lf 120957016981536) (lf 3457325) (lf 3457325))) (node (node (lf 125906229436579) (lf 927853678659469340) (lf 125906229436579) (lf 125906229436579)) (node (lf 647243) (lf 927853681478058060) (lf 647243) (lf 647243)) (node (lf 909411) (lf 8560262104693537964044) (lf 909411) (lf 909411)) (node (lf 3539291) (lf 108863462883376) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646725) (lf 125353251864604) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 1135020364117164076) (lf 1450033) (lf 1450033)) (node (lf 1008921229322158224) (lf 1022425976594284558) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056403) (lf 738671706910261268) (lf 2056403) (lf 2056403))) (node (node (lf 14027202705) (lf 138547391594550) (lf 14027202705) (lf 14027202705)) (node (lf 101716906541208) (lf 9298167915131978907694) (lf 101716906541208) (lf 101716906541208)) (node (lf 103972048137830297584074776) (lf 124805576114212) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 140204511772910) (lf 6936696432321592819738) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 18143888236565) (lf 123151745122332) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758931139) (lf 1035945568885194806) (lf 13758931139) (lf 13758931139)) (node (lf 130307497435301) (lf 7231790286609372577804) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522871) (lf 122060555943968) (lf 3522871) (lf 3522871))) (node (node (lf 1035920284480454790) (lf 1026938369496236060) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082885) (lf 9371981929517390020684) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859787) (lf 82472901722126) (lf 1859787) (lf 1859787)) (node (lf 3539303) (lf 122058407657532) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1138823) (lf 3506547) (lf 114362363281476) (lf 1138823)) (node (lf 15637749925) (lf 810743593928343596) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898083468) (lf 1035945570093285462) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 138554371768524) (lf 990883187016384526) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 11476885643) (lf 113258623778860) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286613) (lf 139646433427500) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443482309) (lf 15234924564) (lf 16443482309) (lf 16443482309)) (node (lf 8523817079) (lf 5903651740395191353366) (lf 8523817079) (lf 8523817079))) (node (node (lf 12147925139) (lf 1144026463994478597) (lf 12147925139) (lf 12147925139)) (node (lf 68723570860085) (lf 9297996781644673400884) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862863) (lf 124806918291512) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260685) (lf 120956614328346) (lf 3260685) (lf 3260685))) (node (node (lf 4228046863) (lf 918833285130780700) (lf 4228046863) (lf 4228046863)) (node (lf 8486466154191170060422) (lf 8412634134196832010298) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8781695141208057757862) (lf 7674566187574735667212) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260743) (lf 1044956070835716132) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1220741) (lf 3539325) (lf 14899937368) (lf 1220741)) (node (lf 33538393350181) (lf 1144013269854748716) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609439695047) (lf 9371981942711529554020) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114718383) (lf 1044913185855356942) (lf 17114718383) (lf 17114718383))) (node (node (lf 96216999387275) (lf 95666438078510) (lf 96216999387275) (lf 96216999387275)) (node (lf 103915996881045) (lf 1144009971319881774) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 1022405086678351898) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466164280) (lf 90170020102166) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3825410069) (lf 123154228772960) (lf 3825410069) (lf 3825410069)) (node (lf 4228341807) (lf 8412724202890844700724) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212065) (lf 15235317828) (lf 123710025212065) (lf 123710025212065)) (node (lf 3490079) (lf 8560027928508030550048) (lf 3490079) (lf 3490079))) (node (node (lf 2886000675) (lf 8053506076) (lf 2886000675) (lf 2886000675)) (node (lf 14564270279) (lf 1008908579166224442) (lf 14564270279) (lf 14564270279)) (node (lf 8121032745) (lf 999900281741705228) (lf 8121032745) (lf 8121032745)) (node (lf 3473751) (lf 11140579366) (lf 3473751) (lf 3473751)))) (node (node (node (lf 335897) (lf 102258473926661) (lf 335897) (lf 335897)) (node (lf 91277957943850287122169870) (lf 102262634922028) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510223437) (lf 1130506869958737932) (lf 6510223437) (lf 6510223437)) (node (lf 811091) (lf 7674539170375017906196) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 1135006071070359604) (lf 3288604689) (lf 3288604689)) (node (lf 93696104730988573316399126) (lf 7896134300734210031662) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571222) (lf 1022425977802244128) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1139548161054703804) (lf 122055857520662) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3959660571) (lf 138546787581957) (lf 3959660571) (lf 3959660571)) (node (lf 103366442483872) (lf 1144016568389681206) (lf 103366442483872) (lf 103366442483872)) (node (lf 843875) (lf 1859804) (lf 843875) (lf 843875)) (node (lf 3440943) (lf 7674728328156437577760) (lf 3440943) (lf 3440943))) (node (node (lf 1026919682161262724) (lf 1035940071326973980) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13758980235) (lf 8486466156383682871372) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 14765096972) (lf 811051) (lf 811051)) (node (lf 3490145) (lf 14765391920) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1384601) (lf 9060679708) (lf 1384601) (lf 1384601)) (node (lf 11215841098488869093392) (lf 1035945568885194796) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 680003) (lf 15234875406) (lf 680003) (lf 680003)) (node (lf 1728691) (lf 96766955749396) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 1008908580038639674) (lf 1812127763) (lf 1812127763)) (node (lf 11584834534455804051498) (lf 9298185929530488422446) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14564384921) (lf 124809469263908) (lf 14564384921) (lf 14564384921)) (node (lf 3162371) (lf 7674566195271317061658) (lf 3162371) (lf 3162371))) (node (node (lf 33537051025429) (lf 138546786959388) (lf 33537051025429) (lf 33537051025429)) (node (lf 15369576645) (lf 1026943867054456886) (lf 15369576645) (lf 15369576645)) (node (lf 9003056068993060733092) (lf 8559955859918876213260) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359035) (lf 127554087092256) (lf 3359035) (lf 3359035))) (node (node (lf 2751782949) (lf 1144031961552699420) (lf 2751782949) (lf 2751782949)) (node (lf 121509793849485) (lf 963883578008715342) (lf 121509793849485) (lf 121509793849485)) (node (lf 1663147) (lf 7674539167076483022862) (lf 1663147) (lf 1663147)) (node (lf 3441003) (lf 114361826410556) (lf 3441003) (lf 3441003)))))))
set_option maxRecDepth 524288 in
private def p32552 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2022382c3d308ae189413b8279155209c405b842b16261ec4355870510921ba2888c60b08ae0f4c05383f0a1ff43841f9458d966a16345a6856303de44441178233222643fc34e86a90b360e6459c50ff83c643fa889c8dd043207ca888c5630c4a1b2c0f781e32226444488c830f050e19cc58986ab06921bac42088470e161c0c40487730c920b7c2d29114a23307bc36585632226189488c511d8e16210488dd0a3162544460f786cb0ac6444c31282772222446618c8331169e1b5458988330d560d2438588410dd5444658983490d960c3c58986ab062605740e48673050e158c0f781e311ba1bac423884b0e061c1c3b9873f05be0b6488882e10b360d5410c81a703e609c405b81a2a22f1a2c3685115a222166a889c6030c1218041ed8b2ca2230e640938b38a21f1924886c835106e202a885d04d1011442630590eb0c921d6c883c8431011441634586cea1fb05844d55051908a1c043e788410e1620cc36786550a0d1c2631286ea8b1b1a9c2c1862503de078c46e88d921fa19f433f905103920a5c3848215162608bc1388349018600c42c68703108e1baa2c6c3e10abe1fc42c4858d0b4e0e145a5837906d943f635386cb03c643f487fc625044e08bc51d8aa904f20d2c87a50fd861e28ec30583190d4e18941988b4f21cb1b5486fc83321ab1c2c42086e8a0d33d743aece8f0306373a384c1c903f51b5e117827083df1b5c5a8875d03de2aa412ec347162507be83486d716a243e412e8b4f0426086431081e303de2d3486f86e90e02211c41a87030fe21c223aec25d169e1d743b2c61514751d8686c88408ebb17942f790690432084c12e8b4f0eba1b5c5a890f90c421bac420870b10661b4451d875f865a26aa3aec6830d1615ec5a547098c0e18842f785e50abe16242d38b4b0af61a0c36746d784ba2d3c83482150c4217d42f888dd0c7a18fc31b8b3515522d34303855f162607ec0e484250c7e2aa486a8fd28b170c8c51d442586722c7418783170632057451d822907ae178c3fd88010e161c1441987d30dae195428644238e121d9212eca3b084a097487c8b5084bb41a4109821921ca2d2c308855d0c42078c31e863f0c6e2cd45548b4d045209e487e825d0eb61d743af870b0e021c0c40487fd0fe2192c2f184230b15097631f8aa90c7a2cd431081e301760972212d069042608648728b4b0c22157431081e30ec22d4431e863f0c6e2cd45548b4d045209e487e85890fda1fbc3f8870b0e021c0c40487fd0ebe192c2f1842504b91d86589834920d2084c10c90e51696157431081e30de2211c42487030e0a1fc43b090ff155207bc5a690fd0b11440e3af910190561fc287fc62103c643ac51d50f7845a096a875c22904f2096a834c1e321d6070487b8aa903e218fc8348b50a1bb43742c450fd8b4a169c8728b4aa0d32d34353855f0c421ba442387030fe216242d38b4b0d2e41a287bc8dd049a43dc5a8863703f1416682c85e2a1f70e1c2c650f7a1ee43e63558b12a1ef18840f18a3b04522c4c86a834721eb1bc4869825aa1e7141c32a86d2a1e30a3417f50ef845a43b61468306a0d317bc2f29068a1cb17bc2f290e4a0d315ec8348580a1d7237486850e9835a26aa873c5130d261b7286fc6a70c42437a872c6910af5438e28383f121c31f3442187a2a1bf211437450dd8fe21c0c42386e8a1b71f3486cc8431065435e4088760a1ab09e451d50d38ec2204442450d183e618ec0fb477b8ef61c4e4038712a19f0d941ce42cb8082084c0e081dc85830b0433682ca820f041c0828680a19b0a3c18750cb8ce619fc26d50c9897a130c34050c7807e054c04250c58382076a2e3c05306d60f6c1cd443f887e171a861c63907b61802269c05109a543060288217010942fe08181228003003c000820903a142f608181530245134e0fb802f073d133626984cd0d0142ee1de843508ed42e602983c1010942de7bf86451ee142d62b186c90d661a02057c03d015d42ce1098051038207da858c051042a07e23ccc82f0f3142be38588330dad42b63bf87870e161c1c41987d50a12142c32a85d30dad42ae31f86f6a1530cfc05d81a2a14f0c14852c6630a191b7e36386190d221b7a851c6ab06921bc2850c81b10561e0a84fc3432132421a84ec8430efd426e1839099a0ea1baa84bd0830a65425642187da88eb1c04422447188e201f423a50938cda1b7a848c4550a6d1e063c087870e021c1c42287d50dd21764285508f868218cc11686ef20ea0c0a836c6cb066241b436f508d851e0b222bcc5610af11b9618883130cda17b4372508b8c620f5c374865b0a0d42260b0905ea10f0d0c0af832104560c0a842c169060d420e82687da8dc31b1c3705081824e068283fc56120fb0e042c0507b8d1a185419486d0a0f31bb437786510ba21b42838d0710e1620cc36986510cae41de376830120eb2114839c8370f0141c63bf884106021974376506f8d8e1b7a836c5ed061d41ae22a8532a0d30f1c2e650678f9a1f3c38587011066211436785d10dd141860b4822d20c21422832c61d0d8e145c37150638bc241863318306a0bf0f54285505d8cbe141a82dc5e3108a416641b87fca0af1a1430986d0a0ab1b2437d5053851a0c12828c29503ed413e0b48302a09b210c420504b8d261b922e3c36b074517162e280830b8d) (ReplayFast.packedGroup 6 0x20cc42187cd0f7a0f5c59a8521167211f48a147bda1fa142a37ac391163a09745a8858b8bda17a42f28475a2aa1bda1cac82b0f790e462c58b4f147608ac30e8b2d0c060f5437a839116720e5459a852116a2189488d84750ff90e561c88b390b162d3c30e8b2d07aa28ec11586191696157430185e70bca189c22b88010bc60e143fd88431012191c2d285a7169a1adc2cd43918b162d3c30e8b2d07aa28ec115861916961574301912116a20e441ca8b350c4e115c883c5e30c8e441c3fd43958c06162c5a786191696157451d822b0c3a2cb41ea912116a211f437a851f1686117c8b643918dea162c5a7861d165a0f5451d822b0c322d2c2ae86030bce179446c85a50b4e2d34359859d0b360b2c1c28801166a147c21a8391072a2d0c1c1845f203e15ac7cd48018c4e115c2f1915708511ece3f087b28deb162c5a7861d165a0f5451d822b0c322d2c2ae86030bd2179440085a7169a460c59c912116a21acc37a51838b162d3c30c8b4b1002169c5a685a50c3a179c2f288d90d6e16742cd82cb072e0e4c1c19181a04e15ac7d148018b162d3c30e8b2d07aa28ec11586191696157430185e90bca460459c914d16a218942f188011022212488d51818b162d3c30e8b2d07aa28ec115861916961574301912123022d42890c6250d5244828c0c58b169e18642f485e50dea1acc8bfc5c52091429e0b190a6a2eb1e343c4458b8b1628ea3bac7750fe720443f9458ba2ea210c419858aa2fb0cf4878517b851a0cec17f51758efe08ac191816922e945e637591778cba0bfa8bad053162545ce84e88328b17180c2c586d4a2e305a4285516f84ba2d44212851d167211f428f8b3507ae180c30e8b2d1476115c8b6c9ab014e438a8b5c6030c3a2cb451d83d508be029c1f887a30e171c2c3e6916782c2142a88cc8370fb943ee41987ab90861eaa380c55f21f5097612e87cf0e0221148b3425da23207bc5a7825d1552452418c91699082459e89a8b12a2cb1a9c31586e8a2c703a4063513b870e161a88cc15d03de2d3c849c7df223107be12e8aa9045e1b2c1988313061e0a5c0f790930bca09d4872c09902d9424e365833104ba2aa41179093061d09764d5825d0c66058419890e5169d447e1ed8414a0970f1c04247fd8f9e1ff488f425d84ba18cc37788450e02412c89d8b4ea097458c12e86330dde211438087fd0d96412c301861d0c322cb451d8b4b07aa08a42ae85e2a2c7097431986ef108a1c043e79163169e145c59690891355458e12e86330dde2114380913ba1fa44ea8b0c3d722bf11f4283515d8e2601928adc21f0b99455e3fe88370f591df63ec877ca28743f428450e988fa12e23b2c4fb228510962128b128df7189483e4425a02a1d945a790e91476185418c86cb084a2aa48ab86fb16a21894355915990821ba28abc63f0c822d443828b34884b18a41a38b5120aa1be42fa86370c7a19cc5a68b350abe10928aac673061d454e31286e88ecb1d942899044a2a320042f1514f824e3bca8a6c6b50de9452e3808834a1e7115c326484190822114385870110661f3c87985d30da941461ea861320a14526365822f0625451e1178600a28b0e0420a507d8fbe41f488c51438902137a89fc66d0cfe12a283ec7cd0dd21c2c328907ca27b210c3e651198a1614242ec9118a2771f3c41a913a8ecb1d94874d13f20291d96198876491af01f404081b88dcb1b2c3724765a1d22d3c5a188db11ae405489f8f7d0eca0d441a788351fc23fcc38087dd227943a68748b42a2831aac37647df90822114385870110661f3c89d47078e0e1f7a89fd13f15520d14589513f8d9608bc187867316260d245a8863f0df944f610685370a6a038c1da81470ef701943bd82f0a277142c28485d30caa1b3a89cc10902d944de0848130a26b1894851476586321d92872d0e5147544ce34984a8a1cb185419686d521ca20cc32d870b0f9a1422898c6cb0df5439630a90e4a25f120c2428030a25b1b2c37e43178d960c5a86cd0d90eb53b16093834503ce3b12271c6cb0d6a1be226ec4e30ce213721f1c6330d560d1c37543e187c60f84018512b8d4e18ac37551298ac618e41cc86b70b451d963b286d4a24f37340c48ff6a24b0864109857aa247158c2b381f4a243416c374511f8a0e197c2f150f98e161fec2f147d58e0e1f52845c503010941f641986cea0bb1b2c19883128ebf184c382c7050d9e20cc38587cd1082422a382c3d70c62194432a86e90e07163428343df906e1f3a0f7c1ef0382236410981d887bb0f7c1ee80308b1b11d43e7455b805a05b20f7c1e303de08bc51d8aa90c4a097437790d321d507be51d8625223616342ad90f903dd156e42287010f9e0f5c82e41ef8b1a1c14596875f0d9607bc0f1855b0c020f741ef83d70e062d2c34b907c8e07189442287010ffa182c2f182291552211c38187f10f9e1b2c0f188dd11b243745a681f100620a5c18b911d82ba142a86ec5a70b11156e312855b0ac2158c5a58b4d0d4e169c86e5115a202211a3afcb2d0c1618943af911b0d9621043858833222a0c64189475f965a18745a783d70c1618940ae911d0e1620cc3af9114a23b1f34420850f2233196c37451178aca159c01851158c3a186c5a7911716951c160f78704a2271aa437447a790221e9a382c4570c161894382864d223a)) (q (ReplayFast.packedGroup 6 0x1b7a8fac619072147ce34291f18c26476c8f7d0db0d9d47b607580caa3d71ec43e951e98c3a41ba8f3c63d2299479628b86dca3c703d40dc51e1831e14da8efc4c10a0947763838532a3b711f48ecc3d50a0d475e31e851f0df9475679c818d1de5474e22a9036a3a3385c0ca8df6a39f069c1ae45c9844617228e6c5e50ded472e1eb8506a39300b409551c7821204aa8e2c697070215e28ddc4dd09b61224095518589d21af28a8c22d060d44ee10d81d8a213088c2e650ef83263df2875c63d0df9429e07480caa0c30d2c80a4efb8452203a224c5f30891210e7f986bb207d20de1b2839e906318f437b482f8b521af2415c3d5101d20061e9880090530cfc8304823809a46ea410c3d5214d1fee19d87fa903f09e4884481d8d5a44ea23ac6c908e910c62af84309023061477d48078abe4612401c62921d51fe619c90ee8adb15742b64117806e045a2c3c55f0b0d074e01c81d283a300e40e8437380760dca1b8c03b06e10dd601d8374815b00d405640a9806a02a2055c035015504a60238128823700dc08d40bd808a02f20f5c04903d507a602481e8823b00dc08e41d5807207520f6c04903d9046601b81188717012c1c5438d80960e321c4c04b07110e3e025838e8b13157c2c447e5906e1f923f6c84310051f8642187ec8f73210c3dc473b90861cea3cac8070f291d2e403874a8e3f201c38f479f900e1fe23cec8070f3d1e4e41187928ea3208c3a8472b90461caa3c6c8230f391dde3c687768eb31e343ac47418f1a1d023e0c7e10f811ea63f087a88e7f1f8439f47398fc21ce2407c81122a11f9e408880e8fb320ac414476d90561db23cbc82b0fcd1e2e3c587968f971e2c3e547a18f161e823a6c7d90e991e464188790802b20bc00a474f905e1d3a332c8210cc9205e40f8664900b20743324803902e19922f1c8050bc51ffe40185e28e2f1ffc2f140658e2e019238ac71500c91c3e38780648e1b1c3403250dd8c46157c86e47cf868605a418086630606178432e85db0dd6211441b87cf0a1915be2ae856e86d7014c1b551ab809a46aa8abc04f22ad458e0269162a26318fc898514d8d924532868c05121a1470e07780aea24b158489250cf80a6433a89bc04f226d47063189112a19b1b2c866443f80a610fa862c213218942f601f90bca17f00fc85f51bf812602ba0f9c05103e507d602881f483ef01440fb41fb80a207ea1cfc053073d0e8e02983a2873b014c1ce439b80a60e6a1d0c05307411be636486f88def1b2437b46fd8d921bf20fcc05103f1076e02081da816700f4059436d8aca0db2091c03f0245032602680c8819b013406645a38ac6168a096c04f025904c60278130825f013c09740cb809a032a062c04d0189031e02680c6816300f405840b5807a02d2095c04f025515ee2b0857a8aff15842bf45a18ac616822cfc5630b3d16762b1859c8b37158c2cd41d9808207620f0c04103c1077602081dc83bf01040ef438380860e0a187c6cb061d0c46365831086271b2c18943158d960c522bec5610af916062b085808dc71b1c37146dd8d8e1b72891c051224546f634286ce8dff090c11f8db0802b1bfc00a51bb818a026c04ec09d0c0146e635e8827106b20dc41a86cea36f39440c78f3aa36b079c2d68fc29d3f13a47754d839b06394c0be8e9ea3671a0408980a2a36317e411a82330d0246be2438489006146b67a98fff0a62400a051c5f90bee028c88b44318c5616221b5c43106d60e728d5c09d018d46a630881cf048d1bc631786a70de1469e1e984550855410e72082551f7d408e8218f9d0ad6408a8d2ce8502ee3c4279ec48109553c0e0bb81831b253ade74b81831bb537e679e8e7105423d2a6f2cdf91ad205f46f24e119e063adc0cc8e10a347007c010816ca34341343f1519f912e223c19c889aa33b157c31786af233942be85787ec8a7314e488cd119106946760f38588a337440c12d51998d161834368475790221d5a6fecf951d120a847f248cd82fa32fa033c8d5118e006400b8067003a01dc28e851f02ea0e7c46688cb02d202ec1c38dfca32f39d48cacda702fa3c228c9c1cf1f0d3bde23e85088f6320443d84d9b9df6366c0be8ef69df705dc0c18d8e9cd71dfc17f4d9d807e00f40218e6b1b3a05f477d477fa15e1dfa8c8d17d067a42628c7c2990d011fa6116833905fd1dbe15287e910221dba3aac7e710561d528c6d0d70f09428685086648eb7210c3ad518b83fe342a8b6d16d00c9462601f80430956139c29947f18fe220ac3d7518790221fa28c2c62b0b0d1c46411871100c9460e3f3882b10711cce4178732903320dc40c8664a2df1f14394c8310e5145b638d870e8f8f1f1c411916b8e8e06ca8abc14f02551dce4158772903720ac40d8664a2ab208c3e34725905e1c928a1c7f30f091c6e418871aa24305640798084a23703d404250fd89f21c4e03287130f91439e3e388230f6d1d26411874892ab254c4aa808482e303ac042416f82e200940b750ab8ba61b3a287c303095f1e2428744a7894e19ac2575095835a14da5a5c297052a0f723fec6c921551fee1468169210a14243c4c7890f1a1f5a3e6c6c90d6618dc37b47bd867a450237ac537084b42543e643918d8e439a12ec391163a09745a7916f168645ac4d5425d8dea0c641c88b1d04ba2d4421286030daa) (ReplayFast.packedGroup 6 0x39405753bb8c7609b29dcc02b252d4ede07d811a883f17942f98418882f107c2f58416a76b104c1ff8600a7670a5411983148e5f045c176877d0e5d07ae2c281eaa763053410b82f6a75f15c42018382a75b036401a804701f61c3c39493a8a75700ac0138172a753060c08c53a781fa05dc08c47c780c6017c02d87c709e54e961e685cc8d331a642c0444f86c20dc2224c449089d4e8e298903e8e470dc43c58722a74317349cfc07f0a094e7607b8478a73701e42825399881211e29cbc0f108ed4e56333867109514e4e2f285f308354e463c58730a71f0564282538d8c8a41229c5c08300f611da1b9c5a706e54e260849156a21f181c8875387875a1c421fdc3fb081618029c2c2090072011c09c915ca707089498e53818916126434048058fe620129bfc10f0d011c8607d811880c3084c0f9405d80c2017403181d10e9a1cbc390937d822e0034054537b899204b29bcc0fd02fa04629bbc43509aa0e6a9bac09301614dce04f816ca6e3022405e536f812203940635179a09a42748bc536d8cb219849b5c6eb20ea0bfa9b4c21b03b9443e88786cea6cf0f849a4504b8086412a9b2d15d00ca1cdc3d0812900260e22655c049008e32aa9b1c7d90d7d12de35184e9096d4d8634d912f09554d7e8c1856ca6bb03540698f449c13038406b8e08a6b70ed46a74837877620da9acc7d9108d4d5e64e82a31a014d5637790830a6d4d4e19686150da94d463b086d4a69f03b405a534d829604ba9a5c0e701954d2631c8600a68f024c0b6534581ca02d29a1c6330dd5382e0cc8e0aa6831db4153533fa0de17b418a533d862e0a5c098533b845e4ce63fe8673062d1b4e34286d2a66f0c4418986730bea1bda99ac71f0e594cce1178316a6630f541f9532da2ba4cb2997c69f0dd94cb63e484f4a657184c36a5329821204b2993c28905b54c9611492cea64717d418b504f845a413a990c69b0d014c563eb87d522ea212c98a50f58c6643d298fc6390d6e0e642cd531d879a173a98dc1cf0d1e15ba98cc84520e6421298bc34b0dd94c561a186ef0dda176c32e8306a6270d2c31986eea6231a54837458b86624ac42c5906ea61f1a8440d530d81e606e2985c695066a41ba984c33f045a4212983c33f045a1f5c8ba9084a60b05a41825303839e0a928d8c28f23624332980c3d70c6a10ba97fc30b0d014b8e146833b25c54bf61ea9170a5f7163428552f98d9e1d8437652bd864a058c95e52af8df2415433992aea5ef1a642bc52f58bba141a979c63f0df94bc630a86cea5df0cbc82a85f521994bb635a86f8a5d7120427052e98c62428a90cc61324314b9e8339092a5cb052409552e38fae1f548ba884b210a176c8515115a22a4672970c6b70b394b7e35781e7233a1dd63ba82d8a5bb0a3c18852db8fbe1bb296cc5e10a153bee31a8efaa5af08d418952d58b4a1672969c22f25014b46195868d0da54b3e05d863504bd4b160b4828d25894b3609384e91db94b2e098913702160c42964c1e71f7d469e05d8635234d4b1e34291faa58b1fec28485df102d4b0e09386b121d14b061eb80bb0c6a10aa95fc28d06014af68568300a577053c09752b981da106295bc3db0a494ad610b81f8a56701ec03f81b8a563199c33686f7255f17d418752ad8c7e08bc23a52ab83ce3ee2954c157254f06e403d82f6a54b01f41c152a38952129c34b8382a5431204254529fa1b6142a94ec37709494a6e03c8478a5330a3c1625297829604aa94ac28b06094a4e3208600a5230a3c340528f84560c12946d1190a694a2e3ea884b0dd920d641a8844a20b1834882528981360332943c233046a44ba942c095015d4a0e35b8399090213ec26d5281865e433293fc6b30c6e1bf293ec47d0d521a1486fd0670a0e174c2ec90df0d9d49ee0138298a4f316941c2859aa4db1f5428445a18b3616842f2863b224a49b40f9527789ce1af293ac7610da149ce31d859aa4e307140ec526f8c3e1802936c1c10af549ae1b2839aa3bb47ec22a91dd107949a60c684b8a4cf1b448b98300a4cb1b3c419913d0a0d482628a9208a4c718dc35983bf079a166a930c6370d66168c2cd925f8432173a92ec60d0e09496e24084a4a4b3063477140bf846202fc13852578706129292ac5130dc1494e09584e0a4a308640f9524f907a1b3a926c37124971e2c03252498c321a4436e52479046112a922c7e11049490e7ba8f69096a3af2920d14b0f7548fe1ef91daa47b08bc13a523b85c20b0a40bc7d5102d483e30c920ea47302640625237a296209a91ac109246705340955231a37600b41ce522f8d0e16a435f522d844a1732915c7d90fa11fd61eb847d0fde1fd41ef87b30f8214342178199097548a628984a8a44f0e543e8522582a6048a911c22f061d488690c850aa1330d0c84c87cea43f02640664107820e048a90ecf7f1eea1aec7a7521b9efa3bcc0ca90149087210c8245219a1b61b4290bc6150da148561c084a4884b06b40b08424a42704a4399870ca4231a5c2bc520f8d2215e2906c5110702120427d86970949451623383db0c3614448a2520b8c364512904c61d0db9481e04c80c6a40b119c1ed8446a4070a0c1408084a40318fc8a651ff8c7e41528fec16f02d23cba212c509084a14d28fdc6130d9d471630d91c4a3f31ad43fe51e58c3a1a4c8f251f78662))) (q (q (ReplayFast.packedGroup 6 0x236e46d94478b5a16d450544d982921362389c5610ace1c4aa22c5610ac6280c2d48a008ed742743b55441804a02c2a1fc025024550e6337867b0ac6159427084df086a0e729cccd671ab61aec69553818ac6159c0fb537b8bc214329bbc43d26dd39160b18ef69c87158c2b284c1073d217642c885d0109215642988550109386e6ad8d530a6233aa65bc40119030f0c1c14599807e166246dc5610ac6234e50685a71425213e0fb826c8f3f03c49cc4713843a07722e0cd451aae12d465b45998206024c88b44d398da060c64f44d18fae45d418044a387ae142a02cc0f708ed015602380551bed015e38984f280ab31fc64080491c46012c72284d10b32128c086805526f6392202ac4d30ad201540248e23276238cc63f8c81009639142688599094604342cb8e510b06016402b86bb0b821e7c3e4884f26ee04b2269c0550092388c9d88e3318fe32040258e4509a21664251810d0b2e39441658e1b09a6392435d88db28720a840918de889a701247118c7f1902012c72284d10b32128c086937a8947012c72280491c4613442cb8e510b3201546408c7f0cda1a5c9d882cb1c66386c2518e492702127472188d31bd113460248e23009639146408c7f287e07dc01581c928821344269812ca883012c72280491c4650fc0fb802b26f639248598e1b00aa1a5c9d88e33094639441e085ca89471a5ca2286bb1c86236c25182a11bd14dee0a7937aa87f012471190b31c36012c722808300fe50fc72484c9073e00b4096543f8092388c10b8e330432394403f80550d76236c1508de909b30404091405580963914a1f80491c46012c722805509b205340a784d31c6639242cb86bb1ca1015614d800900aa136409093771bd21f14394811a89b3136434d80491c46012c7228c8118fe51029bbc05500b2052c0a78e171c924ddc27c484f8096391402a80590962132427a8e4889b313640258e45077e0eec040869b09561204242812c89b3020434d804b1c8a320463f810109b238cc157884e89b3012c72283bf0106020403e869b09b1511635d856b129d510e27983750f2b1e543e448d3854215ac4695441825a00b40868599073d13660248e23009639146408c7f09b207dc01581c9109f134409644d99c920124711804b1c8a013c6408c7f0b2e1664728810d0d7604b442783930109134626884d90d0150fe26a8e4e89a7020403f84d2a87b085c0fb543b8202052409653778096391429785311c8e393c1de937709aa00b40968079217550e60a4814d1bd20a847194db3838207626c3cdb305ae361aa1bc1dd0596087c2ce5435852a08cc18752518b4649442cd4fcb8b02087c2bc4ad388be116c5694f9382aa42fa2b6c6870ad937166e28f9304823f2a95cc0f5257150ce076841aa863039c91c542f88fa1432a16c6ab0dd5435686a8824a83b1adc8d8540b8ac61adc93253218956103c254531186664c42932c4812641437e354847d21bd486690c91daa1b749d4374496988fa25a240ec55f1039264e86d850c92d31b3c86d91ca896f4f44a0e898d08fa502c4cb860724ca502c4cb89950c0e50744c6896913324f441eb898b0c7a12dc35989930b5a44b44c7942b8a3e4152896c6a309d246e225bc96913320f5c4c5863d2816265c4ca941d131a1a8c303847d27a244b44c784e90d9e20e41ca87d9096e1af41c285a50b5a166c4c9512d87ae262c31e851f2259508e14486b10fd950764b4899927a2508c28e8521131e262ca0e942988b60f5c31386070d9e20ec419883d0f6244f438391e18856478428554278faa181c92754258b0e1af41c284e709b5508e4b492ed133150861cc931f281e13942d191570432507e01581f2a81725a4a05541d8b16265aa0dc38508a6111aa0cc14d025d505e89b8ef2a82b1f84419541390761f9c323541180f204aaa07c3990d6e136a8b5c71122d54ffe22985a50c8d4f262da86bc93230a742b74969a792265431286e9108a452c9e98997066225a44c1c69320dd25a62c589990c4a260c4c793d10bda180c30e8619131225a44c8845f0b6a191c94093fea81b024c189540b8b162662861c563218541fe34b907ea8134f3c2b7540781b609fc054871b0ecd50169e786bc93071a4c4c154038dd6176c17f54018d7e49563ec880c9307495490489890c1226549e88319072218644b489910b6a0cc44c3822b066a260c14581cf0ade1f8c84e9304a7ff260c40681cf0f2e15ba9fed0f90ea54fee28e927ea7f3147c93f47eb8f521faa9fbc21f03c14fd614487eca7a34f444ca868913060cd434386df13214fce19a86e0a7e30f541f653ef8c4a182422f8646a7db08ac17f53d1a7a2265a9f5c61d26154fa62d293e784ee19229f1c6250d3e16d49f153e58d261b829f1d3bf0dd54f86233911ea7bf0d24840523b9092211c8c387d90ade1afc0e5923aa7bb19cc16153db8c0e1b529e5d3cb10914f6615f84a6a7a7181c9e986d50d9e0cb43428a2c8fcb1f944055363a6c6211a9ebc5b50ade4f3c35f53d5890214122b6c5b50ad94f4e30386cf27a31a144ca53cf8fca209a40ac75910294f3619286d4a7971f9c32453c98d5626129e3c6070d9d4f1688586e8a787181c34686cea7830e0425651b18d9646c29dfd10b0c8d4d26238847901d611422e3c39f0736171c9a4410d821a042c34053bd8122) (ReplayFast.packedGroup 6 0x1922aa4c0ef0169551e2f285f3082955161e385ceaa8718a4324455b8052156aaa0c053072e00c2a9fc0f1237d1f863f08808aa7b09b41358641240d491e2fa85f90bfe491a61fc5ad187d4ff605393fcaa7709b48b18274a197432c8ab84e4aa7300a40635537852a543418b45799f9617342bc5125a24a07d2a9ac07d00f617340ec857aaa671a8431185ad0b12491435f55318c16092aa97c5811f960762410c3d50bc6203c8ba87d310411c0e889847d0e0554b604980b2a1f343e4404552b9f3209146e753dd8cce4f729f4c63b04da4fa42ce55298b4a1922a93c22f21995496a0c812f02920b12850c28d02d211f485092bea403147490055238c1a1a2c2b7552182d24b6aa8fc6d122f745cc8bd551d82c2424aa8dc5b52a334d8c997519b83ce466ca8155178c4a181499785b527951dd60f387752a2b16a48ce450f82d21bbc37685db0bb2196c287551387820e6aa88d07b0ec24c4aa87c68f0b6a5372a86c027005605b2910c3d52441542e2f286670ded50361ea94f8a7fb09e411493fd04955006a008648a79f184434785b529ba4f3c98d4dab814e0c9c6d5409581660254a0655098b6a0d1ca6e9359265d541e194822904f241ec3acd1a90eb220fa93ad2750dd5541635781e70eea540e2d3919ca7db0a2c18d93ecaa030b841ab54dd85ca1a9435f4009827a00229b3c56326cd20d6303883480070eac0015489874e52223cec04b0f391cbe09f872e9003182440050e387aa438a8c8c6ab23211e561d58794a75b0ee4a6e50db8d3e436a9d2c13727594b9608092e4a74308949d2536d879a4e822ebc5d726d9207e314881ea85b0a34a1652cf8c6e4b3aa6cc3b929b1534e09f94d2a237013c88d546381d2518a9d4c13d2751113e1d5844ea9ff04ec9db41eb840a07aa917c6a1245d4ebe1e593ae886f0f0421b548d82b252329b0c11f26c153f611294a2a9070f1ca4154a184325282a39c6b528e515b6302856c903b18b440e537181a24dc2a7dc21b03b54d7606b935c9c13038c70444318d4e10c2403c6a7100d261e25b89868e6f039439b4055808a0152935c3bb24d50dae1de836aa19f0eec86750c580824312a16c22b067a0bfa967c6b324a138be0c98e2e906b20d4a1650d3a1a64b3a8b7c14122dd53e60b1850aa9ef1f5428554f58a1653ce2c686eaa9e317442ea936a8b3f18ec2cf54ef8446173a3cac13b06c212d41ba879509e953b61da80e30e1953ae07880b4a6cb1a5c2bf473781224dbc32080c48007012c25a93650f3a000c39b8128a9d3011c09d8710a5ef076497b81daa9cf004405e54e58a2214a2a71c0eb087a481aa70c5eb0899537e320844aa9bb0844a6dc1470e2153660a386bb09f1002e01d87930e22002c1b854d781de46faa6ac0e92471534e150811ca9a303c42049374a99f49842e240a18142027c30054cd81ee088c142459181ea11e221bc591086e0e72030c1c100c14fc630993f0a237052c88d52918d964a42a65c263299303a441154c787a60fb2a62d10d0c994e6e1de839c84e701f49cd426b84e617d413554c38c52097aa60c55f0c4643e29efc84d0ddd11d631f822f04e20d4423a4741a7be1d0442690a2a97f0c8c4e554bd8296471aa5dc0e7240d52de22d94b6a97303b48df54b78176391a86dc68521b552d605784168e4304d439044f7a2ba1f2427b54878736521c1cf537f82224dfaa58c089296152ce2e2907f8c3641faa58c0d1015552be30d857aa95b0efc04254ab809645aaa54c44326dd529e21e80eb018d45b60be808b01ba45b4a4a42f185420bc2a52c3cd28854d860128021003200ac9b0544382b251e202fc06300be510aa51c15b05ed52862cb81f6a93f05f4a49549d881e02c2a4dc0ed0161526607680aea92f18fc3e6943d04d9525606e83eb0155524e04580aaa9230894042548f8c7a4152a46c3c90a9a14129c3c04b270d522e00c802101090a660e28298857b0af4156868086cf0d9c1c1548980960d8492654878c72167215cc2b924494e9e09e93a6a90b0ae485e547d812a025c3004745898a51f2004c03703661d143a387290e22002408c54838aea0e0a6d9c2131b65516e01b945aa90300dc0a083b528b551fe28993e4a8fb053c994547b89021392a3cc03d01da0212a3bc3a706c20e241b8879b8f221e6aa3ac6850da151ce29092f2a3cf14848f3426384c6099c300547180fe02042cb85cca8df14fc0dc546d829e1314096516f823245bc279546b888246aaa34c4430735519e22192068f3b1e748ae8005071151961dd844324d5518e13281f5004e03226b6c03b07624572408c8111ada05ec6ba5461896a32e2177c14305dd445e04c91169a37332c2988cc8991332246798d1b0546323a63cc0d318f1517e14f813f022d462e2d38bf299df33bc8c58d00a8bb051409e8c98a8b745743968118a6d3039404880c499eb15842b393689923145c1c14c8999ea324414e8c8899eb0a7c1508cf4a8b303ac0488409016133be105820519dd5156a2a870ea8af03640708c64a88b5114502537d8e221c3c38e872926f95156394811c8e270aec38954539a9e14c46ac5255a4aa1922721c3bf1c8535366a685311aad514664c8531192d513e67081771991513664a84b51905512e46d8d6698fb095463e53e38c0a4f8a46dc5610ac6236aa24c54b0db9)) (q (ReplayFast.packedGroup 6 0x564e35995928bbf1f443eb881b22ea177c18256498c2a547ab23c1271dc558fe040963eac8b071c0fd5643863e25aaabcc0df2af14fce3d394c68d2b1a549f956418c32563ab1fc07908e5372e0538dcaac7b45cc3f4563b8c4e116c32347b38c46191a3b1c619261510b621687b30ec558e6086812aac6f0dbc2d2920e8fd30a343f450f38c1243caab2c62708b65592b0ac6b72c2958d61b28382a6f741cc1ef937aac671cac39056318cbe4762b17c45b0c9958b622f86090c9958ae229920aac4b18943234a6f8c1229ba93bc697238a0e042d292770949422e34b84ad09520dfc84554f58d361294254837b2c490a9e19e8869067a4cbc4229073054e0a34a7a908512fd21a634295e288c70eb48b542e78d0e0a3417281cf27da0c6caff8782854f0a9c19e9065265e2124422918707be53d4b1584632c5a4f8c2b6845f007621a4173562da5fa2772b15c2a728fe53d419e932f108a41cc146908512ed537634494dca10b08ac84254f5867a4cbc42290730d4a0a340b194f488c70a9c36f43638456182c40742e7867a4cbc4249187108e1a94146855d0d0e545ca8d93e30ada206c07182e905ce118c1b1924cac5315b49e4836f09ce12929e4c68727912f5622d845f17a92c8e22f8b22ac4f0f1425655a1ab425822a7ac3070bb61784a7a562582420212b11c36f09595886343860f0add587e971850aac0b0f5ca7c542d87be142a93ac4fb0a36153a153c31924ea0a9ca1687bca0eb13a4299450f8f9e41d4287542d908a41cc18c942d2c0a25fab0ec4df0d6e433ab0dc64104d956ce86784aaa80713ec2a952bf8bfe09ba93ac6a50d0a49d283bc5ad1039199627d940e854f0c6419a82a70d1241da153c33506320cf414686a528061f643b6866508f61a4c83b82e529ba0a9c15286c10b4a04540e584e709521b6cad9961b0f7a211483992bf2a1e058c4bc561b867a571a83bc6a5051a0cf4b07896b02c641dab0cc45f27c555360b1954cac2b0e64272560f84565852b02c33d2c09582631886eaa9e318ccb075275851a0cf4a7886d12c1249d2b0bd61306bd58563129190ac2701ec03c82f6ac2306046d3560f8c622b92992c279264958362d68806ac1708a413c9556a60302ec980532785ca4c9a93ad4f124e9582641985db213a45f240fc5ad03ce207ab03c1611e69499e0af9266849308a413c8248ac0b058c95f56038ec24412b00c10b0261547e191951eaabb18dc359955cabff1db415255fd8bca4e4c20e83c308ed57ee17981daabf301e414255f78482377aafac15703714d069a08838aa831adcaa055f382c61422af8c7d52bdf212caec55c7ab8e4cbaaf6c22b232157ae2d686a522021f642c482cf0d7d49e61e9864724f210a2af4c3df2395579641d88390fe61f64af255e787964e72af2d577059e16223fcc7f922864672af1c62510694dee9bd8306a5eb20e4419881b227a4bd2a02c5b5280a15b2988c333219a17b49885227824e058487492270a113d2e11583d31e9557860f38588abbf0b947f855dd85ca3f9aaedc5ad0b0d576634f9152abaf3bdc2c6c58d222557563129112aba716d479d5559864208ac3059558a937158c2e28d66a353181413c931b0eab1d548d4476b8126526a154c28b0456073c182876b055157461a193ecab9f0a2c34f936b868218cc116936aab9b09e4a8b55cb8bfe09c2ae4c3050fc742743f155c7908a41cc9f6558387ae560aae2c6f70df218f429255c38c66436aae0c6310dd156fe2d48430ab7b20f496855bb8b6a30a2599c169215a2ccaadcc605101d518e10a9462ab6f039c063504f842a0a12599c33f209d2c9e5998b26ab6b400c80486bb1fc956ce348857aab63029c6de4b3388ae2ccaad7c6b50d01547e115951eab5b0ac434055ab808200fc16455a987321adc31c9250ab4f05a498a8508ab4b1f64abb55a38c4a181c93a55a18b1a472aa01c783280519962eb8665103645d4a01c8472805175e2ef85d6ab3f189486d448789be1374243839ca28f1b2431f914682eb02840ba559d8d221602acdcf7b1d32060c6ef5599861a1802acbc3db0831362e0c48d8aaa8355049285595813611429fac6a527e9564e31b859aab2318642c0558f808601042c0558d8d6a136aac5c5a5263d4c3e2af930eab1351f405944f7877213daaacd5590609561e30d84188ae715cc30f5585851e4ccaac1c635101d560602880530b45554e3119552aaff0f541f8557d83ce200a2c4c6230b5a1a842c4557ba40e09c2abcc46101b219342ec83f0aaef16b435086beaaeb186c2be4acb95862b1498f8acaaae7078c40f544180f251028c7c02d005e463aab8c457298d55be3508586aadb14342f08302aad7189cab155698bc20c12ab3c641088d205640a864ca7af020403f85ce8cbb182c0e785b527ae15bc32e876eaacb18142da8646aac7115c32347e58fca191a92ac6050b6a4954a8752d5a1ae1f9c12d864903c64b5238bc7970e2d558631b86b30b39557e31e95508feb0e1c3fa881caaa30f6caa8555d83c61672aadc46707b6106a0bad37f02e95566330880eaaaf029c30b824a9e97185c4074ed39db2064c71a4e2f9e9638bc76950f38c4e43caaaac1e72a65554e2d68648aaa3119c226554f8b6a311a1fec3fd082218029ebc60527ad55361ea850caa9718142da856d0fca) (q (ReplayFast.packedGroup 6 0x555a356c28b0d1a39aa2e9c6ad0e010c1e1838c37127e2efc2e98319151608ac8bb45d38ba630d48328be9140a0f5449f8bbf02c653da5a1c31d02c64a52183c5d3186a24fc5df8b430faa414c30e8be9060e4a3c6094307860e479c60143078ba630d4829861d17d20f5430c8c2b0aba24fc5df8a8b04562d0c3ea86271e961e140b4850d0cc65aac183566b84f243ca947c47d251d56e62ae95b8a0a724fc5df85d3186a2d0c3ea81692d5a2e0e34986dc8ba72a2c2e98a048eff1dfc18245d3970624fc5df81630c2a0c8c11585d320a553dea7b8b42a51f553450245d3a2ea20fc36a43f5845a59ea1f7c3f50ba60fba8c6c5630ac2172a8bec6132afd45de312919117051bae375861515151bae49f8bbf2cf230dc49f8bbf2cd61baa857d18726351bae61b893f177e1bac2ed8b8322fa45d4426c83f109a41e2375cc37215e20cc82696af0dd542be502893f279a2efa5a1ca05127e2efc5458321215e1e1c49f8b43177d42be49f8bbf051a2e0a6e5c6070da130be191861504561e1c41e81630da2195c1824b4395162bd60b1928e9283195c368425b86721fa40f3918d04b524fe6e5917725ba24fc5a18dcb22ee452457a8b83185e079c9d981fb215e2a2c4a08fb8a86f089417b52f58d3601840f98217058524fe49f8c2b1b9645dc9d990af15160c441898673051e17d4a1b8b43039e3e444a0c327140924fe6e591772292250449f8311051e4ecc18883130cda19cc14b85ed0bea08d4a97925106ca00c2955c29504660c5a8bbc32f16860cc461a8a8b20f620cc826883b25562bd486b90af151645dc61b87cd170655f461752ab865e2d0c1988c35151641ec419904d1b9642bc99d92f5186d42d676d81931c71372eb5a8c371516162c61a8dcb17d2281485a832f168641ec419913d2d6542d62c58c351516281419690af128224fca1a96b92d6e0a3c969928117062bd494390b5185e07ec95556b7ad7250d4b5b861b070254bab5cc69b0d2e5ada6e5d6b5186e162c1f290af15162814a9685191b955ade6159435215e2a2c5a181df0652073c7c856b5a15e4bd442283df02ba424c2858c3507aa2fa499cc33120c94bd68a08b828e0318b438050afa15e2d0c96996b8a15f5ad45c190af18065adc61a91e718261ac4144868d151611f497a907aa15f5aec2108b83068a2bd431f90af04ea54ec04c9338a15f078cb5b8c3517060d1457a86270d1a2a2c19486150ffa1a7435a86b3182630bc8578700ad7708bcb5ccaf5068a2e0ab5bc58b2d6b30dc1a48b82ad670584285850907ae11f460191e718255ac60498030a5174a2c28556af8d562e0ab56c50b07aa145c5f456ab86762e0ab54c69b008200fc163541d8d360a3cad5941cad4f38cc76a81931e9d20762d4881cad4b05a498295838cc61422984d173233145fe93f917ea14b05a41eb95830f0a1f4c8529308a2a30cfc0b483d72d4a1e143e99150ad4b15743029582a15305a41eb90a90e7a0f7c83991518a1a198c8a851858d464612ab1c6272ac55a8e8a591fa8473171482341d18452057c190967a837b081c11c81bd03a15a86306935f220950963509424ad3f0cbc0b7569d865e0c52b4dd47d015d5a6691b9474ad2f16d43148279221d5a561a48aaead270e14403c5a9100d56fe41d88390fe61f64adf82cf245d558e2da9562ad230d04a8b568f8412548ab46c5b517915a2e81c854d1ef95a260538ddead0f0a9c5b45685a1464c5c55e568386422942b40c2a71381580eb0195d8acff4b4c25b53598d3e57649ac93c8acfb1aa44fd567b867e0c0ab3cc325140945de1f18b828ddf1bbc37685db22ed560e1169582acd70cf45c154f38c4a1bbaa61c2792985524635687f4a84303dc239541588b642529b1c5a70f6510b631480bb264a116c2164829a27a427441453018c725082973c7f30b0d4b6e1978310a49f0e1c98051b98d42181c2d691b8a3df181c2c494150d9d3106a798ef697970d245ad4bc98d3e4d8caec4bbd8b5a169c6204ba1832e392a52ec63d088d273e1df839e8ca3184c32d865123de47623efc7df174252445de89cf02de29740d68161014e3c249a78d96978f1a34a1447df939e05845e387df17961a7c8f28bc90d0a4b9a3efcbc7139e05843ef87d5107a59ac8f28bc88fbf142c3ef8508975b19448a947df87ae11f45d645d18fbe424c96d86ef0faa19442e8924eacef049c7775491acee59e45e48511139e2e840b0861307aa142c3ea883d0daa0cb452e4bb7879652425d6cbb723ce2eb2b34c16f2cd159e62899677939e59d60b79606ace70f5438156718c2e029c87153f38c12115c9f98848acdf1a7c374566d8c0e1a143678833209a454ab35c68525e22972b34c1611e71098610a81c704c207cab33d359222559960a890beacc70a5c18b411b8e5a046ab30c0b32a5a08d418a565f804a01e40914817a3b611f440b565d864e1dba6dac5a903ce36d2b2dc4e923b9596641c86d0abff41ec19481cf2bfe20e2949c22f2525595e0e59364acab1e1ca06c7d528194f6683f838127b1594e3f38784aca3129c2418382ac9f03eca2d53f18f4e4fc2287c3430a1d526e2b0949aaa6f08cca9b52838a364a0a98dc611263548ee343923a9eef01ec2e7476f8c224c6c0e7876e9d6f3adc7bb51438fd2450caf0564d8bca4532b25c5e520dd) (ReplayFast.packedGroup 6 0x15842b283832d8603d465b85e70b92556c2a285c0996b04cc2b0856507860e0cb6180f5196e179c8e38c8309361724aad85451969320e2b185671916320c0fa82170272323a64dd6b101ea19bc33d849b09b615140dc4c91826a593a624d6c318d91726a4581b8817b0eaca6d40898ac2158c2b28ce1078632dcb61838318ae0f9401a808901a202ac38e87190e4a02f41268c911892335c12a85c919b13246395878d008a33a41d68c9119c6126c6438721194a326c66d813f04221c4264dd43d19d20eb41c296d9071e12c4a0c4c91875a011433d866909ce4eb42548cdb0e26335410594e925ca329233ac38503ba02dc2f785f708a6112c33a8d3f19ca15842b289eb193616941e38c912d4227c264dc56313da15844f585a719d119d669f96cb1a7e07742fb83850bde02dc229844b0cde19d464d8493196a14fc37b8528996b19bc33d84db2d6217062e089e69937158c4f6856113d617dc2f3856508360e0c1e385a71ab919d62fb83850bde02dc229844b1a7e21bc02185e7014632d433a841b119919d669f83850bee17bc05b8453089621bc02180a3196a19bc33d86690cfa19d48d9897301f2035c02284931936319c6ab814b0ac2159ca37853f256603cc0ed8d15048233f264dc14b12e615842b38c9b28de14fc95980f303b65b1264dc9730ac227ac2b38c9b290207f40e681db19fd32d61c2866f0cf6126c08084e113ce12846aa84b51969333619186d0919b19ec2b085650cd20e0c1e284a883bb34fc0ee8ccd119a33942b08565081e0e0c03e80b4919b315c46684a119c933360ee8d3f2e0e357c2508ccca9cb359cb608d52999b34fc05b8d5f2e163334a7285f7196e17bc225866f2e2214fcb805711993605f463454e58bee32dc2f7970b0896124c337867b0ac2159426d853f11ae0e0ca72970f8cde5c362f786f6ae1732dc02185ef0bee19ec33e856300a6433c41b80a3089a128426a8112999b34fc6af80b70ac21594b8583830a2217dc69f8cb70bde112c249866f0cf6333426d86f729c933362928cccae1701f4040946f19995c261048056a917010c33d85610aca020403f806b00f20564a458382ae0f34fcb65c0ed2d96357ab80c6f70a45522ea7a867b0cd20dec25481512916048ab65c40f01695b0e2b0856507865b2a0eec1dd1ac55a8634596a0ad63052c99452a58ac21594049840f254a52729c0c04f02125ac20eed6fb1a7e19ec33481dd196e12a46728e438a8234ee07a8a1f82b206e20eed6fb016e34fc2f7867b0bf215842b185670aca19a46759701219e0eec41b8e430706146c990816f25665c1c1a78351065e4e040ee82712d8a5b0c69d8a1eae0f17e433e830eae0302dc2f785f7089652f4b8057058a7e150c25457018cde19ec2b085650cd25c041c1970509c212a429f8524ae0b17dc2f384930a86056420d970381da06e2b80c67b0cd201f404083c528de12a2b7fd2e509c15bf60a891e2adf734fc2508d5ead930efcb6456f98cde19ec027805309c15bde0aa83c90a095bd62f386690db95bce078840901695b8e02696e2ade3039c0dc5381a5664e02b58c5670aca00f4b585123842a099489156ef904e1af2b76c0c5004a04aa63ac091238531c663a818d031e31c2b75c649221a372ab74c5630ace08540fb56e7ad52238263acca5033231d2b72c16113a95b8e01f85670aca02640818030adc308640fb56df8ac2159c33494fb05855b760b489d4ada72f444c04c3fada230fc6b34d3b9a1a5b4c69d56db9a123502b6cd6d919bd4d6e9ad83b9076e352a9add35b1ab132de2b08565196d34266a785851a115b6666b858519d15b5eb6b8d66a87b158c2b3943cadaf34342c28d48adab359c69f856b1a055b4e1298d18ada3158c2b085c4a7db2f445508981064a298a5e8d3ed17a20cb44ea53ed86460c8450e47e3a6361f8c9f656cf879a33ea466c8cd2d9b060c0bc8c8499f7088c8c64cf999f631641f58cf8ad331b4491b922e997f5a6435f4c73994631cc0c98cbe919b233464356cb880a0e0ab64c5630aca13241cf56c78a220e0a397c2a10e5d302e311862718155b166818d19048231b2b61cd031a560a8464f4c498432448a621c45f151d30fe2b18c3f0b6a169c6244c3f8ac2158c61f8c42ad83191468c56bf8ac2159ca7d400d801a4ea288bc109222d31f663e8d0aad7b0f2423b51a9845246a2914c48109f61a4c91456bb943628442d48a16a3631a6cad591b0ad73147437c56b7942e16b450d4171879205c25dfcbbf10895ad67d18fe104823782b59c6070e095abe7bd903d0a6240daa70c5e529c15ab66d881831e8157de01e80411f4257dc7ef56ab8b4a52bab3dc6130d0a16b4a0991faacf30e1c81651b98d0a46e2a80d039205e109c72754f787be452c8ec865523f552b61ef9160a81b3754795817d1d2520be350882ea5b718c4b3751b7a36e3dfa96bc3bf0792111a94ac51f23fd4a3e1958dcaa3d7085c0f944e5809e014c27250cb8ce6432a8bbc26310450f661ec850ca1ef12d4779505380a652b261bc34906962aea61ac28f25b530ae19a947e84b718bc12d4c13a81a30ba601c33128fd2fa630a832d0da110be1eb916123d610ba5dfc3df09452a2e062923925ad28160c78e3c927f4d341ae481586720a3487b87e905b209dc18c95008e0318243148279102a))))) (q (q (q (ReplayFast.packedGroup 6 0x31f463241bb828a13cc62487cb18ca325c01a818310e60192051c089028a34fc6af8cb70ac2158c2b28d4f28a6038405190cf077620dc210838309620f9462440a38112051469f8d5f196e514c0518c6b1a9e03849ad8d47009600d438787290012128402b8c9d09621cac9d4814d01f204b2051cd470096022469f8d5f196e353c0709453028a4d6c2508c9d006e1c82004cd3f1abe32dc9ad80890ac2159446680a3001206ec6ac8d4f18d6514c07084a1081e32741c180370776351c025872180ae1c3c395872927024e9c66741bb9a7e357c05180090112233465b935b0ac2159425081bb1a4a348c62e8c8f0a620384207803707060eec690804b00ae1c3c25a8729195e4e9c9c08cc0837734fc6af8cb7094221f40518009011223349ad81bb1abe34fc2508cb70112255c6a58c9918ce038495287210e1e346c39493a692af357c69f84a1196e02240d386bb12ae14c4a288c65081e4a949a2944f1a361d4463cc0fd28b5255e6af8d3f094232dc0448721060e03843a88511268a319243ec5610ac600dc64c86bb12ad06ee69f8d5f014600242b08563008a06ec35d894f0b4e256a0ddcc67037631ea390cd5f011234fc38780650e521f2ca6c8c9918ce4e9c9528cca814715842b381fd0146084410581db19e5028e0fe85630ace349c10181f71a150026390808901b234fc6af8cb726b6028c43e84a10012327243ec0891a7e060c2508c9c8147357c0448d3f014621f40c184a1191d21f669f8d5f196e028c390808901b200d4466935b190652ac69040a38e4202244668d3f1abe32dc9ad887d0146128464c40a38112036401a8d3f0ac2159435d83070146128487e804b192921f6390808901b200d44668d3f1abe32dc9ad8183190631e435d887d22d531e663c8d42990715842b283bb07061444a2247218112233469f8d5f196e4d6c2b18d4d28a65beca2887211a4a084463c8d43106e13549d28cb298f30844044818301b200d42b0856700961c3c394811d29a60a6c0ef8cfc8e43022469f8d5f196e514cb7d94510306353429780d9006a23349ad80430a62348c35d821118f231f46a0804b0e1e019439487cb0bde17dc39084f5196212c402791170896149263ec0891a7e158c41b84d5274a32c263cc089030634fc6af8cb71a9a036405285631a3631e46a090cf08865c2a63cc0fd0096516a4abc9570b4e252a62bcc590e263172624c3b508ca439c2794b0d8096012468348cd828a22460a18d248ea3038463c472b9ab251846a347198ac2158c5f985b517d919d64db82a7139111361908b0c8377103c9a24089811233ac69f8675089a19bc2f7867b18fe039c6b181bb0372110c0a584e10dee149a33acd5f0b9314fc6b145c1ad82359a226c49b092623342e08c8b089917062fb85e701ea50ca226c493093623342f785f70bce158c20d81dd0a8613ec41b844726de31fa0eec0ed143d06ee073866f01961ff429440a387765b1a044cd3f03ba02242268d3f014606ea2a6c30f02dd06ee2b18421219e15842e288db1a9e109c6a3410193360a9c4ce40a39a7e028c33d8cb70cd212a41e180f50842153423b40a39a7e5b0c2b18421219e02dc02181510376013c0808c9b014506ee69f85610aca0f0c1c183e52d8603d421081bb0e3a52c42e08c68837734fc24d85630842433c1e196c3008617246a28c690376355a2e4c3c301ea17062a2847683d71514b7e41bb81a200d40a880f5008a02dc2f785f907561704a7480bd195e1c4c8608ca7195206ec0f58cfb044a09bc65680850482095444841eb99521d4465c81eb04aa096463e45c182a203d42b0856703fa021402885c103b633ba2e0c1fd231911362b18421219e19bc33d85610aca337c2138ce119ce0f0c65b96c30706315c1f2803501a252c438e872b22aa113424d8ce307564b9465284e1096a53a409d89f903fa13d42d9918d19d1113633785ef0cf619a464384a90e42150465284c52e0102260ee8d3f0112170466f85c90ac215941dd83830ac620dc86780b70bde17dc22684d5194a19d42078ce48ceb0f942fb85e718ae106ca5884a10e3a58cc64345c999be158c867843519cd170669f85610bce158c2b285c1078632dc07a96c3070619d42e4955b2da227b44f585a71a8d19d62b0856507860e0c2b190cf08ce03d465b85c88b8302dc69f85ef0bee15842b1944b078e17048678837089a146c95985ca8b8317dc2f780b70896158469f944b078e158c2e580b70bde17e411182191a22341c13782551315084e38f80a88113077469f867501125b446a985610aca0f0c1c183e5189252c438e87190e561c949b882130b82320c63e8d0f1926347cb5f94d319ed320e33785ef06961bdc61f45c1989215842b283c307060f94a5887190e4a4dc407a8cb70cde17bc2e0834b187e1bf42a285c88b83084c2e08d1f18fb0d4c68745c1893631242b0856507860e0c1f294b10e3a034401a8385008631f488d85c098fb01140fe80bd1a6d084e62485610aca0f0c1c183e529621c643929371049a1c74395871b01a200d402280b70ac6159c12a8c8318fa07d410b821303fa349c68080bd29a6356424d8c9c990703d465b83850cf619a41d6820f0e1e320c08a84a9191715342e44c83ad86010c2b18567196a320c02780a3020207ec6454c839906126c2e0c3c32872) (ReplayFast.packedGroup 6 0x4794020907f12a61a1c03a80770b9e25944b38c8f007e010474e8fa5278e20e43ec89131925321e039803f008601dc643464f91fe01d403b8c8d10fa173c4b28c8f0c9e0a6c4b2807300ea23e417b82e51fe9193e03a8077191a21f42e78c9511fe25944a986870c120f946478071007a2384649882d230e1f9cb108c2b128a11e422f8dd3115a09043274c9591fe32544b24c8d991a23fc4b289670d0a323c8fd88390fb2324c64ac6a511f1324e470869b007e010c35e86bf09ce0b84255867f2dcd323647f896512ce1a1464791fb10721f646464c8f80e601c4020804300ea01dc2d285b526ca2552646c8ff12ca537447c4c8b88f2117c81d4c87894e4f542564c85807a01046d64c83839e36aa63fc4e90d464f2263dc073007e010c03b866718f5255e37a91da925716949b248ff8032005c0b688ff125647e401f804300e614bc03b8505094e01c40dc86cd008214641f2907f12ae0064039812d007a00fc0d68d831b3a14bc00e807702c23be47808f05033e14946f2842128d23bf463ec4b528ed255e43d887710e21a1430685b5225923fe47f933b0032005c0b648ff92ae23fc451892b12ae0c1c342964911d924ae495895718fa250a4abc03f00861ff48ff86670ce231a429d84aa925701cc038803f007a006403b852f037231f44418961035a24ac282812d126a13a47378da11eaa3ad40be819f1e02255c707492b910606b403980710a5e06e400c801700ee479c495816d08ee116c0b08efe98fb01cc01f804300ee1a4c3fe8c7b8ce21ad428284aa98f345c42f096a498eb184c9104c6f83323ae2635c67f095931a601f804318cf199c33884ac98cb08bc00c801702da0c5a631cef91c163aba268c16909a21422630c0a702c6365a62ecd751cd205e472e4c5b82863a0a62cc2451125315e480887d120d314e477887d11ed313e3068615114d264647b88df05ca25824abc01921c91d5698d831b0ea924de053888892270a8435f48cd807e010c27d84a690fb1a44b20487380a201342ff85f304e91fd6074904e8f3b0eecb1a475180f601fca1f80ae8e8f123424e86808e575a0450c472193621a6c4ce82890d061a5c34989cd13a2274c17295ff12dd1c46388869713991c46333871113aa1ff44c391d7138e27442b486350b6a45fc28e89c90d461fd438cc7cd0fbd1c464e8869b133a1a0c34b8693139a274c2da86250c1a1a7c8a9884921b62f248c38990881f05641c5c54903710e26002836f0cf619a425541bb8cde19ec27083bd287104760a881b880270364069811d28ae313c0098c530376063462a41bba9c631a2009c0d9023a004ca2b80cf18d6034c627912318b606ec63185850716013488b8388871700142b08563008225242b58c588713036408e8c55023a03640c88c60823b034c08e8c7e837710e42b185652735047663a8012819f0f2c67d408986c20e22009c0df1a3100260fe820f04160022002cd3f000a124c6af400d81b24e9c99a872a800b5b4400240098ac2159c0ed8cf0800b00140fe80090ac2159c0ed943d19dd001669f8d5f0942001464c808928ba0024006838b1a7e357c65b8d4b01c24d6c3ce8ccb00264a946334013800a022469f8d5f196e4d6ca2e8c991a960384004800d071600dc3878729274a4ea465980f92465003600680891a7e357c65b80051a96038400482e126b615842b18565219e0eec2108383094214441f2840f28ba32642328c670e42060c3db88730e21003669f8d5f196e02240d38e1a800b34fc6af8cb70112033c04480050a62002469f8d5f196e4d6c0dd838b028a15842b28719006e1c3c032871b0e521e84006838300fa21f43ce8d1b00264dd463240139a82060c9d493a5023a004c658829b071a4ec4b6d400d9a7e357c65b80890a620f942078c650306003405547198112001469f8d5f196e1284a2840a38e1e1c6c3954005801234fc6af8cb726b606ec1c580a30112051417085610aca00141f2838309421c643a3872100ae12c43a8941928991d461c5814505c21c8402b80810f3a12c466888db0306318c25a932918a51d1e6af8d3f196e4d6c00481bb0aca158400283e509421c641c1808100fa0e2c0448145254a4d1405880250e8e00dc3ce8057198e12c425a812d19451d1e642818f18dd1c6669f8cb701121d449a29456800b34fc6af8cb70112033c6af8d3f196e4d6c00480a3037600141c58089028a0b8438c87470e4231b4387871b0e5623342508c94919b32dc2508421192e3214213864518de32343c6c0e9240d1d1e69f8cb70942103c64b8c95084e4d1463747199abe34fc65b935b0012028c0dd838b0112051401b87110e8e1e34636840f21fa16b438c478d8112060c0d9472b82f2524a390c037007200d462b8c50871750f458640058112051469f8cb70ac21c84395887d08ca1edc8aa84f91a921e349c38005071616a449b8511122521f62588089028a34fc65b8d41009612d4658814d265233243ce84a1192d1e760bb8c788e5734fc65b8089019f033c3a8945701225272390c14509e61f0c3cc872101c2037c3a88d411a260e3c8918d088e4313cc3e48c490f3a35020ddcd3f1abe32dc04485610ac6159486783bb106e10841c184b109420f9420785110e42515c0dd47219abe34fc2b0856507760e0c20784a1196e02246a6853128a2)) (q (ReplayFast.packedGroup 6 0x1a6c1f3803f0086129c46684e70d06183c46c907b1151183e34b93590c1e2452341c833209a5764312911312650f9e1f388070d064f1a403c3e70c4a59cc40348a1865a1b52403c92d23f61a1449943e79066413441d87e70c0e1894020804307ce4d9434b85a5125a192447482792baa22821f3c807106641341f3892d182523a631280012ce622da1f3c833209a20ec3f391870c0e1894000869b115e234446c85b50ada4cbc324864707ce0944adc480798ca1a5c4038833209a20e43ec800107c622eca8788be900f1894b39875f18ca1a5c335866710761fcc47584fb11d24a0c28d84db070a23cc477880711e131964968833209a304e31280012ce622dc1f188ea9323000434f88be928700fc020869b065e423249dc32f113524e68a987618ec24f1a41ac625069220d248bc541082d244e455887d114d239e02080430c36160244fc6250c911d9e0238c908e9305e40bb8d808e231a2c8fd464f82e6058c78642d5864221ea000c89f0ece00043a48697122e25440e7869b05aa220c0538073007a010403a82f7132236a2000c7670d2e1a6c44f891705aa000401e804111ce0cdc32787111202320c463464f8ece1a6c44f82d500e601c403a80770c9e304c42e464f8c9e239c44f87670d360b5430b8683122620cc84e95d0922741ec3688323118d239e3b3866d18c91f7613890d104d51d9e48b88e712261f7446f8689122e244c47387dd11be0004496893508fa193c3b3869f00e601d447b899105ee537414488271a5220623eec7dd0c9d244e3b388e705aa244c3274767800224b44738041008616949b287670c9e49f42da892e8ecf010c02085a526ca245c3b388e6925b00fc021848109f612aa44fc91705aa00043278041008601d403b892d26ca173445586250ebe59cc44f9283114124b645382d507aa245c32788e70c4a1c0c4969603126924b601f80430c9e0b54473891726b2139c2da8687090212ac34d95d9179241444c84917800201d403b887d0b9e193c47382d5007e144c914887d07aa18944868703125d24362da904691cf0b54000864f007e010c473851312c221ec22a8933090213ec255868323f620cc89e951c91cf0004466893305aa193c22ac6252ce50b56000803f007a0104021807500ee0b5448c907f0a2211544a642d58002193c020804300ea01dc16a860f122a21f49b2891b0b9a181c93e8705121e4a0c48647ed8d3e00fc02184a7119a139c48796670d79183e01f803d00660074020804300ea01dc83f8511094e105c46684530a82119c2e7839b1bc25a2c8248e9b204e40bc09e80d90b7e522216ac001007e00f4020804300ea01dc2b482d50a22115625384170a82173c8c0904885ab1a1c2ae864f0d3e02b427384fb05aa20949e442d5921e193c82687b908fa43a437687ed05aa239a056c687007e010c2538513123649f430686cf121e1c1441d8481121a1fcc25592830a36199c48b969309b5000622a860f0002239c32782a711f64b4c46482e5015a1a1cb46492985ca0a241524925808e484a476c5cf08f2228e01e80431bc640a41f5903a8fbb23dc15392d3120d183e05684550c9e183c3ee84e726b11f76343864f007e010c3ee8925114647ec93e8833125a413424084ab0cce24a449d912b2b7e23b2494c07300320e6492948a38c9e00fc02183d512861a4c2558481125a189438147dd807e010c1ea86310ebe1c0c4a1892d0d263cf23ded06b21064b6a3a4c69b0d26237a307c64f015a115430786250b6a117c9df95d888ab02b4000864f060e24643a489610d16441441d8833230e44f482688a90fba115449491f121264594499815d12b24c7c47985a50f7a4c6c481958511b11f763278001015a0c1c3a489611232441441e8707106644f4345860f2126194497c81910a6d1d2600089190c9e0c1c34983d50c4a117c3818933090246243ee87db07be41348ec823d8cb6454a056c0ad0002193c038803d0082010c03b8749060e253448c86970b02180c23c823d11511d263278749127221f44a187698d0a321c45147498c9e02b400080710082010c03b874910fa1a5c2c0860308f21da448d889d0d0a321e978894990664134aec4769807a01040218769047b189422f8dd51f36407c6a8864707d208f487c49138d3e00fc0218685258e20e441987d9227a1af427384ab08f647623b4c8ab258e189422f94128e9302b4000891500e201d403b85cf191502b6000864f00e601c4020804300ea01dc2d29365122a24e44a6847908be23bc153890125a6234417b82e51fd1000632791e5008241fc00080ad0e921d9e2da89508e93193c00080ad008241fc3a485b50c9e249c62787048e9302b42d2804120fe49f42da892f263e09fe2d68948815b16948f2804120fe25344b0868b015a169c4ac931f21be24ca056d1e512c2010483f894d24ba24a2000c07500ee010483f85cf0c9e00fc01e8de31d3a00044a686050c4a47944b0887b02fa41f2000c04100ea01dc83f85cf00823e9401f8e9d007a378c8f28001015a321c34d8991122502b601f8e9d007a378c0398071110641240c1946f1efd000632786250d3e0f9412686850c0e23fc9e3910f1072090406d820704fe1f643b487670d7e1d2438d80010159244e039807505ee3fd247fc68505460a8465f464f91fe193c4908c9512ca) (ReplayFast.packedGroup 6 0xcc4708071002e006c03a91d70192232c16a81f511aa02ec46281e71c451bae00088af0066238400d807500ee1acc0fa88d511b217348da88c485ab000400d801d00ee0b52307d23729b90fa60198001118616942d495611179019e30783e900ce1a6cad58683a61619cc8e640678d06236443e88d123ca019c46446838c1e01cc020807505361a0c3758f9505420bdc7f246eb85361baa341c29b0c1e01cc01f80750d063a223a9cfcf1b7a09147c3460f866a183a12dc22d04b509fe2da827e8c9f1a3c981460f86320fa42c5807300e200f400c801700ea01dc8f281730c1e2174463889318c22322307c01907d2162c00b817323ca183c32786cd007a010462b88fb1136073c05381611b19193e43e828b0e221d4c32789148ea71c44145804102c6193c44e81cf1e191c46000822d0456223a327c1632caa0c12307c3e923ca162c43e800110a621dc43d886710c21574347828b0c1e21c48f3915110d9183e351881687d300cc1f491e512410fa601983e911c221f44a9803d008222b40e789371b61019e1f2806710fa01c403a80770b6a23b21f4c03312ca019c43e895300e201d403b93eb0b9e11e449085b511450f9e0f385d280cf21f40338877000222ec019807500e601c403b8955007a479448a851318d2475c14288a7124e11cc13c80a708ae36e2033c87d000201cc038807500ee019c45f88550b9e0f9c8f288b487cf00042da803d0a263774053888e80cf019c2ae86050c5221ec8f2947f12320c641ea93fd1151019e01983e723ca019ca3f8c2b0b6a0c6447091a911590f9e2da947f18560c6442c91a910a1019e03a807710fa173c0008071050a019c44e85130b6a09e47ee40678032005c2c5817300ea01dc43e85cf00ce226c0b185b50a263cca033c58b000201c400b801b003a01dc0538693072224b42898c69185617948eb86fd01920e6c9288c85039e019a16ac6370d6649fc28e839b24a100ce01988a907ce0b5430788df07d2193c0e787110ea5237e13c88928c1f0fa416a8071000201d4142803d0082237c4498f871b7a09147e783310c1e232428b95f691bf01c40008075050a0fa401f804111be3e1c73f82a31f9e0cc48cf8fd291bf0f9c1f482d50c9e01c40008075050a01048c9464f80e2000403a828510fa00fc01e8041114e234413c8f871cfe36f448782a11f9e3f241a7887703063d1a019c2d507d221f41f3800100e601c401e804100ea00cc17b828511be0cc432788a711a209e41728fc51f0609146db464f87ce1a1c32782792a12224a327c3e7068e545a019c64f07d200cc1f3863305aa1a7c03a807710fa173c19888e900e2000414288ef18a5243e01f803d048a0a8c6b948ef807a010434386050b6a3e14a008dbb1f9a0a7462c48e987ce09e444b464f80ea01dc1f4887d0b9e1a7c16a83e7006600fc02088e904f2244c44d88930d0e16d41a0864f2a320a7414f8e7891d30b541f38033000201c403a828511d2244cb48889a91d301d403b83e910fa173c1f3803311d2315c46883412b8d23a602085b52a2e3e141a081cf118d0b561f483e70c6600cc01f8041066a250c16082e105aa1a7c46f8c53112e1a1c30285b504f2500246fc3e700660d1c153889b2b9a315a16ac94307ce18cc45488f312060b54af643e991be0fa40008071008201d41428f8691bf00cc46683e687d300cc1f383e9119b09e4455480782fa3c3a1f4c03307ce18cc01f803d0082010c4b0869f119a39fc6de8807115608a412283e911be1a2415081cf280224ac4a843e987d20f9a466c071000201d414248078066182c45547ed8082010cac7857f0c0654a23b4c69b21191d4e0208f9506621d4c198803d008236c401f8e7b0032005c0be81731e191d4e1f388612b9e21ea388c03d00821bfa375c07300ea1a0e37582f70d051bae01f8041053a0a7c73d4683807e01047c782a31d09193e145936a8c1f0f9c114863310b2231caab834122f21d4a1f4c6330066250c47b9191120d0f9e1f383e9000200cc4608625111e193c199860e8c9f00041f3888f0c4a0fa434d803f00824234307c8b12bda22ca1f4c69b000200fc0208319211a22c445982a7117d0f9e00088af0066230443e88bb07ce073c44743e7800200cc460888f000200f402083e720ca22d46d5885287cf000403980710032005c020807500ee0cc4459864f10a902b602080432ae900ce0568033106641344c89152815b00cc419904d07c600cc419904d2bb223ca019c033278e441434280ac84a32eb49e340ad8082246483f894c806700cc3038071007a010403b83e508f202b422f8f9b1baa094441d92c70daa0914454425180e201dc01983e508f200f4056845f1baa010c80f83e900823e6c6a8862507ce181c00087e7101e191c32685a50ad64d944a688bb04a24cba1f3c45f0c0e00040208043109221143f3914b0c8e193438885a526ca22ec13c88a6815b00cc37386eb0ed200ce01f803d00660074020804300ea01dc1f380ad125a183c253868320fe105c2e7845308ce1504b45839b20923e8c6f08e9b204e04f4817820b01b25222341c03f0086183c25384e707ce189402089190d0a1fb49ac85a526ca2452307c0ad125a0f9c30386250a22219c487907d0d5245640b1832b11f6250c46440ad87ce1a5c3078511092a246405689148c1f))) (q (q (ReplayFast.packedGroup 6 0x20c4430841b0dda0134029885d10da424c28583d5123a1b8e19886e290db01340358069009e057443681b91c2121c677781991c9521b6026804f031a214e0c78df28de3063477746ed809a014c42e86f107aa1c44482869f10a61bb48288b8312111c460b4931522e11bc647e81692b4e4c5496c87108047106c418886112220134029802310e6537a011c0010042007c01188b90de224f431c95408de30d2c304862507aa157c3788849101e08a44524867abb246842b6441b9062014c02683db10ba106c034801f015d21864a3806b00d2013402781b9234622340d68e1090bb17942f5844a90b3199c33584e090ab368c7b683eb1ec5214e1a4834311c911660a281430d8102e61e98459017210aa428c197032a37d2418c06b00d206e4294804d009e206e72790ef1de51cde233920508921cdc9c948178212504491c47f1888a110430042c78d360b1a3f6c4c525751fa60a6812b025e135c0864759a14e1114a6447118686196c33193190dd91bae0008bb68d87235c28240a3806a028a327cdc11bc61aec6ec437586c20e9c1ba45cb806a0344386457d81b203846ea447b8d960a3ca0543e980fa01ec2e642d58d46189c1c385ad050f161c3f8842884ff190491e42478c4e1f9c3d8845724f107d61e98627085101de10083b5028e038c02b407584ae09547de40739c4e387c1298e3a80e312140b6406788be476c89e87db20e9010e305822904f2091a020c28905ca193a01fce890306371a01ec029005a05ca019c69b05260b2200ec45f08ae2eaa00dc33321190066117826c802f00ec1f583af24990006019801d007e0004033890a8003005c01f82872d521a6cad5834d00ea000400d81f300e215a400e803d008201dc3e685cb00320a34459890312761f7c2d481e71b6a3e041208faa803301c400b88f3007e0a1cb54869b2b561f3447882e106320064345860d2d3100fe00c80710d160004039803f11625a5c44b403f807e00640fa8323008507d6021803f03ea0062039c03f003201c4345860d000222fc479822d067239ac19188a8808700fc0388019233220cc84e804310721f6403982e100ea000400d81f30d161fa435283e90d7d010e00088bf0fd223ca01fc03f00324414038403f802e007447189030d4a00044598033121601cc1708075003607cc00c80710d16157434d803f008620ec41c87f30fb2206ca8a847b0fbe55842d286c309ce12aa039c017003201c4345801d000200fc02082c100e622cc4819697127501ce00b8041007e0b0418c801900e21c440398017008200fc160831900ea000400d81f3003201c43458569006601dc13f88c3116222fc2e795612332579445e427f803a00048cf801900e21a2c19c969711e501ce98482fe80e300740388903003a000403888b30086005c480889b008209e4314869b0afe169400c8685221d01c616a8019002e1a6c03888a711ce225c44e88a900e607d6192885080e71fa48b9905680e307d400c832305aa000400d807503e615f440580170d3600cc039807100ea01dc31482790c921fb42d28955129a558413f457d803241cc8a587e90da21a14479439b8a3e0e6a16ac0170002010402188bb0d32180c447871100320c8c00088b122f6006419186d483eb006400b80410086180c34c8c4e80cf0a3447c401d9286005a00cc0171286019c00c891b00022304483822d11ee00743f487850eae22ac375955711050076033890711560c844414019802e1a6c473806700022304466806712a201d403b85cf00ce000446086290066259c00b801b00ea250c48381f311ee08b419c95612336257200bc01d05aa019c000803f00821f3440b81f50032005c46088bd0c0e22fc3508e9d11fe3e920fac041008615fca85857c802f205c00d8075000200743e681f50eb2005a40bc01d0f9a01d403b85cc8eb3405c12c8fc2803300743e6827f12b2169c4a64017802e01c40008019019238fc00d8075000200743e681f5002e01c400c80c905aa00fc0208e211c32379c12982a3054238a471b834d1c6102b62ff8418803b0b5400e88390fb2019c01989670d1a23e44b282e50d4a323c35f401d8066019c4b382d50d1a4a3c44440198066006416a8759003a251445680670066259c3038001118618a483d95071076254c3f3864d0c92117c2d280ad12411d660198001118609e4456401d80ce00cc00c89670002230c16a807300e200f4021807500ee0074490846707b61064456861b065208a483d875912a9007600c8033000201c401e8075050a22b4ad888888033000400e8019117d007600c801d04f222a200cc01d00321bae0338001119a230200cc2d5003a000403980190dd6479c447812d116e0ca483d88390eda0b54344800100e600f403a82f711620a241728127054a09046c246eb802e000403880c5003a09e416a800100e6006c03a81f305ee225c17283451c5a09547d8401d8c7a50ac63d863d002e000403880c523ce0b54375868d0082010c00e8933116e23ac3149255221e24ac497401d80ea000400d81f305aa1a3423e801d00ee181c9e3883b10661f9c89e850707a21764887864d0b4a114ca43844a8dd7019c00088c100e60064a478521126a04b447b83452c8d0b5616a86eb006623844188017000201c406288cf115e01dc23b94b711950b563758001115e) (ReplayFast.packedGroup 6 0x5dc7be4b4b8f4e0f7c38387b895f341bc2f68312956b425ca7948b18c4a22c2551c1c503bd05ce9bf868124f605ca54dc22b21d92a5e074835a92273a347fb8dcd0312244a54ac29702d9296e236846b0109244e7468ff71f2e244c52d4a93a24e3a32548d3a320712a1e22b8ae094fb276c22b89e894f30a348424a75868e261a4b3c34312cd29a61a48a3e94b70a8c4b54a4b86360c844d7833d133515ae122856b019928e60fb82748c5718ac35393cb0dd128ae03e80830509264e6e286ff1fc1007600e8b9d08b62e624c8c16112dd25e67878f2b0c8a3cea410c3211041259e5c3833b178525961a4834b154525864b08bc3170e0ce457c496192c22b1c1a38b5692c30d0419e8ab492bb0cfc1a58b5e92b32b441a48aac92ab36cc0f0828104d90b6635582d891df23bc422491b82c6246a4a9d479003e5262410c22b0c2e20824a8c7d323b5251e5aa8289162d24f628383d50a1205844e248efa0e60f7c0b194f90a121784477491d90961c1c84848259f223f8c1508e868ba30d0c0b485d08f730f54304845f123a142a362c29103b5033652580cd152e2a4c1538a5b0d8a2a54198869320ca41bc53485ed07aa5764189884502ba50b2362ca4b019a2a5c1538a5b0d561a1486f9067212629f40ae8c35147225e4968832b107221043ec91652b825374548958b14e9093689b8ee2819b093435a80cd0ffa28aa126ca7d12a20934543851f128d093652586b1019a28ac3fe86b315262a4427492c30f7e1ee43f988250b5a17142c49017059e1b12066ca4b068a25440668a750a3e479c5258a7d024e24f47ae934d1dc503363e68a911496079c1a2824d084202ec7df8e41019a032c013807b03e525465258a9323fe28ac93f8a9103ce17142d695e11f861fcc95a81fb218a20b40e494dd14724bbc1618a5b0632450a4a6c20d22d5251e53a916114961f441ca8a930d4611f409384bb070e1f345484945863251fa4a1c53722321b5249eca87035a25e22c3c1e3225112ce35191010fb24c3c2c384b30d79025660180949277040c0b64095a6724c4404a858b1662162c04a8b4707aa1fac4d7487387aa1fae22f86f48f2f1a1c3cb87d90ade1afc0e582e10585025619886df01291bd60b081ad0dea142a380cc4314e11a3e17286a50d81025634780950b162844193860b0b160cc4a3f9065185a2fc422f83d5014e1c04abf8b010f46452489e911c812b1fac347829b0b160cc40e79065279e2fec50d9435012a077c6d547eb8b162e3c347858b066218446018b95170e41945b589c307aa029c2da845f26361fac1f8468f8b162a7c3478c03151d1a3e2c58a530b162a5c198868f02ba543c41383df20ca417c538468f8b160cc48a493b3145e0b94347855d0b6a543c4399555105a11f454d87e7150a56a4ab28a788e0308a43804937aa76026413a493581024a6a499cd8107d63a4a3d9c60908be1eca497d627095124b615b81d88e5f03f4397492b81f6517a493c03501b64572490c0e728cd1e060b1828b063a53e43c09568923b14dc0bc957e9003157c1c388008e4752541f58722923749b448848bb865e22ea48cc2112d1d24561ab821b0585244e6e682451f2d0c0633183009223212ca79490f87aa264c8fd475584f21d52485c6930955242613c954286db048c01581d8805f00bc467836c920f181c9a895d482e3182c0b843ef806a00ec1f749058c56444a481c3c308e524063d881f491ff0a5c1f048fd81de0a1247dd16111f31f4c3d3801691ef0e1c0fa48f3a57e537a478c28925bd0fd619283f487df117c1f748ef8cc60c12124c0350076184c9984171806a00e41244001800205c2476c001222d23ae000905291d30004a7a48e78002422a472c0012235238e000928691c300049b348df800246ba46cc00124052356000912091a300045a543e180020f821eec00107b9233e000912e919b000486048cb800242e2018c00100610216000808491931b2c0b748c792e622944bd48c59b8e09047ca48c38cf6588c0024873a9ba21cc41248c18d9256ba45fd1d1033e065c75e48bd8c1255e2361c1590d8502f602580bc91770a3c8d846ad863e1ab245cc67f219522de19f90a8916b1a14b4b48b38c0a558a458c6a9188122be347965c911b1ac444648878bfa221a0fac45703e922b636592928eab08ac3aa48ab8c2a3332454c14b0371229e0a5946e914b18b4a4848a38d0a47ba154c31b055121b6343886c801704d40054089874e022200dc69b00351fd613287f4913b1ad4b5c43d988fe0f6244dc69b2531225e34d929085871a6c16142c98d360b22162c69b0589224e34d923a911f17ccafe488d88fa489a444c6a924d1221e2f692468cbb1a2432e4883868654823bac6af0ee921fe34d952490fb1adc980476f8d1e1dba43dc68728090aa634782a890e71a249fa486d8d3e546a435c6892a11000e09d8002822f00eca4440178c1255c2008c001079a088c890400b81f6045a003c3eb00161c7405580070022005a430c10321c920c67be9015032e393a376c32d065226ba371d0af1091106e30e90c28047013402988310892008c29343f582be0fd2011c023083620c4430804d00a62174376886d0faa20f4371887310d521de7778e4b03263dea435c88710d64b1c43f487380d601a4026804f035a06e48d18e1090db)) (q (ReplayFast.packedGroup 6 0x117c22d89d691a7511c46943a1877e0e826e9c1ad1a6d37160aa81069b7f070c0ef40c78c0a36fa04ec56300f6086406380cb0c7602726dfc68728124f22605c625181536ee22d8b709b733b3c7f182d71f5d1596245856507052d262d685b51691332e66583069b6f1a4c256472f8e5e3c1a61ec13f28b529be303860b14dd2ef65de954f187936d60258049008a38726bbc08303c135c61e6915a9a9f00dc01d80351aed2c9e6a78d708e3f1c7c72981391ccd2c8e593845b164501fe1e685cf299e01fc61d4d159a2a39326d8c36f000a0d9c937439f873e29726a7c0df1a9d35c66a780e301b6367a01cc037007200d46b84daf832a3a326d6c2d1054228c22dbce150b6e3aea61dc3bf23bd16de0cf8f5a8b5f16dc2de85af187535f66be820904223e7a461c669118536ae16882d71f6536a616882d71e8523164628d4698d719b46354d758b8a35d42d88f4c840308341008f428acb15948c74da3945632342824da18b9a171410f95909b3b03841db916a9b0b00ec0708d849b07011c6c14d3f81be34fa692cd251a7d04de09e81369a4b038c6924d9b9cda125c7b64d999546077c2b386809b1b08241088f849b0b0ebc8b545cb8b961c949b84d83809601247634d7d9f16082c7f74d758412084479f4d7380a2085404241939e8e38ac0c98ecc9adf3d1c0c68ecc917f22fc7208f5d03263b8a0a0c13f02823faa6b5c0dd01a2391a6b4c03728a9316e64a8c5a9abb03740708da68afb15f406e8da69a6f34dc1834d418ffa1be437b85e50eb1318e0708d408e470ebc391471f827e04f409a8eac8b731cb438f949e8b6316fc2dc85b11875314e0268c52918b23146318197032a37aa6acc33b157d355e6ab903b075a40aa6abc3b7075240c26aac21b04420b026a8d1c503b5353e6a780d901c236e26a7cd9901ba3d126a6cd4d1a9e037406b8d689a9f367c0688e0c9a9b036407080d31ad5233e46784ad022633226a3cf091a8b385c0cc8ebc9a87391c0c98ee8826f050c09b8e549a83034c7234d3fa6ba38247124d378b5a56ea694c6b12141349e1e6850495af181c34296ea94cf29245478a5914ce0f54b0f4ad3a3321a2c9af426f9e563dc40c68ee8813b08c404e826e950f2b4c5438ad69a4b03547064405880a520a1ddc05307760212691c1931d4534862da85a71531347e07d81289a373bd40c98e509a2b064c7784d1381e211e2688c4d50261343e1df84c91a17053c2824d0980764932498c4b51261341e1a982c329f6009ca4c491585e6245267fc5fb0bd21b1c28c8493257133f61d7916c99ef1b242934cf3875e0d8439144198bce17dc20c4cf1809201147034ce999d233c410782011f6933c66748fa7040a3f1a674c203042208347d54ce79f6e08047e44ce5853e0a8c7c44ce1aa9202bc30d947c99bf1cac4e94cd991d60f3493942f184120bc266bc26519ab08540f94ccf89d24b0a666c34b2d29204662e81871021332e22f845b17ad331e35b84e0996753ccaec8c3685b30b9416c42e985d20b6c09d86c091ff488c456943511fd1f8e2da87e298df05fc0c08d6e98bb366c62e4c639d423be40c98dfa918b23140ce8191033637b2462cc63031e06346f7486590ca31bc0c68df490cb3c146378e12900f08041068ec08ea740dc6ef83eb2049109e71584271fad1bfe104820d1f0d001e1d78006857b1d4c37f88c4856b201c6de42b1851e0ad44e589d10562274c657867327d61d8c985896f138a2734301961913aa1ff44c3862904f208a405442b5851e0ac461589d285630a3c65989d5136232bc8a0884522960ac44e292c713a10ac61478cc7139a19fc1488caf136232cc4ea91410c0e21243f38865052619f433986790cda0f748e2861b20fe0e042d282b1056a0af410f9625113e12ac2298277083252941af4cc986ee00c2663c28f195e26c465989d50d56183434592f8996732cc4c3828f136232bc1488cc70c6e1f7c0fd92c8998f19cc37b4cc183ce228a65fd14b278d32e622d862707ae10a487d93c6996b1f342e2402f805e00c2657ccaf196a0d0c65bc33b138532d66578cb1196719cc3fe4cb1867e0cec4c24caf851e19cc4d883450692261c3fe89d4855f0abc85e4cad8a3e523a4a0c323045618544a082fe994f1ac4652c47d2589328e2d69424923b247496d471187aa1c4264ec6090fce1e9c1f696370c8d1bae0ab80f50dd5326e34d95ac8e9744541f141d5890213f425541d382064d1a054c45f07aa193440583df2c624162000c04d0001016e005872d0e3e1d2c0ea81d300b6003c0544c998386076264bc66d0cfe129264ac141028a051c73342718be217ec225409f8132027c1384c93806e4df2648c0e728d2110ca9c4c8f87060f9400645758aea4312637c18f18dd323603f95f8918f231c4ba478184560a2c0b183050f0e1f543c04c8b9eae3a2c0bb8f1e990f07240fb4125824a38440c681931c01321677982d11fe5320e041847898f71aac35386a916ed31a62988f2a98cb117cb384c618d5625b21a0c33906822daa62cc27904b5315e6208f3898a703a40424c4f9cea39940c68e58988705f43b34c4182d205844e54c2d9e9e3fac2988fe8982735f46df82a11b5d2ede07380e906b9190e1ed863908950fc63e987d70f4e1d5c8ba83f12aae190caac4bad80a208640424b5f9d36) (q (ReplayFast.packedGroup 6 0x123408b889702dd213e85a8f52822f01fc7c9850280ff045c9de8503022e024c03f853b04e602ba03fc503109e045c46188871c9a1acc03f934687373264300407f879a1b24016937f0d2e01fc1cd8e60910f140ca968116909f140c08b884f0a7609cc8df484f909e150428181170126470c70e484f822e140ca9f884f0a061d146f883c51c6e22fa427c50304e64dd408bc8871cd6140c734809929c6221c1f28745109e14ec292816f2a1a09cc5de8e5d0c7a110c8e28493018a564c05692ad03b607dc136834d026e045c6a188d3202e065477a4d439ba6398c6f141179aea3dc47b48f671aba045a427c5031cd2350c28f816f2a1a213a6a1c5031cd2538c4438417238a51941e28e370e8a2ef4282815b2a1a076c6a14e6b8f9a3932734c5031cba1d1445f4d1b9a363dfa733cde31efe398e0c18e9c9cc30f34a674887910e05bc2814e5f9c42060c6d14e5d8a861b0a443c8870a86147c28187452a1a213c45f4e318f9a0f348848e289afb3b340ca8fd2909f1f34903878d243e01ec31f822f109d221e5de8e310a4a35f40ad94a3065e162c28c88869afb140c71886c3177a1d142c587cd2b8a0d649b686670ce20cbc28c84ad2a1a20dc0ec8d439afa377c7bd8eef1d32355c9d24c738a3231ca0c9c8eb1a36064c3228d429bff0a540184d91a9ae0d726a1cd431ee1362e7b88dd503063a4a639cf7b1bbe40dc6c58e988a0737fc6c8853b0a82150c28f85031cba4dbc6394e5da8762312726c3cd0b9a087ca594d919bfe147c2a18d9126de39326c8c5031bfe150429d851f0a86105c93583c506ee0e046c894cf18aa323e4698de31efe3a746478f3a9cb705dc0c28f189c1b04d409f8ed49adf0f6ca6f407591d625e403a81771add33f67068fac84033d9c6d38f471e12080467e4e55adee31ce24d841698e331c46394e1fa3ca0cda6f3cc4f1bce4652708c17d02fe371a6ffd2bb0d86349a6f8d54718ce1bda6cace63031236526f3cc4f02ee34fe0c18d96801b378c74e8f7f001a3cea692cef51d9a19147744d238c8a405a5f3cd3f1a4917ce2f985e501ea03b45f34cc985ae0b4c7f34c3b9dc63b2c1678ed497cf332495c472f9bce1cbc0c78d228e5f37fc0c68df08a071cbc281853b1c2230ec28c86df257601fc3e688d317cd30ee70885030a7609cc24b872f1875384670885038e5e38542a185030a020d6c95d83591c3e231271dc9e308ae27c270ac6c31c2921c64388f349c333dec802817b1e6930ee05a881092ab23ac4bc818d04de31743228ef48e5f30ec28085430a3e1cbca1d895502aa38644624e079cb63cca693ce3b1e123af40cd8f5c98771cbc0aa850511ae498c61d8d2704e650ec24b849b12aa38c436495c50ce619bc37985251c0e39549248be71cba234a5f3cbe71eb63aec0cd8f089cbb05847848dd317cd396e0bc8ddc9cab231471f861f066e0afc9b249559c6225542a1853b1c3a0f347144e53893a1d1a710cdbd1bc619146ea49559c621cbc0aa8d27092e3872397c6c90e5e14ec1398e2112aa1b6c292863d1ca638fc33795c49ca738841a88e4da576231271dce3b1e4a06547554e3b83224962713cc9b24e13886397853b177a2554710833529460d72710c72f1c2314ec46b8e369b47389c73f49558e5e14ec28c472f8e5e1404281851f1c424aec70c8e2106a22312397ce2106a238c45de95491c221a4c924852525761b7498e863d0bda368c3fe834d0d2a1acc6338955106e21743fa8c5511a61cba708ce211c7609cc1a888c30d92149431e8e111c7f11048bb4e3b9b46187c99d87fd069a0cdc3398c670aee0b1a71bc543271d38c61e485411c5b24d42824e298f9a48b41ae4e279d3a19147494e25831e3902710ce210a86150428087cd06ba48b470e4e2184e6383c3e6936d1c39387e1108c529c3b40dc7ef8645208d38666298281214d385695d86f09c234aec0924e0f879211e2403cd4f031a201c72c8d8919fa3b92706c0491a9e36f47ea8fc91cfe3c3c1018cfc9c1729f481b46f18de23dea6f3ceb31c1a066477f4d6f9cfe191474e44d188fa134262ecd6f1e1d1bc63788f3490a73dc474981771e55049662e812510a6384262acc551ef536a674c8f7b02ee3cd203ac97911d605dc749407380ea01cc6f38fd091d742dc7a34887977a09cc28288eb078a31ac1879223110d1cbe5f38da90e5d382694293b49c0f4ccc44383169bf7225c6e248cf8c461f7a184c309046a08cc4674be797ce3c8c0c68ee09be70f6c9054defa2e64f326f6c5a712f502b62f680ac9bd70a3cb304d9f91a616da643d0b3190e0b1a6cdcbbd2945345668a8e629b2349ac1c092609a2b060c6ca45b79a2a16da6bccd9b1b2235e40bc8e5e9b2305dc0c18d909b373bfc6cf817d1b351b1636282c49993124c9c9402f87ba332401746c58d8a0b026f3c2591f51379634289689bb31a8c35286a116ed362e0c18a7c9af70a441634c6f8096011c7584c5d824a3a9262acf031cc205e46bd4811902231746378d8b1cb52ef6041939e8a732ef469b86070a721b52628d6cd18a205dc62a47478e8e0acc6e24c018446314a5f3c191032a3aa203ac07500e51dee0a1877a8e5f39cc6ba8f3f0e5e3d325eacbd518022f5422b8be690331a2440c96ee8e3f16d42d68bec826f04dc38f4da99eb636a475d4a7d94fa) (ReplayFast.packedGroup 6 0x102c24a89550f42383c23880eb263e346c1c54c6f821a22e4340438b9a8e350c8db838b18dd346e249920f0a311e862058493090212544aa83c9092e1e7c3d08d1b1a8f381c26184cb1035346e205849509fe346c6a1c4c509963594b1c4d1b92aa0f2420584530f3e125c24a848107ca471428b84930f42346c18c84e702aa130429492611a7728940064d1b8632139c98f8a25001a346c2658e06944b39b446947a1a38a0f942588a251d3a10e498f87a11a863aba4aace7308163494240849510aa130c703897912aa06640cd8a1f01ce3902674c17d12f11e864758a25084237b21b9c04b0e1e01943c887a106e50b2e105821119d20b2c7c143338666083c06f804b1a9e1c3438787990f220dcc8134d139ba2060c748437386c20dcc1c64c6f84023a746a3482387b62972205cd5f08151bc62608d488817102c37884811046287c95983e9263a1adc34b8e069047102c3788a1f07d21adc466840b0de2287c959931d01ce344c69d848103ba208c4388d0f089231ba689c4c50de2287c07388708de3411420584bd09861bc4703835d0d2e4e0a378c4c50de123366b08e52881723340ee8e311c3a102c46680f11b0a54fc0aa440b919a13f470e80f1272e344c205843b1ac25a6a466c8cd09fe38a475891e31c393ac6972959a9c53233426284ff1c52478c42a4e299c3a23342628e291d5f13f451280eb263e11e48e288d3209138a646684ff238e38a2466ce1d119a13fc8f14ead9b2e36240cd8dce9d533a3c732819b1cb123364668e1c9d473e8c1508e9a919b13fc27e8ea31d5205bc186835d106203ac91c88cd2a793aa61008ea390ee3a7621e8a249d1704249a34e7ba63a39ec2e24e8780e62eb48944c998936326472984c304013a0e2e2931d271639ee10c91289cf3404c777819f1c9525564aa8e73898a2152736cdd30a71001e06e80069cd73b4c7a846798cda19e2148d2b50521316e09e8c5a99ff152467f4ad38c1a2b4a178c13f05e129e619d8a789213182c4844e6982965bc2731c6072c75398609a93b69cbf147caaf4d1f826a347a6c6c20d1b1939760a89702925b087449648ed809a23b272ac62925a90a1e3168286814703640514e4d8c4659ea71bcc0508ae2faa718c4c5208938b66cb82411e1938a67258f7b031e3cd2705c34b06862562691cd232019381e4e7816e9be302c47054ded9ed251dc7b34dd9ac2646fa6cfc6c72dea1d1a6c2c091015d36068f280b49aeb29f481c4d718be217ec2284c998bd217ec20e43678d26492436e84ad06ce17943ce8446991f25f44b782a712d931be81b80a114f9319e1e48c3d81ea11da5eac6ab133521be74d886f1fe5289607596bc82e7273c363833502e5273e36592fe91cf0b441678ec890f731bc7b48e751e9e3dc478483a901fa30f2437c2a11f4516e606e85b890ab40e49c68fe08cf319e433e87468fcb1904ae594de8adf1f942b748238d2e4f022cfd2730b3e43149ee471f882e21547bc807f8e3e01fa384c7092216227a37ec60721b516de9428316852301840fd8291058515ee10d81e0839329f46658bd50b6a381a017c051039200ba2aad3c50c991416302860b01990e866f680cc83c31b140f04273a50a0c4a100d1d51ef9064e075923881633dec6ef81791e6901fe8c58bee805300a424b820080e70f342bc85c480534aec014807f00e602c48ff936929ae05520adc3cd221102c603980290402056c03f80b1291e4dba058c07f24fe23140c980931c9a0fa4058420180fe41120adc409193101ce039807f00521b0c2a48351255e05bc8ff936910e101ce03f927f00e63934a4682010d8501ce9a78029a57601cc0ad807f23fe49fc72686c9238a144413986c30742032c06290eb0c7a0f6c014866f1046273c2038446874316dc7be838b9ba6234a0adc07f23fe01cc1c583a102b6155423391ec82b70e2cacd83a100e601fc93f8e4d238a47fc139815b0196031491c86fd07b600a463392d7191d0e861c5807300fe49fc72691c52b36367a1c5c07300fe52349c9905482b718f44474073a57601fca47807302b601fc6ba88be82b701cc0ac80f3071601fc03990550df219c41a885e524fe199c95780f31b0235d41d084e718ce24bc1b7938f02de24bc884887b2a0215ec050821b10de239a039c0731c6201cc03f91ff02b632642498955189e487c93f90550bca48446cf415b80e601fc8ff86f906b60d74333867102b624bc282855508e647b4b09832f02de2312039c07f24fe0e848ff948d26961b0c2a485011c3a35c493f85cd043247fca8080731fbe377c7d08241144936061e494209aeb47fc8534d219a4203326aec5710b8934fe06d80dd1fb1245e48b86f8987b083461e403f807e3d4a64cc3c90a8e38b2627ce5f11d52ef68cb87491a7e399243dd501014227bc4f58dd910f5245e82a86732645221e81483eb1bc521966c481831cb11536303860913c5140e0c381851b0112362a3847086670ecc1d690188403152470e415590ca3ce208bc137189e08044038f111e4e08346c240a19e6a3a640be8dde80ff140c03f8103268e028403f84970936245c72a40a1ae1e045c35980a1079a442471b8e288143045c379867300fe140c08180a126e61532050c07f093a126c281810302aa1b2409182bf0afe05b40b780a10666187a08bc50300fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16361a1834916b916061968a328acb0c8c647453986460ca44ce44d3974a5a1c5fc444793a6111c50c44c98d3e435435f44c78d0e1afa25fc6250b1a143225ec6252bad12b6839914b128100860108bc0892b384c0cf8eb889273c84746817d1b99114679c8de102fa3a6a223d681143900860108c3886e726e415389ca86832b741a08ba684ab37a412a8e7c86cf186ca9742f181d611da0adc8c5087a14a2064cdaf1cad02b68129477205900861538b84803f008400f804d009e05b4638409da2ea4f7a01ec04d00a61122009c77d05e100369a78dde8013002400696bf0ac2158c18c834d06a2526c2d78013007a357a009c005007615842b184b11a0634ac675949b1aa6082c0a180131a6e117c1b986f11ac500f62b1815b09ce114c1e4879f273a125c8f285610ac602b426987a0801b032434986c706ce130c8648747001a12fc635400d807a0d9c064833102de1b1c34984c30e8e00248f2954906a202742498495241e4c7c006436780120324198835109fe13f401e809d06ce11441408c5309590d9e8f28693090213f436e83670bca17ac6cf84c7088d1146064800923ca552401e833106a2027424b8493092a483c98f84ad01d248e4006c00d232e1d246e98d14801b234c006888708a112b622484c902de055215bc8651d7900f606486c7007a12f426184ad007a0adc26184c5097a032400483510db2381c3638d41118912b63498e53095a12fe34984fd09861b1c19a8331249247942b242b78a5200f20e4cd431d0905ceb2686dc807b05cc064869309fe120427e809d00120d4419a833123ca4924aa494ef007a367c24d90bf09b2048c35b871f004a07248b1872e807b12b46ba8383007a31520b9d2ed00120d4427f84fd02e6132c15b828118a620c215bc351214e22fa0b9c09d0192145c24b8009066a35d4198954906a21a4c27f848109fa0c6427288d902e635e466582b7003a2c8cae78a86892b124c349848109fa056c68794ee84c746ac13141838306304a228d03b1baa3dc4749818311a5102e69b845f00fd0ade15b8e3708b62f6a199c2d11d090326004834d06a213f427f80c9066601345db88d9247214647bd901303223cd2199c519027b3dec5d090128193002406484ff09fa0d441a683e5066601345db8c0111b24c7c8e293bd2472102c24b813d1931102e0068d3711a606b48cb433380120d4441884c5117d03260048351069a0274199954908162edc02684fd09fe236406480990a3237c2205c009066655241a8809d1062130c29486c91ca631ca199c4fd00120ccc02690a709fe23621c5c19120290cce0048351013a0ccc25e84c509860e2c37b88c529ae381c24c841e871714a419943478c0e1bea199c00906a220c214cc607298a4f6a04ec00907924e748f284ff066600241a8809d208a3a7445f409d813a0d1c25e84c305310d1e00483c9273a016407b8d732252114c18c84e702b6471451290488667131482284cb013a12fc14cc4951c0d02760048351013a080474e88c4827b132c466409d9c6200241e4939d0a2e00241e4939d0802101c3cf805906a20f9407b84530632139c24a84ff092e35cc7439129238a34ea039c33b068e2562004c09d001201cca7283c908161e7c2b085630ace0cd40ef8d672d8a3482004c40b013a01cca7283c9092e1e7c2e080050ac2158c18c84e7053204f46b38c6d00120ecc29c8cbb274a327a09ed4e507921e7c24985ef0bee12c426296c911da4d2422883e518ce34646b38ceb193e352409e83328533027403994e50792102c3cf85c10ac2158c18c84e7092e02b46288539293502b62b0856311a6526a039c40b013a124c33485e70ac601ca04ec0ad0816120424a809d0716287c1f486b71c0d07761298fe0815b102c2498481092a02741c58a1f25660fa498e86b70b02146424a8a1f19fe1a04073806903ba05648f184930be602b430d907f0c02326c4688299021604da15bc45f1c6d094e821825304ae388a15ace8f1b9e05f479242ab856a39fa09bc1370556066c0ce8df6855738140cf8eaa826f390477181991e49027609b838b079a102c2498495013a368428c409d826e102c240809d0d6e146424a8172813b027409b93450556130c265815485570e2c1e6840b013a04dc2498481092a14646c085811eed04de2058493092a0e2c15b8dd0822f0e64321409d8816124c1c5809d27421adc155409d8d3231bc205849309fe120424a838b079a125c08b86b712aa160436386db0b9e39ec04e88c4822f04dc5938d4f079a0fa42e68bad03fa379c1378cfd040213046c1887b022e117c403495592aa1464205495598de102c2498495071637444aa8e7b07b6561a6e8c5c51b0b186c03949558816124c637841f0d3212541c586b71b0a08642cb931d28f6255483f4d858d6e168c26082009a1f1adc2c04c6f87163a0c2058493090212541e68c6f08f20fa435b85810a3131be7418493092a186c03982b78d6e0ada34cc4cb0816125468784c50902359463745818d8e1b6c19a86811f9649c42c045e993e627bc4e382a713690ade1ae82aba70653f415b82ab0d3217a49324d4786c20e9c1c64d438306370268dc3e12acd31761f58d96900f360c62e8137100e3ca4a448f2692ab12f429486c91c4e23021c5c95509fe478c1c547a18a723dfa1c5c4ff0902) (ReplayFast.packedGroup 6 0x331a1a0c43b01e1023e476808f06813b468f2934e989f1df46274ecfa17a140a764c1530ea20bda3bec2250efa173a763c5150c3a556a761c20904223e92689cd131ecd3b0628994029d7b3f9c75dc2d71f6d396e72d96111e11396e0bd81871b2d37067a78dc11e2106ee0dd8e1a9b8305e46e041c99cb6535c0e44eb9acca37c20e4c1c91e9d396e8d28f4e9b7353442814dab9b5636e476b82d31f71369e72d817f1e11140e01f85031b4e062473a41d589020ef41e184db0cce075275acb2302f22c9a732c17b1cc93abe1c086970955325674c8f3502fe401251ec13914791276363849d092e5bd464a4ca1a3ca11c254ccca119a605dc676425f8c66097a516ca4f14be28b412d8a989d27094c7e98fad04b238aa740ccc91f7d39be2c08e869bab4ef42284dc9a3ca39b26e2c4811d5d3656270879d094935fe6ca817f030235fa6d5cdb905a20b3c7614c9589863712473cdab11ce3b42633ce970312376a5c8cdd516152c4634f86ab16212d1e0a994368cd71b2cacc44df8cce19ac26f4b118d4e2e423c0c30716220b945248b870f022d5a51ec2d1124903ae0758dc8876728f45a390330766406a62dcc670b2e0fa2530ca611ed60ec47af4a61876a0ebc7b04a3d876a3a0209fcc5b192a04fa2c0ca3d14c216026e4c4391d25258678d81811b910d061a0845f12c104fe7a4813f028639ba740c3af076e40825a3c3b10772407227bc20f09ed2c461838b4716220a9c58d4e7781d642ea672c31d064e2902551cc0127160bda1b3cce51cee0a7474041c5954607141b3421f843e076257dc5ad0b6a2bea759c4812b66563220fc49f083d3abe26c849709bd3a4e1de84769c1303bc7044e859d0a3c440be8dc09d0f3a1c78c4e9182a2041a1cdd3f7043e186c1cd4e8d87fa129a743ce111d11255e22f89569d0716b49e3910d1cc539f62d283852b261f7a73dc6852cb50a6613c829898b32f3454e8b0717263164623468f8d121a3a3c0c69f0f011b8e37195d88b030c942c04e7388a637ca3c0c3270f0137566ea8ace9c4f2d2caec4d0fa38a4ffc6f94b1f9c4e343a51eca61147a2c7a530c327063a0cac5304b4b909221145a5884a9c2f1a3449c4a3f9c2e1bb41958a3e8adf18142b744bf88fa12fa736c0b32cbe02d272bc0271a4512ce2d684b29ca7157c317882a9c7b072cb5546a998460b945bd46538d52194a71bc6850d1a2ce2718d61306b9196611483d70cb2196c32f905b2c1119661eb91cb2b421f4c32c8efa9c5357c42854e2786560cb451a4e238d0a4f1a6e1c68517d1361e6c38dc29c2f2d4c1938aa09a1f2cec1938a8290431a145a8868d18990fc6305822b02c6343c1ea80a707e1177e1ea88210642177a707d59b1f2602c2703c3d707aa2e626fdca6d054e290a063c5b5018d37de92295768ca71a7c3558b788bbf194c2ef4df59ea6371c0bc8f189be3377c80281891d3128f618e8321147937a633884aa9bcf1a1435e4661a99a0d722efc65f0cb219842ef4dd5957a0a9c5834dd18d3e4d0a6e6c4571c99206614588189b5f2f841538b609b3f21148a593d29b1b1a1454f4d83a3ca0e0c4854d3b8d120a2c2ef4301860255b23f0c47d1a76472a259d5e10fc22422166d577059a12ca6bcc5ad29b9348e30d8d229aeb4a0447188968eff1b44419913d02c6142c28485e10cc61dfa6b7c7e10c8d35663c286371ca9353eab081e305b9350e8e28a008bbf177c2864d3b8faa56f263ac68d18e9120e241929c9a470e0434b952e9a3316d498d4d158c76091e3048246850f0e1c1434d0f88fa553267fc5ad15ad33f69ce859106b91d8634287612bb133a631f8018993f4794aa44c9b8d9637ea64cce891ea605dc78c4c839e96033241fd175107e4f6a5afcb5f1e7106160c29004990325e447581791c41314633f8c50817f434405f42cb8d16437a103cd8d05963e341038fc698f7348c7e94c739b4633a47104c71a0263bbc0cd8f3498df47ac1ac48d19eea23447974c69840608347d64c67878251c45d642cb841e0b2a20cc00506de1062628c8e3062d30e6b289132982708740ec4c01810201e423b4ba1a2922a2a5b1c5610d2e4dfa543ca8714b2066c6fa4b2798d23c22591cda70a62375256ec20d280d2a465488f7c8387070ca7d438b87163df2543c19d14b338f479081991dbd28de7988eed03364042519c3c7175925761a2895c940b28cc0c88a0494673c840cb8e0292cf3c2470b819d1eb923460c68eea87f70fec4b388d0944b058c78a43558d0e16d431295d91792212417087e727ce0d52371c5b50dc5259e1fd832b065a28da4a0c94112ce0cb41928a5892cf2a341908bc092b31a3441a4955973a2fac1538b629283281ca5f897691db259c5e1834916ad23464d2832912ed0fee5468a07064e2d12001c2d100050da61b48c8081e303c41fd48cd92fa13a44ba4887a6b2033243dccaf0589219611188cb1ade0a121fdd4eb250a0fea403c67109491e864e989ad063625fa3cfc349068626c23bec08105ed1d2680287479ef6061c6ef41859ef6061474c45c19962261c1a585c08e5f0c8c4ba471f8c0e182c4bf46fb943a1bb44c046f180fa3dda35fcc7b0dd11a66529833b14c5023e22f8ccc811b023c046880e8c87086c04245f79ab225622f9c9352c26320c17b45eb94564e722e0c3451385)) (q (ReplayFast.packedGroup 6 0x22b4142430b80060d7476482b982f2000c9de82b582ee0aae4b381970322381213fc519004705e40118003192a397470c4023811e008c0bc8003267609fc8e18351191a00940918da884ff000c0bc93bd04fe03b4454887084ff0d74b0980af004a0ae46d44267a69e02d4aa48e30840f19cc33c4023811e1b2c0018179277a14a41a08023040e397446b92b301da510c89f85b6840f099c6d44179800652e40bc41c983a606120becd91246a22fa0bcc0031bb2364208bd4d72c2e46fa009cc6d19d605e46684003800613640098117029b11e408e4117822e000a0a0d613176d045e26c80131a4d000e08b92b30026023c0019149255201541ab4003811e045c9598013255607641a783511d0a0aac15a8003045e0c5c14b92971d523ab40be8eab1c5a36b47864003869e004c0478e8525664aac0ec83510dfe235c001929702820a5c9914003856a04dc7548ead01ce4d2c21e844302fa34fc50f84211d563cbc0018f28828323949a684d709aa31cc92885cc822f004c5de4039887a47b2009c0130cfa17e4047830f0662357c28c84190bde19bc1f286f7000a14a42938421086a12c4a3b8d488027023c009950d022e235c9598141007247dc2c585cf0a52149c98f81f72552053413f805581e60a1201cc08f002600e408b81412566235cb3291a30a324aa40a680f311aa06e46468475244614a4336867f00aa23fa0a0c141286105360098356822f004c76781168283439414b9222822f004c1ac4055881a12aa01cc0131d721d24009c08f06620c3418580132cca235c9598351069e015428c950d1a4607642e78207007205340a087cd039207dc9c795c50a4a045c379826d2861050604788d70a320534a8692b32cca0c2c36585290a4e4c7c0048e211b4634fc0a083b303ee31ec258857d297a34922bec0fb083d0ece6ab83b3093e133220fca3d1d7a24920a6c5f300b101560098351011e0154a5d844528620c341368db30842039c50f8e691242538c1a790131fe240f437f8ddf1dde40dc81680dd0005015600983512566235c02a87cd0b9a053470e42579fe240f435d9046829b0fe446b96650be64e5437b405580260d3c1a892b311ae59948098ff107f240f420f814700aa3a646ef8fdf1c9640dc01b8d6b041a095c1da915d0b961f24210845b029a13ca20fc8e51cf10fe646b8009271d004e009810321ca099e26c88be80b3101c1fc866a8027543404783312b36146469181df0616016451c834d0026072429295c5256e18f433386710cd6103401484aa83931ad424088c1083e1bda08bc7cd0c7a14841ed844b0dee20dc6f440138a32023c36585270a52072424083db0012004c87294d504ce532c2218109081a21642554013827e362c2be803900aa045c2e28e671d860edc6e987151cea48740098f409473313c1ae4059811e0cc4acd8519080e0fe4335843b0a52149402c8aa306b928b67df8cc91dc5054e8f2815291a332646d38e651ce91e06040808305ed05de7ae8e8f02ee3c9236cc40908e117ce21d8c3c89a7134c5fe45eba5460f1c253449d89ae58e20a9c6932492495a0a6c4b10a55023e0b7808f02a60d4c1a682bd011e054c1108353277a05bc462814d05ed054e047816f02a6127495988d706a203cc2f586d90f9a442414287fd0cce39bc36f91e90b2217ca36cc5eb093a023c0798a1f11520d4446b92b302a605bc29485271cde1b7c8f285cf0b223b4c73786df0be73a1ca06840b1afd17ae047849d01e64acc2f587cd277a02bc9428285004e18fc51c45eb893a023c07988a906a24acc0b78529015e4a1405a8285012e190477086c723d21874334860080b3479c8fc8a2b00b112760a9816f177a0d6404780ef1b01054e0478153037703cc08e415386b217cc7748359066e1b6c24b84d902a61f34363808f0be60c640b78dc111a206ec3fe91f90c7e0a0c3378b270a4906ee13b8a2b22121e0425091e50d76483c2f58307145a2c8c053807e82a70d642f9816f0162149c294848109b20d6419b849d198e1b1c04785f302de1b6436d8153050619042508da1241e1e0469b81bb164f38fc46241538a4e13641ac8337093a1b1c04785f31456479467e81528f03378c7bf81791e7517ce6e4833682a7149c0b78dc10f0223440dd8eb5164e1d646a2408f82a6023c746816f25522ef20a9c08f02a60d3c7468d2123ca17cc5a3816f1901348619b8153811e054c9538e8d02de0af672d8df4811f3a340b782bd1a42023c5de80f50f9a0fa43f2c16f18e5023e74682bd1a42387c07a80e70a4e14a40b7940d056a31cc1f48399022e1f940474e1f9d1a3b44690c2bd09b205bc1ae847981ce04da15ece8d02de3bd477e8efb2566235c15e84790f9a3bfa15ecefb11ae4acc77e8ef51d1a05bc70f8e870b021b7c0f085cf057a31cc6bf90bb24c2348277ecef51d1a3bec95988d71152287c77e84790a52149c0b78481198e3bfa77ece8d23ca3bf277fc5cd18e53bf60b783371cdd3bee77a8e8d1da13bd608e835c9b4317146d0959d1f9602041b64ee982de02c26f4c6671bd13b460b78bbc9d1b3b44b098e8d1b03360419b4ed19d1a0cdc768835c9d1b0d5c774835a9187230c7464ee981da57d2772c6b52e1a2302770d3bd066e160471c8f1903323b6a76fd3a11d5e171276bc15305ed3b4e2408cc78732) (ReplayFast.packedGroup 6 0x15842b3c65107aa159c41093c70e1620ca328cbfb17b61a140b085f3a84e128a2b3c32f0ace05742a045c98c0e155c2f385f30a3e17240b788d110a60c649ed8833227a17e432a847d0efe2e6c22b8ba88bf357cc49e45c98b3217240b085f9106644f477b84a317a517e69e392d10d0a2cb22f9c56102c217cc41093c7106644f477b908917c917ce9b0832f02f60f22137c161118a09bc793934518b9179ea1d85db917e218469345c98f9a0f548b387d30faa1ec441e93c725a21a1471b8b3511ee2d322ccd361065e0b1c61a456182c215841928567174d15ae0b08ef68acf0f5428587d5107a4f6c9e3832d1b19158e382806d13ad158630393db106644f4285850907aa19543bf8ba68a8337ac15e44e585121dba24ec9e32ce627f220cc7fd096d0fc68538263800a03a413143c98766439445f43b3977a4d1446243898c46576a1b9c55f0b5a2062184c6e71c1502fe05a954900f602fa143c3d308ae0a1a174c69f2cf902fe9a280b3016a09ac01380be81930324738424babb25754576423f847e2814782819d1c2508fe5028f5882ef2ef40bb9345055507565de934503a907fe65b89d483ab231409794410261073619083f0838b0574543403d807a346a0bdd60110fd033e33681c481530f240ea40138102004a037c5411d3901b6828865122a501ae186830880d31a9417440518c1202a2022c3511a0d007e19d8d288027020c66c400786e60c1a002cd5f0cde19ec002806f00d201ac00380130a924e3ca3784e480270014b7c806d00a6014402785631ab632ecb6b89311a91001e00f80059ac605ec0678cf50026000c022835303fe001c00281bb1911033e0bd804500260d4c0ff867d03760b12002ccf5000a0dbc2b096d5134d011611f817b039a125c0038045019d08fe0bd801303fe19f400196df008b0734389804503fe001cb79856a808b001ca2581ff0bce19a483781cd03fe0ecc02241cd802605ec0ff81cd000e512a0e6c67d0ac2159c4388002819f5afc002836f0ac24e64b6a8a0c800f05ec0098cfb11ae05ec2f38669000e41bc06796cf002617e433e8e1b07120ecc18a89411882330a003c17b019e1584b678013000a0dbc06583512d7e386c5008007193e145c4bb89db19f2073c19a89a4800f05ec00983512d9e032c06785611c360e241a686ff14020c642d28277000a0ecc503860d233220ec8c387572a4625dc0e6823f0496001c6a9423f8ac2280430683070bb608a411590db131e272c99d8c3e82f75b440ff817b093a0d5c389823e8767004c2cc841885931f7c4bd8323142908feb7985f282f707fc00985610ac6171411f867d0ac2159c0bd81de847f19f4164800311b6345c6988d0126ae08fc4b541ffada2004c065944a8027004c29e8d6280271f94009417b8f920b12009c5c902f6004c24e96bf2da215aa0bdc01307121664b68944b008b33ac699817b19a1004e3a8852f0aae0ecc1c4849d2d7e0d3437f80132dc635340ff8149265212c426a8045000a00ec6ad8d032e1234aa0ffd6bf2dd21bcc3a88005007615842b185c5273233bc87e8d5a80270ecc24e834d2dd25afc37f8013000a354c63681ff000d0ece28885610ac655241d9441988321462438d4fb059115ae00285611a66359c636856b1a0521661e48547273917ce002836f0ac217ca3f2c53b1ac50116022912316191f26002836f0bce159c10e92f683ff340c0ff8d0c8dff1bfc4488ce2808b012c0228c768ea300141d783b11a951bfe0a3814519b51bce0248047195119e632088f28bf703bc70480b4858f05bc9b990cc856b0cb46d540cb856a0b1c72e80cb056a000c16382bf0ac2158c2e2800506de0d442f9d6d52d8a0332163c0cb0ac20ad433e856700060d3c16392b303b501b6037806d231912762b0856307671714a7240cb856a01842f885fb0d9223246698d3d033632f44548cf70a52039c07a84d50895018615a8003065e0d441a783b3093a4ef446b834100c214848fc934a80c305bc073811d2566235c0308c730196173489493bb013656da065d239019631cc89485cc80c3039c08e8a1f11524acc026800300c2321c0f88529198e030c46f449d80060ad41d9869b093a000c197816f026d01860308d7b03e512760a5849c87670ad41a88003065e149c3e683b301ce235c959811d068217349de87e487670ad41d985efa69a04da2e5cdcf1f3209047e9444fa9fe4e4422744cf89ae133c44b45b787aa4a2a15ac2b525ca0ecc693447988f202c22bec6851d0511e69de88c488eb10f4238441391ce404a1ffcc3b05a23aea185c345067e2d5a15ac30b277a000c197816f056901d6378807487675a7c0014341887a0bc2185c003065e3b4213fc1032b35023e4478470800709fc00185f90cfa023c18b94d7297238c48df427f811e000c0bc830b00461b941a0866d23d209fa1a0c6cb2cc20c542fa8235250a3824a4c96168617008c198808e857331a4673417fa0063a540bf8f2e84ff4d3c05a95492c2d008e13f80230006023c15c8e5d1cda1d441ff8413228e23f476b835c857305e400193bd0572000c13f817900461f34b79830b06ba1e0491680748617023c001827f02f24cec9de91c3191a009409588c484ff000c0bc93bd04fe0ae607688a9026d09fe0478023000609fc20983ff061603bc15c87510a52))) (q (q (ReplayFast.packedGroup 6 0x2cbc5b48d7917f106a60b081a908731f5442583478c4a57648518b92844f01dc0b08bfd044e303c25187d30f4e4444550422780ee005429e845317fa313430483d5068e120494182f3172e312c5a986230b5a0b94144843908da1a5c79e836f07da1e943d187a9220253044098589233a089c32581e3161609dcb0d446d989a312c2d68c45115e2a8221cd2e509ba10e471790bd02a90d1e5fe8c2708fa59c455040778a2201da142c91505090bd615b8a9e80ef01dc137c0150a7a59a203bc0770b92159a03bc5c9002a09bc24082f3093e20cc89e853d0a5e0584240905f00ed0bce002846d08d6225c1a382f305ea296a1a3c32f0cd20d7c9ee81210c8509be00a853d02c20d1c0b08453091e2f9461286130d0a1b3c137883b06de4fc2247c1611dee1f5441e849f091e2dac8f98b94893f20849e3448f824e0cbca0b854087e7260483d89ae871b0d1417288f082ef181c342817683ab0d841c64177864a1dfa0a0c3452af90056288817703aa00540bb814106de155c28f926b0aae147c247854d0aae127c26b84d307e637944f043f38c4e115c1f981971ee1135e4ec85b713f5134e3e6900b201a0e1c22b89de893f147c4f785b713ad0fce1e9801708ae1e8c3d5842a867b26cc15389e084770cf453a4177802a05040bb8556811718942a689e307aa57644248847108a1e9c3f987e70fb20f7c1f983ed0a1647640458e3b0caa197ca07882b142a5784abb955304762b7224ec06d13662784342883482ef05dc24e85e706de146c4f889e313824fcc974449d8bce28720bbc177088201a60bb82e900d221148a9448f93c627f447d89f08883189424e43b3868e278c2cc8a1885bf1a7c35589be80d3452c1ef8539258e01a20bbc9ff143a27948f98a1a828305dc0a081d58a3a155a0a0c557002a075400a81770a3e12843368140856f058c2ef41d582de12840ea41e582c253c416f8bbf2d0905de00a83b30aae05dc0b084a106de079428d84d3056e16340d5867c856f303c47c844083cb05bc0ea41778aae0794250817683cb0014365849f091e12840f2851b0cda0adc45f87e909ae273c1ac42b78f1a38c490341e5894244dc296836f2a5a29bc45f9069056e110c0f281952486309a0f2c34916d229441ea81e5014e43fa1d9c5570ca20054250849f000a05bc1d98a99177a075426b810d025601e405a46518ca20052334c32f11351946334855680ef05841a38bfb0ca21a1421093c700ee20cc5f2913d1ded19b61978deb0a0519a630384a102c20d1c22087d30faa1e9c41e8669237a2fea334c60706de0f541f980a50cd20cbc2814669904247ea2edc6150c2625c229cc9e123b627ea23fc5392c8625ba231c317051e0a9216fcbd915ca05841ea92fb262d07d634f868520ce54720f2c161035106ce5e68321153906a62858ef707aa2f8a0b3d137117d05969128105062102e650a84b3132d01a64f2927d13b1017e196832514bd00560d481e5143200544f183d50aae147c28e89f11c7627f416a9161142a1f4c35987b10ffa4b044cb401594322874312849d2bb22124312854d13c60f5442283df0a0e197c415850b08fe198c32a816702ca057442387d90ee61f9c3d887a70e061a7c44088850a5e27041a4806900be19b445e818d03660b7c3a181bf0029017e440888513c61534297851b13e238ec459801703ea02e4ab58f71206a017c23145b78a3e14742ed41e583ca155c28f851d0b6e1a149e38833227a176c4eb916113b1176e34293c7106644f441d87b107aa47cc28585db13cd16de4f089ef13f6476c3e987b103ea0e1c124c7cd1425079629785e70b6e1a149e38833209a0794aec89e483cb16dc34293c71066413489e91db0cd2079403689c283cb16dc335816702ca057434293c7106644f48ed883b0f4e09241ea88390fb21dcc3f3883503ca19b653085071ee63d947b7847f22de1c8c7388da525ca4d140aa41e582d2275444586a502ce05941ea88bd08b206440c6850703664c9c331847f0e8626bc16f801508f6079450b466b87aa1a1494f93c68cd357644ff45e78b6e1a149e3883b10661ec489e904d2bb227941ea91f30a1627fc28d89f30bb7189c22b8f71031e10aa2dbc9e100da286a2b0cdf70ac116661ea8e28859b1a149e388390fb2188c2d682cd11451586350838889ef058477b84a30a160f545e9444182c23bdc251850b07aa2f6c28d8be48793328c3ef42a58cda19cc6e28f3c80ef1a149e388390fb220ec3f384b10c0e248c48f8bdb281e2fdc31185ad2372228caa9957700ee191a137c685121e198c9e388390fb21db42cc8b3d06562df4a6e82e52a1e16941529657183906a62b085570a5e09bc28e851b096206a41e4816f0bb605da1e4c1612a6e16642ed8f3d02ee1a5c0ef952d1a26362c1e484a308ae1f54af78bfc87932f6459b8c0714ee24cc0e796ac83571a7c2db41a982c231345fc896312be3034251860908ae1f4c7b890350fce06a40d590f309ee5892137c55704de147c337816f0b3219a2137c3c902de0754a1d826f09a50f2629685e702ee44dc0028177117e0f249a284450882121428184ab0cd61a5c30f467d979a3134606960525c62e4a2edd2e50bb519ee37880b48cdf179c0bb46698bce05060bb9137117e050490345618ac217260b083468ac3155c2e4851d0a36) (ReplayFast.packedGroup 6 0x2d84143800301961d8c5ee85b5196a4022143d1ff24fe2b542598bde84df36bc5cd4249854e266a028c7cd050e47e4174826f23ce27b41248051116e280c0d3851d1d810a1e137824913f226f48f289df12f60f5423e8169095e29e2137c24906e60a1c2af860b04de479c8fc82e9214a26d2137c383050e092420880290b1626d44db84231372147c0b7826e884713a48fe441186e6182c3118383049208ac143855f136e41dc3f783d720b10e0e14389be86e725b4143c6af06e60e0c17491f912fa25d42d691e512e210441438972882332b4033897687070dcc124897d03ce18bc35785890fde1fdc83984230eee20521b9c6af0abe0924115837305d218bc0f3833923ca0e0c30b841107aa178a208c4230eee45d440a438383ce27842c491032af90dce35791f907060dcc8f289d886e71ff433391f908fa0dcc904929513c2275c1fec5ad11490dce8f2824913c2276c01484e90b5a41041b985c50ec6267a1c1c2490c2e08ac2af862310561e1453c42498b161f7c2c589b10b1647944e2896f13a216b412489cb28fe144c34a91f5063226744e682e509c909262c5896f0c1627442d6862308be191c259881305d21c1c8fc907513910146174824923ca0be4297816f00a2479c53e847102d23caa028c2f902de00a4314822d02d23cbc27488cd13b209e4028424992fa182c12491e513c1092697e83d5045a1f541c18248875f15742da910686ef1f5438387c11dee14d40c690e885d30d1c1748998868f0d1c4c7837723ce262c25b898727a2116c0b7816928523cac6508996868f0d1c1bbc98d130e4f446538984868f261c0b484b702de0ba44cc851d1e710ba64c38985054e2652165c60712d1092e33f8491058906ce28c8f3480bf017c0d9423786a622fa0edc68d20f60ca49a0407583b6144c34986e123ca47d427d84e718060cd40b7802900ea05bc11b824b2d12298c22a8a5684972e7c5d39359174501d6a7595491cda02d49a78074846f058c79a41db89f600a40ed40c7839e031a0edc4fb024a144c34986e10632076c11b8625180642644e8423783b6144c34986e1063247d42738c0326b208ce28789cc83b713ec09285130d261b8418c91e51436279404a8335135e27544ff847d07aa5b7469d412585d227fc3518a1a822f42fc75b40538a22119c93a83db08ce14440298417024a045c1b78237228a076c5808a2f161216d44c3832d15a5076e0ed80cd0596289a0edc987065a210412541258a3e29749fc91e7106d045e233851100a6105c1b78ec7228a2bfc08b8cad1615045e4338b06822741ec8c18d1880a7014c2f285f10bea1444233954706f60ddc089851b0c7218849b48e5f23ca08dc8a28987022e15640d394b9036a04bc0928b0b15de2af40b08740824b04946cf86be824b2bc455f8161024e3a9208bc4e70b8a11fc82341138a22119c39b854f09f60d1a035cd9f2269014e9b48e5f26d2554428d91e5046e451428880530a8652e407681b5015e4a14012806b15922b3c56882cb158901ae36583fd1186325cb4e812280a74da428884670a5e0f94210806b1ac21044029406b9ef640dc725902518c60ebc23287b70f6a1e4c39294e706e1014e28884670ab24f8424c849b09160ddc9b495510a360f6c2258053228a0ff4236928500f604941198031052e4aec0ed806b022e044a0edc23300d6076c3b4447f88fe169c5829359160511fe57d8afc846f0be4288816f02d23cd2096c325144904960b7851b0bda1444aad93690bfa17d42f6846d046e4a14a4c802b00f204b4092440388fe1e821fbc40307ee07922edc16f1e72171e0b496e48ac714ec0aa438b87163ce229ec2f72c26127610b953c890f25742fb420b84163e520f8c6310cb100f624481f10079118e1a18bca877b46ec1de939b2392121a220c6a5264d0a663148298867b0cf44e243b39bf629521c1c55f0c5e1ffa0aac513088102a66dc88d080b30ecc00a80590a7a47fc8f6927f070605bc0aa92e5015210245de40a9ac7e055497280a9025e199c75943838a7a14441c140a9a5ca04bc09580a9246111061d9801500b2144429e91ff23da58fc44e838302de11021c1d0550bca1be433886672c7e49fc97789172a6e156c85f84ab0786240ca9a8382888304bc0aa43b3802a14f4a47805881170d3418740698c82006202cc51100b201a450e80150a7a11042408a1919be2704045901507660dbc11d815d045e118a034c51100d109be0b48f3880ef0cbc1ad406980b2005429e85db00d2158c4f28a1b071619aa034c45300d24a0c24e89e51436393450b40598a2201dc1374005800a0162267c005099d16de00285fa804700140114061800a01821cdc005073516660028e90820f00140834567800a326a2abc0051ae903c600280f08a9b001471f4541800a562229cc0051a81136e0028ce089af00143f444d3800a1d621fec00507f9133600287f0893f00144564175800a05d2247c005228d11ce002889688db0014a3e4439800a4dfa1c9c00524c90436002810c868f00142e342f3800a1332113c00521910796002860083530014340407780ee005429e822703520bcc24081e5068e1adc26d839308e6508471841e5800a1b2c969828f24ca1a740f242f3887213da0d4c1a909024a0c179834782c20d1c42388450fb20f7c28583d517ea)) (q (ReplayFast.packedGroup 6 0x9345a7825d014e0f9436382b702de18842a08d96849b10b45a881ef163a10fc55491f916262ce40b4833b024e0934792443f83de2c7419f8b1303de2c7414692bd135510b64d581ef163a0c948b441ef83de2aa44d5843f00060c1c247927f291e4bb45898a3b169a2cd459c8345070e10b2247c9ab000641845a841ef83de2d3c4d5843f000644c42b1443f83de26ac12e88dd0b0e32b444e87cd166a2ce45a683870c322aa48ff933b091e016421f8b13226e049c7734619995a2cd405d889d16721f345a683870c5a10ba2c3c1ef169e26ac2b1c5c916a11436707855883df07bc04a45078a7e158a26fc78510921bba11ec7d3109208f428344af89ba137c240961d24b5118e0a180df12990fb60b492fd0f122a6a1d9c6410dad0d8e97284dc857b1a4c0d5920905790bd610682110c910af60d591f5035648a40ec92e50a261a4c03a925b06de147428d82bd0d6e17146018c0b185637241b183b3179e0bd45fd43b382c2118c792436386c6219c06690472d1201fa1b1c1612ba62fc4b4480cc83b306ac60181ab0d2648240d59229022a147428d81d906c657644229073076625143e743b38356147491481150a261a4c03a925b06de0d8c43391f513990d8e4ea8169130230ac8fa89af055228420ecca1b13a20d8c5eb83d703b10d8e1ea81d982d20d0c312931529e61434424865f06c625f20d5c42702b6145c0d58051000e14a40ec89e113a21c4450d41d989021a4c0ec89e513aa182422f83d525fa1f4c89e87a70fce1f6c1f6853306de139c79e92e5198e285cb5b87b283b31894aec88490fce07644e283d508be4fbc64e85b513990766aec884520e60f7c1a192fd03b2142c83195a683570ecc257815b0a2e109c62088ed060e25540d58b871786417c3eb917514f2299a1d9c4af0a521b1c030815b0a2e109c1d980bf0b0e18640b086990c860c8419d8d8f014e2daa321c873174d18661a48463068657645a58b548b0f058479243b3835a0c2430c862529e64d54424884508be435c83983b3210e2e8c5608b550966200c2c387de8c3306b40b08f131df2235c9a7859112c2117c3808321174d0c261848486895f000c34184ae8acf3d747128f2482b74f942b385290d261b1c321925b25422e0c30e86190f3a0184972800702b6235c2c8834f023a2edc42e415b82b65aba321c00927c9177e073811c8acf1a4c35a91cd0db9109e2c583310ace0a5414784270a2e14a404a914923ee000cad485c1000e0ba4a7988d310921f9c9f789e11366267c43589dc8acf1a4c198933e884f0cc437242bd890236520ddc5672dfd001e0288a09000e25dc19886df137228042139311134902d605a85df0ec6162c620816f066a479446b92b30b22173c15e81bb0d890af61a98978816b177c2c5816f066a0af43b1858b188205bc8f280b529d6552437889788bbf162c001816f18ad043694b934d0d6a0432265c5df09964aea318d5371a4518be06591fe884f4f3c18341bb83760d5a149c29305890ea6333880684db080c169892483d70ed40a3871483b305a44e24191a77a0af208dc1911e8e190c766811b1e1e066c7e9411b9fc23f7c0c88f470c863b340f58e7f026a543431892b302de19647eb826d01ea534472194e32bea36f47ed8e2b1f9219a406883ab023607647c3426d83223d1c3218ecd03d639fc09a863102de19647eb8fd90752109c07393bd297650c4afa8dbd088a4b4c1178fc91a7e09b408d8db31f0d109e0c88f470c86194476641eb8cb23f5c0c88f470c863b340f588610942125c7ec8fd51fb6109c3178c7c8cb306447a386431d9a2484328ce2b033e3f4a325c103058e5992321c63111523f4ca5e8f0f01ce067471546318c6206447a346319fc214fc7ef462f87ca0fac3b58dbc886b10d49354601991e26020c8cd7d239e48cc0848f0f03223f4a08dc0fb270a0a8408d45fd845209e472a45fb8c5216b46b795e08bc3058c48d89110cb6198c3ea94f90bc2176484d41e783c6079c8948c468bef06dc0da8084802b00542ac45f18c8218ec86745e78a3a14ea2f1c519206d160628e84fb0a7512e60018f3885b70b6c35c84b88883049c22044038b02100a2efc10d22ad15468f3851f0aa1162615b8a488aa300a429dc1550aa5143e0938e9e80b314fc29d805889cb043409844af89021a4c77244918dbe0332236c62319fd0e0e011838317c6144c1c18be308da1a54592446d88da2f941c18be316c22f84172834910da2f74924838317c6144c011446d80460e0c5f1858b17c22e6c5b0833b23ea30ac5328bdd0fc62c921c1c383173611b419289d888db0e0c5cd8b61051a0cec5f0868508da499c4ec446d8c2a29921c1c46d07062f940118607195a1f345e98bdf0c4e2f845b0849105c20b94592832f25ba12663348103058d12462d686a12aaa54cca008ad50917078c23fc27719d111b63428be088cb1a1434f95a288470d2486992e888230a3c449438396c2276489a884507be54721b9c1550aa104b619290ad045630bc18287d52b05008e4ec826f17c614640b08023173605bc09680cb1e61008e1378519208a2764137851900464b4c5b08ad5068a404a143c28b15e909be532828717ca0dcc988826e86e70a1c5f2862517c21a7c4ec8b2500060c9c84f900706622e6a143c9d90b162e6c5f08a650642) (q (ReplayFast.packedGroup 6 0x6ec1cc852884331adc3ce821909c2323409542398d8e1a4c00984810d6e06a414a91f703560cc427e84ff263a142c0f98217ac964b820d9c887186d06ae36386930026120435b81a9052e11ec19891f7130617941ab86b709021e043be922525c2166c10b83972946360a009d3110662300c83289830bda179434991f720ba06ac91186730cfe06cc1ab835905020a0cb3282190956004c9c742198f3a551493941b38cfe19cc6cd877d055e242c3ce859a83570cc434991f7286a260c2f281b3035619cc83641b3a3ee0cc4a1a8c0320ca260c2f285ed20ba1a4cb32906d0ce619fc928879d09560efc9c741aba4a231bc2ce877d078253bc1af401b851e0cc416295fb003502fe05f8a6d2afa2d9a05fc5ad2bc22424521409daba20d0c04e4053933a12dc4e4402f80a606cc28981b3035600bc1f282190d9247fc02880610f9a05bc36f85c5017d08660d585ad0e3102fe258863f0d92415405f8513016a018427482192002375c0c08f2c8433125c3618810836706ac1f2924900a21f3405f87df0b8a16b40b78ddd1e66029c4c841ab805e06ac5d791ff0a3e0c1c23e89d118ca297a0d5c02f16b61ac4093871908fa0e1c25d89010f7d014e017847d03561a8c02983e503662d745d8812713a617e43e8839509760e1c38c41b3805e47cc0d5c02f16b6014c0938bcd175e45843ea883d096205bc4e88161035505d635987fc80a70f940298174835747ec9958eab0d1a0c640bd824c82eb05bc4e88161252a06ca029c02f035605bc0298174835747cc017417589622d744e98bc1024e0584446851f1d4e139c9a6853a80a700bc0b783e50a5e146427484b11c2a40f2017d1f913920f5401787eb176500be01792011776144c8fa8bb9176a16d452b83e5139205bc0b080a71e6619ec6c9402f805e48045dc868507ca47ec419913d252a13dc4e4402f805e47e45dc402fa3f22ecc963883d0e0e00bc0d689c8805f117c29b4009805e2b1c0048ac505d22b34274888d155900be01782e902de0584b3a80591e7100be6158aa502ea00bc561851f15a218940048ac500a61c2a017c009158a2b3421083d70a5a0ba40b0942f0fa61fcc3e687df0fc2207410c8ace80130024568802f158e14740bad66905d100be01783c9159e14bcb34815b82de06aa017c009068e2b42004c3c9159e00bc289800907922b3c56687df0b5a492411c402f959a00243ef85ad005e0f245678ac725b621243f387b32aca1204349815b158100260178625159a1adc0ba92db10920f245678acd158e1f9cab28ac90d221b1c3728ac10902145c83283810352002464b4175959a1a7c1e48acf02ea212442391870fb2144c24086932c5208668fa8ac882eb00bc96d8acc805f2b0c01785e7005e2b0c1e48acf245201d428d8625159a1a7c37488490fe658341c28362805f00bc5668175109257620bac3c9159e1a4c2408acd0b5a2b1c25891870fe61f9cb0693ef28ee2b042b6815b8a2e41945648009242900be5638ac3159a0f2456786c709621f7c56586b70c720e6489485a50432576442487e727de12043498ac10352507c30e851707b6106c017817502b656521e4c561158e181c566868509021b3c41d883910661fcc3f387d9209a576456886ff158614841e4887d119d1bfe3428cb90afa39f473143c98d6a148443e83c88bcf4a0c3ef4561959a158434f9153108a0f7c37f456195a213ec28e84812b1a0e1435a87650d922b3434293fb0fbe2ab42f38561021a0b9434d8aa48e23327411e470bace62b02380cd9f2ba91bfea8e82e88de71eb432a95e889b313643b246f1aca6043a375cb4903dd1b961ea845f19391b863b38d4e89c7147427146d78b6a1d5235fc51b00011abe4f1805113c900061cc800084eb32fc40540c184c609d2026c04d0181141e02685068b0301342c0453b809a14ea2fbc04d0bed154602685508d43013445d4373809a0dca02cc04d00b1179e02685e682ab01340aa4699809a1baa2abc04d0aad1a0e0268c508d03013452d4011809a004233ec04d283919be02688e88cdb0134a52466b809a238a331c04d2095157e02688e08a17013446c4439809a23521f0c04d07c10f7602683dc87a301348634031809a00c2042c04d01090e2621c82c683d31b2435a8392804714bc77b850b07aa008a0dfc6850c0e1b3c41c87d910761f9c3f9855f0c4616b445191b90d42554cabb838905ea191c0a383d129da203c3a7824f037e07a21c4c6230b5a0e24a0d86468603058c419913d213a0c0232fc7971019196622d89428ca317fc2254643892e1b82316d41328e902a60548184825b058c096404da3460132310c1ab0a4d18660cf8ea68b0f150c2a490448aab18942aa4579a07e43dc8174563a12e1ba2136c13904d90d5622d903a809f09e408d404d809a013c09b416b8452394a0a7c60506a9043e313962e8183043c6ff816a80034c7c1e6912904321adc31c9581090258540a7808500021124060887c80031204b0a814f263e44a410c8001263a35c434b84ca84b7096c5094541864a58f49e642ff84560c8c41f82fe896f0ac41c9448f8c3615e221fc685096e4f1c41d88330fe644f477b89b72bc227e214cc32d053110b677b89fa885720dc200882284bb189c1e98457085507be1268b4f03de479459641ef947607bc58e89ab02be) (ReplayFast.packedGroup 6 0x47ec8f88e4d107627fc50b87e70d6e2604b358d1505d106ee50e86090c4e286434f95c110921f9c1e987b108520e144598a0f0c8e16b450a86970b4a337c2d086730d6e27f425f815d12fe4cccb3582e882eb20ec424825081c705d400b8a1901c606bc00a81d5068e07644fd81bb247e1eb20ddc63f07a6189c214838714261acc0dd41d987ca147423883070a32474a0eac1d513f6147418391a729ee1eb20eac3d30c4e18240ea8a1310020e1c21487af0f56440440485d3049e19320eac6b30c6e06ee123895082eb038c0d7801507ca0754238821701c60f940ea84710a3a005c0d783d3002a06ec0ec8175068d07560718017035e0054109834703aa0f4c1f287cd142a0b544fe851d00ba14bc2f141d5835e0f4c31380150c121a1410c8e7b258e47742be883b09de1e9c3d887e7298e10a4ab281d50f360dd210cc015035e085c31f8685035e00542928e4d278e1ad450182471075085e1e986270c121474963883b10661ec43f3913d0852191c1c285a50b5a564c8ed89f8842706ec34281af01760974b5187ac837706bc05d825d0f56202400b81af2cd625fa071c3e501c611c40dd40e3835e0054071802923fe0ba405d853b2696393a0ecca1505aa27f2071d1ff05d249fc35a84fb0b0206d49a580bb077a391a00bc051035e005400b8a1b07a6189c07187111419038e4be855d07a6189c009823d1e96274200bc0e328fe06bc1e98627002a005c64e87d310924b6c04a917113a9005e00a81af0d9a017400b81af0d9a0174ab2880907a6005440588130e0e1eac1ef862723c1005e1e986270c12284443a88790d3e4b6c3de891d1092155427784f101be1e9c3d887e7002e10a49f783750b7e492a071c693002a0f94071847100a214a481c41bb802a40e2071c01501c61b6c28383e520721234a24815481c70c640d783d30c4e00540288331066a49240d981bb12de267407189cc83770f4c31386090376189c1a193e30bae320c26f41bb930226bc508822b0aba1c5c68c41b393a225f40f78a1b141a08acadc87852ba106be0d985e9035e004c4f841b3835e01444f841af93de1b3400a83e5035e11c44f492c7107a1c1c29b8533034e139c28c96ae835f06bc4f78685036614748f889e6835f06bc0d9c06d13e506be4f780150c1247fc93f82e913da17ec4da401587ca114c53e8457035e1b340d989f30376147401480150a7e114c53e8029002a279c4da934d2ced06ee22b81b313e647fc17489b524fe27b40d78cc113dd06ce0d7845713de1a148fd8457129227ba0d7c45713e206bc37380130bd106be22b805113e506ae30d803a829f27c498f8a1480bb001c503400f8b6e10ec36c400b808e08241508c9300160174396800f0425051e342814f230a16940a386a309d21b3c0d4c3771079053e342882707be452c855915e828f184c30689e501ff471450840bf817e27f44fd89c90d0a4f1c419913d213a1cbc63c40e38d1216d40e7856e817f01444ff867513f502ce2a58154813f16d456b40938a36199203fc4e525764b949ca40698dca08f201dc3db093d006e74d81891bc1004e04a8c030c4a006c00991f70662419401d830700d2181403f845f17c227840b084bc80ff18940498be100fe2fcc9df8904812718941ea8703047a307c3f3936280d3306cb398bee807702546018625002647dc19895d91092211442587a70fce0f7c38380690a0a191c69b85b5007501a61988c030036162c29391f700261714832840b2091006e0098095162212c48fb833120ca300c312801b060e1ba4424884b0f4e1fcc3f38707013e024c30283070c4a2c449f78647113e2d9c5f98ccb04ee1d2c86e8adb03c601a2049c3070b6201fc20585af0b4e0fbc29b853312b6024a04fcb110c4a1ba4425870710921f9c5c5894b129e2fbc1a4962d08be4fbc55a820f0a6e16bc049c1af03624cb200dc095180618940098b1123ee006c3748849108e1fcc3ec809318522dfc69b95e129ba2bcc9698b3e8127025458886250dd2212c383884507be211c3ec88490fce1e9c198906500764fbc5b28bed0e96537456c92d3165100ee832807f0b5a1ee4505401b8c0a16d434380951806189400d8013162212c48fb85c50d260cc49ac86e910ce2f240a38849108a0dbc01d83b10fce0f7c79e8647113e0bd497280e3286a024c0fd80b30822027a059c4b1084e3cdc7788fc101fe09b204fc3b102ba040cb3283d920be128c0b68c491a1202642988cf081274b4c8a49665029d006e04a80130662024c33992230c4a2c4483286e90036211466683df06220f5488e401b8d26024c26183310ce6190c8fb833120ca50d4187801b046a36fc059891281271b1c34984e700260254588848106624194601858b035211cc14a8297012622e4294800303b20f8487280070c4a454c2b1884908a6117c86b87f30fce537c6668989017e277a049c3310d8e1a4c24081a9052e13fc27e801301264524285855b02da0e74320809e8127024c34983310ab62be2049c0130d8e1a4c24081a9052a11cc8fb8d9909820cc4832879d052e13f4273809500620e7411a831301263e4c04c8db70356264c0d9891283572164a70906e80270cc43498013035606ec1118215042d06ee8fb801303561b1c34984810d6e06a414b847b06624194601858b047208642528f3d054a))))) (q (q (q (ReplayFast.packedGroup 6 0xb8ca7f40a9828a400c01a8edb01da3a2407d8135076a0ec41dc83ab02663ffc7fd90091ffa02a434c8fe501be04a439a8729023237f47304119a90610142008df081bf00d476d8d3505a6071c7dd406380c6051480180351db603b474480fb026a34d48b78119076a0ec41dc83ab0e4e3ffc7fd90091ffa1ccc68f81c71f760b5c7fc4063828a400c01a8edb01da3a2407d8135008e12c480384b51ffa04643968063290235b406f8ffe80c700d476d80ed1d1203ec09a81190e621f2c0a29003096a3ff480384b100c613e409d8f5302fe3f94ada820318b63eea0bfc17f2012063610783531f9d05fe01a8edb078232440acce390293067c7fc413b806a04ec76d4145a00e05140ac9005006a3b6ca378ff901ce067c71c4145806a3b6c7a9813b832a3fe2084c0ed007f4ef401f40899e3203b47448089192903f6105900881db03b4325900701da03f478c80ed006a3b6c0cc811d01ce38e207ec53f200903b601a8edb1ea603b407cc18d1e3103b601a8861109d037e21a8ffa81b303640bf8dc681b716147dd4035806a401a05ece111e310226b798e10806b022471c80351ff20674a5e8f18811300d407388a72009012e6798ffa806b00d4a0c835880733f941048038806b3d4c05e80890962131426a90031ffa051402583ab25ca3a2401b80db01be371c01a87c700ad00e60a48f94806b400c1d5804b1ea6051469a852f235a401401a803901f238e41f2840129623fec38e879301d900d67a99003235a3f947448145023600d4106892729c61cb49bc8f1881f33f9474480372006579c80495b504224cb206fd2e5098a13547fe8f530112037c8d69377200a38e4a68818f1e31037e7449003075612c48b780f901fa4d1c78c40db898a3d4c06d91ad246a3c640c792331c720094a5340db8112131469a84d70d364014069c155035d02f607080d901a63ffc6e393771c71022697288d11d16140a01ace391ea63f940c7884f200e3c64084946d20063d4c08d8035041a037c8e38d111ffa02f4126871d0a5e46b4a5883e51269019609d84b51ff640241d68035008e036c7e7824f06ea1e543c7878b0f32351c04485830b0a16cc2108fbb03760192127c04720123fec25a813b01b63f3c27383ad006a093c3cc87c309ea56d42dd870d01b20d4c7a9424f81b63f3c1d680351a8e02242c185850b5216ac2108fbb265a06eea3180d11c71036e1d6803501b6083c387870d265a1e443cc83750b52351a0bfc0e101a640147ff94591c7105267f2820304223eec2ba900882670eac1d88ffd06ca3fea077c5b926f103b61b083a706e1028e8e280a30d2e0e0405786771b0a12aa057c0af010203b2057c61b0d2e0e047e591c50266565c0778d23004e0fa4057413f9d260ba2090c3f3143903be1c0861b238a1a5c7e581332b2e4ef4051824f0a2e41fc1ed83e50536075c077892d055a03b403e83cd07824a148df88650892537c22581bb062a18f408d8121114e094c00482e917220c940bf8e891ff63ff42278eda8243046c468812082670f2c234808481df41fc0eb80a3049e186c34b83811f9645148e283db2b2e4ef40778953257219b41e0928510ca3abc22494df0376092c08d80cb0243094c17440ef8702186cacb93bd20fe075c14d80a3049e1a5c7e59145238a0f6c076807d074a0f341e0928510ca04fc757844929be06ec5f3824b1b6a032c174811b057235a412a40ed87021a5c24740a3849e125c28b861b0d2e0e047e591c520fe0f9407683cb08d210241e88085026604840a481511a4636cc07786cb19560cdc9d584031a5e337468e8d051a5a331462f82030762028a077d07f238a0f2c30d869707023f2c2348085024205441e883db0736190433040ed870241fc30d86971f96565c128836d238a0afc15d825d01de03b415d82bf06bd09769de886506ad094603c81211cae02ba127c61b0d2e0e047e591c5223e0f2c2e6424d80960eac2314247843610e20e3c365086e4ebca508597038e0dac0f241db8446198a0bbc26529a900e623a8039087a101c131406180ba1ad403080b5090205dc9768003019611cc1858c4103b505de35a848102de11cc00192ec80c31ad4030817700ba02d457b8bc104734bcc109d2d3000505de03086b500ba0c1c240868502ee479c979800308e631042f98baa82ef0c1c34281610be6479c57040618d6a01740bb80b515ee4bcc02e80b502be0be4364816f00c22e1419d81db92823c4a0bbc30702ee017600389cb00ba181c1098976835f25dc00389cb0456269402e86070d5a26e4003833b1395001e4bb89b9060e1a9402e8685000e076c17492d3134a0fec172907b0512197441c88330ee61f6482694dd2aee169450181af002a4c7c4fa81272baa0b74aae8a0883b726e4183805d0d0a12cc50181db068a0864af18a0884331acc2ab41db80ba0c1c2598a0304f218a43528607000e26941fd82e520f6541c1448ad7107620e441981db0b4a16fc2de87e70ee641340d7864d07c611843708a08842f1694ab94213860e1a14a8f89b883774494a0f855e81ff06ec00a89e50c4e181c711883b0fce191c2d285b501fd06ee00a81bb0b5a1f340ecc5a511a647144ef41d5859602fa0ddc6270d0a181c13a8646835f350c4ed4015802a06bc00b80e303761d7c00a81af002e038c0dd8a1b0d0a) (ReplayFast.packedGroup 6 0x1ce66a90b1286a1f34039848681830d44013809706a20d4c06a80470181035604b806306a603541518f8f1b6644ec7db802b05ae4a5c76a40d586a60d4406a80c19daa0b5c7db8265033e38ca04bc06306a20d4c168809700960a7c06a80c10cd250d48a492ad227652e45348ebf048a3622060c35306a2025c031804b053e03541688011018247e43fe8673058a07bc19d8b1b163200a474f40c1812e012c031829f01820d4c1a882c501aa0b4406c94b91b12062465740d986a60d44031804b053e025c06a82d106a630ec132813681ab52f49a68047229247e4060c34906762c8204bc063012e0a7c0254097859e0b441a8835300ca19a4a1a896519aa0d145559337297a3b2a032c33b068a0022031c063002203cc45440639d1e39641a9833280b7019477140459fce403c35d90168023011402a835128fe00440da8063010a016c33f866b061d018eb328123020a0c44042405b86a6086c1a8947f002203cc042809700b6103c01380871be2018a043d4b904e5016e1a88353008a0044a3f8215010a03cc13b805b094e44fc254836f061e0c4434b9285297a37c4043405b86a6004410d822300b502f604481ee81370c4414b9296812f4abc958970481130d9c41240858806009a02bcdcf03123a3a023d2e505264a5a008c69b008a0d441a9947f00ae022408f92e50022141c2a1854524b6325c25283a9058e0b0c48a86770bee011c29c8136808f14b409b936909a6110c20b8573079d0046008835306a2015c044811f008a0b1c61a901505d232c41a289b080230d4c1a880570112047c02280f30022141c1638c35202a0c2437c8673050900461a8801100ae325c48a80850bed00461a8805728fe1a6c0798501081e10e40088247122a15fc147800f00be243402340898d360b1433f8c6b0a9212aa043c2e9010e26ec314954b137d021e61d83451d0101961698fbe80af03cc0da81db06a251fc1a980570942126c04285f7122a0a3c972806506a217dc48a80f3036a35cc1a98caf1fce403c7718fbf202e332435d89be810b01145154083888e1594b694065801e095c02f405786a20d4c1608d5503c20dfc2fb4045836a0d441a9850b0502015c022806509420dfc362406586a2015ca93804506a6092c2838089010a06d4285850101061a6c255816f25ca0194b69879f202901160da850b0a02015c04b846f010e011204bc08306a2015ca938089010a003cb6981b50a16140404b854f08d6005419e4097a69e020c1a880572a4e0224042800f2da606d4285828101e60d4c2a280970ea60cf204bc71f04ee076c1dd837f0b3e0b24469862a811306d428585010106015c34d828106a203cc1a986c9195a18fc3fe91ff0f9a19c49ee85070cde1294859837f0c3e070c0604085836a142c041835100ae549c1a98277011214449a7802702de14040428a6f012e169444f8809209a576402f409780be193c0c08f2f1e221aec79d408981060d4402b9527009602141a880572a4e020c312805f036a142c280835304ee404c7f8903d0d721aec887858c808b0dec022408788de186c1be8415082e025ca4c408597a2298c1928aa081070d44a3f405786a251fc02b804a80cb3b6478b819b1fed015e0798281036a015c465801106a20d4c201943524464524956913b297a19cc33f94b92cca13840318b1f1be2141c2bc4057836a142c1a883530096100ca1a9149255a44eca5e94b92cca015c0318df100b7141c02d40638df6018c032896d12d625f41a495dc80cb0ca4a9583491335018e4bf89c1069254aa02dcff310863a8c0f7405781e6103c2a183c51fda3e748118eed1d2e376c633829d048a016a025c351004d011620b8c970089011e0668321065a2f1201fc12b025e12240858ee4806f4ef401b403982c6264201bc0a125ca31c201ac0e702a230d40918025052e4ccc0624027804e003c06c8f52801f009c69a80351c72035c06880d51ffe371c7e790070a8a003c8024035a77a009c6e380dd1ffe401c21e854511ae0bc2013c0df200e00fc29781452006009c1d283b506823ffa013c03f028a015c7fe80651ffe46b40138099286205bc2ad804d2445009e0738145200600d476d84b501da3a2409a8037008e3c640258421277a371c031808501060f1c0449009018a009c01c870d0f3207cc06d838e8073063401c408580c603b474480351db60214621404b81ce051480180351db612d40768e892b6e4d2c9b780871b8e384402580890ece02160fe803902ae0212044c0351db603b474480fb026a00dc1e390090c8a3f3c1a982650072107c7fc4065828a400c01a8edb0a5e10f49b783411b8e0f0c1e5806480af00fc0a280351db6015c7a991ad29c603e202bc03f00ae110c29780e729522484adb946b1b8e4d2c78c809b1cee00d476d80ed1d1203ec09a80471a6a3ffc80280630be20794206879d0ae215dc07e945a80c700d476d80ed1d1204d47fd83eb01dd015e0a28089017a46b201fc145200603b401a8edb00c6015c80384b51ffa037c01f80bd81da3a24a54892101790226a71808881bf00d471c81491db502a6a5c8df080af018c01a8edb00ae05640768109277a401c0738df10a7e57d202bc0630152051480180351db603b47448135006e011c02b8fe5028a400c01a8edb01da3a2409a84f30f861f1439987291a3e)) (q (ReplayFast.packedGroup 6 0x286c41c87d90eda037c50880411385037e8e285a529ba270a067c0b901a21a3406e80630a22017406f907b1076461ca1480fd1a3203cc08089e713d6120434b838120fe033c7724101a3ce54dc69189f681fb03f44f791e713f503f605c80d101f741ec419913d0d1a11f48af85dd284626fa079c83d0d4613a41bb40df8d1a25f49e3883d018e479c4ba88cd0d460dda063c97308b603fa05cc5171432145c4bf8063143a037406380d125a6086405c40c78a22017428b80dd12fe037c4fe84e90d460a6ca9b8d23018e283a06fc48100c6145c50e86b508e603444bf851100ba1c7c4e080df0b4a16d407940dfa9ba20b43f3963b121227c4a3982e8817302e44e040dd8a2e037406f80bf08fa274c4bf822b0ff6270206fc51701ba018c50e80df23ce27c206fc51701ba0f5c4bf89d301be2702077d1710f124c1206fd1710f1229e206ec0ef01be0374288805d12fa25cc07cc685285103be06e806312de27544e389d10a22017434292f110761f9c37f40dd80c6037407789d10d0a4bc441c839500c627544e8851100ba26c466791e7017d03be03180dd01bf08ac1918169215a31e418287d50cae20f445540dd930225f44b7868512da329c043d1e712e9018e04380630ec226fa031c08700c6036e3b0897c80c7021c03182e907c6212442287e7229644149788685141a47142d2890880c7036c04386ab00c64b4c70b80d0810f145c06f851701b625fc06e82e91432145c4e9851100ba03bc4fe89c10a2e53cc42387d910921fcc04380f9233a537450a847b01a103e628b94f3108e1f642d286bb238a283c308922f03e2053a043c68f01a211ec50a874b010e1694079d1c5141d03be48887c10e0e11f445884e9111214d206ec51701ba145c06fca190a2e036c4e9897f0e3e576442491870fce144402e851725a6034468c8a0f0c36471401d85a52c7627c206ec23b1381036e28b85d10e5503460f780d901a103562408000814b035428980db134603644ce80a5135e26b494189a90d4e220a06dc0d503de02944d7927d0a2626b206cc013135a0364422914b278e1a140f740d9814a26bc8a980a517aa26ba06ac0a5135e2f5405289af01aa267400989ad02ea1f9c036899f0c0e189449c868b1a1e269a06ac0a5135e09240f740d1814a04044d740b1a5b6442cab240a5933602944ce833b051a02c44d1812708fa05a40b7937b0e7a06840d281a7016e159a052c6e7014902c68fc82e923ce268444e805d00a226b422d94290de64b02057c3db238a41fc1cd8639015d02960f789af014a16b405840a5935e0294058c7cd135102964cd89af03de02544d680a5096625aa052c6850c0e188c42b885b08320ba435a92ad267602944d18029063205744b5900f15ae372c13e84eb09d213b413d883322d61cec84040a5a55a266c18c95eb2cb1025e00a89e28073168ca89859c801b0f9434a800d034e00e400681a7012e02c2016c6930d2a1b1c083802d07860ea204bc09727c900e6a968dc91b51003600680a5014e00e2060c545000500e679a8013007102967bd86952cca0034052816f066237c204bc33102dd00361f2800d1ef500b634a8123005a12140a94085866e0212041c083012d02f628e815a81670cec1f6409b947e1bea008c445002102263448928810f1a1c417405b86360a1a02ac6c90219012e283851880030004a07401b8a8e02ca007c00f06ad0046074854c801f0d64005c01b06a2003c005801100a2012c4e080550182266a008c01b00220d4402d92af00aa000a02dc16f00360044079811d06a2003c0059337009602f41a8801b266e003c005835300b6020a025c01b00220d4c07981b9029604741a8800f00160144025808910f6021a00dc01b0135021e7f38087053e3a3a060c32912d9021e0798fe71dc63efc09c820305da1de4394892b023a3a3a00dc351001e002c060801b0105015e1a580d080370d4c0798011023a0d4444d80c1001e002c0438a3f00ae0d2c068914902f2006a068cabd06562592060c01306a60d440798011023a016c007800b017b33942268a3080ab0d44969828f122a015204dc351001e002c4e1809b012e002c1a8800f12da27041948615133630d4969815d05d218cc83e409b8026002c4d8800b13860b7c4df83510dbe26ec007827712da141431295170b6a292c3248caf0cbd025e4d889c1064625b2044c9b113360c7c4e0405b9aaa016a041c083064a5a0a041ca41065a2d72039cc852029018eb3689d08017002c0a880112619017e1ff8a2c80b71b7c362404b842a0d4c3e68051190e100a005c06306a20d4c039804b0cd250d4029800f1fce38347718a2d04c233541328db3062639047cc94b91b9e015ca9580d10015014ea5e809a8097025c039806300220d4407983530372235c50f814b0112017c02593d722121f3431d800f1a7a3f9c807894109b6016c14f84e900ae1654041805280bf0d4436f94ee8097022400888d722121f34025805f0181022607980110372052c50f8097050201cc1a88353008a02f436f8089058a012c339805f0ffa030604189d081130d441a981ef080602246d98daa817b15ec36280bc812f0044959805480e70d440798353012e0304039802701aa52f494b8025021603141888fb71e2238cc17e8259001103561a98351012e03040398ebb1da9) (q (ReplayFast.packedGroup 6 0x2e6405880688003120419a9065003e007401180950fbe00040b782bc812b5764425873f10921f9c3f98b4b0c4a16b4218956f2bc2078c1c2800914aa182caa9864704ee114c33c80b7035a05841a481a280b70074011833520ca016c27495d516964d64034c6df173d016e00e80231c4e09ba028c32111de576200fd1e5002f004c00e833d002e007c02e801d07aa1894034401fa3ea005e00b8023003a014402e8625003e16d49f78809209a59ba00fc023003a004c00f4051803a008c6018c2b28fe029418c82330dc6323a00fc9cd054e26ea00ec051003e025400e89d5138602cc4c0401f803a007c0778051012a2f0c02d801d151e0adc0e686230c4e305c61980d51809016e028801d012a016c006c5070019016e0b7862080a3016c02880b501df21cc00e405b803a014400fc5130019007604a801d003e479402d40bd82c212e202dc05101de016c5cf8b5523ea000c0b791ff02c20194790405b81de008c34981151652033402d87830ee6048436e85e5017a048c1c1833b0881048607781150a26048c0b78003024104568fa800302de47fc08a812182c60cec7904115955e058c19f8f2081df0cd43b193eb09222e7c0908050803f00748f28bf123ea00748f28bf10ec6479436681350d5d007604a801f003a2e9c077861d072103be04a93eb13aa171c001851702de3cc200ed1e501de008c6158a552616180c08a91e723f22e64703801d0012189c11483ae822b4794077802318562e741c184e908fa109402840efa3ca03bc01186870aba251c5aa86a5113a1f3465683830fbe2e6423e8805103903be02891e5162e008c001894716aa49fc8ff806505ca1f7c3ba8008803f025409991e500a2008c00f930b0bca30ac05e8383022a02d200fc0230d0e157409d80ef161e1a4ca3f851302720c6400f8382827314740b940ef8276014401186870aba0c7409c851d0706007c521815f01dd04e693f91ff027104ee02885690046000c93f91ff02721bac5878aa71656057c3fc41398272290c36b8aae82730cec172828b05ce29aca828a22826b000c04a85da8267008c36691e50d5e04cc598815f01de29c2099cc2b0d9a4794357809500462fac08a838302de0af42ed41159c8a48ac63f40ef85163464115831b2b91008e8f28013004625f44e8822b13c2014450d83d501de1b7c50686252b7208f2077c02313c20f544be89d104560c6419a81ef051603ba011c013022a008c00196688047045418380230ec64c2c2f28603026a04e419081330aba0f5409d8a9f0bc2189411e82fb105504ee0118135022a0c1c98585e50c0604e4190845f017a2a0423e90e3030e255a09cc45f14be029c1ea957f0f461e9c89e823d23b62f3c5dc80bd817a4532011c115060e2e8c5368321045604d40b181ef05162d0c3c380ef0faa17641eb80230a122f5c8f3865b21322fea08acc031856144c03a91f503de04ec006813902de05845d18bef0552073c08a8f0b1aee30e209dd1f51856300c02889e1143618941ea81b2827300345364135866a009a099ca0d06420332094c0410a31048e0948b7f02462e3c099802923ce2dbc1eb845b0dea26ea099c12916fe048c5c787cd17122e2c2e285ad208213a45ba91e723f22dbc55b80bb06aa47b4728412982462e3c44e87cd195a2dd45c48b6f114a16b45c541239376048c2e48b8c824726ec091801316b1048e1a185e082430c84013411f8a360e6435f95a909ba4ee41b9411d820600cc10e82c481e3002c1a781b7023a170408c811f069e002c0ab80f1229104761a78027036e002c08e9435023e03440638e8f0546304c7cc411fa86a549c14782e915164bd4749411d869e009c005811b0c02090c6e7949929724ef40129233026d04663cf81fe821b09ac09f410983222312083c2ab0acd04169728da882034b94950405782ae015a07fc00b0235015e17b805701fb03fc0804057869e009c112807b069e002ca5c80fd02de004c02b92af28de030470e4057acca28fc6f8946f15260d2402b4101ac260d3c013840300a62e8409b40ff869e0bdca3f92b281fb002c0b780f1845e14f206fc07b093903761b484a680fb48e490f819300fa0e7a063d0bd02c9021ea6a8830809b0264026406382aa156201cc03900c6017406e91e512fe031c4be406381ba2604364804107b618f4043861b0702018c6f9408781ba00e406f808712fd037e06e80511301021e066910510721f6402e898112fa31fc043403981ba260401c89730a3e451406f4039a3ca25fc21080f101fa47142d288c70d2e03744c0802900820e0425284850752120c83f84210c6e00e44be81c101fe0f74b1540fd81e203744c084210f9a0e8446340f181ba260428e920d01bf03344be85b522fd037602091e512fe1c7c06e897d238a169483f83810c4a1a7caec86851092211c3f387d90c8e1af493b845309ce12149058417094e0f7412881d70245037606691e512fe1a2c6308938819f27441918a1881734b4c068406381e21072020c0cf00c6037402080b91302144402e8a1b0d0a4bc441d87f325a60ba44e1814713fe11ec50b919d0b4a4714b5d40cf81ba0be402082b1017207a4969821905d230d40ae80cf0fa61f543f9883d220a10fc4fd89bf142628341f380a313dd033e21f842c8083018c06780b901a2260437685170242) (ReplayFast.packedGroup 6 0x543405981f7082501d6359867300ea18fc1179333016232b4a8680e3022f07dc49b40e380f60a04abd40b18ce601d49118043014647fa03ac0430d661ad403a8b73060e30442598ae680eb1ad405883830a221acc35a8075122e54340fd80e3195a487c89b92ef022e04d402b8876826b017c7498ab2822f002c64694d7022d01d635a86b301c6141c65686b50cce00a406e807500aa39e203ac075020d038e4db82e913f612cc4fc40b18c2e010c35986b50162001c0b2830718222b9c6e1816b107502c61f28cad0162099c35986b501c6074c09a8b79037e2ddc559827908d904d60538dcf068a06ec5758aed1b9a2b7a058ccad07ca1acc35a8673065e082c0bd82912cc202c4071832d014e361a058c9b701622db2051c0cb000d010e09a86b30d6a19cc021800d150229fc34286070b5a3304513922325a60c6451a860f0da1010e09a86b30d6a199c09d9353065a20ec3ab87e7029e028c0e58aeb2c1622d40218909070638f460c40a3829e04d409d935310761f9c35986b50d3a072c2d686230afa24243d98adf070604e40518ae8839704ec339852f0395053e09a813b26a620ec3f98757065a14bc35986b50ce6199c5bc8c1f029e2bb40e5c62f2445053eb05919d0086540c1c185a5039652bc60d413b8d6a27ec35986b513f21ad44db8135027612cc174413b8d0a1ad4339922325a60c6490b89b701b220e417295a4826b1ad40d78135041604ec34481cd0d661ad40a781bf035e1a742d686230c165554a999401091606ea105c6b5026a1acc0a781bf035e4b4c25981ba80a301445aa4139a20a5a8441d947725cd01465d1820b174e04e4028886884172d545d18139041e2e74342820b07064f1c16688330fbe44f49fc820c841f2e8c105838302721a145aa8a55199e4904978420da2c22e62105cba3113a04e43428b9d2852479c5cc41f983f2017a0a3c17d028e286a048c417012252d2104c05701e107fe117928883fb12640b74085a6420482000c0010109033e00080ce83e70004b6941f180024fb2041c0010105025e000809683d3000422341e78002079a02cc00100b10786000840283b70004164409b8002026a0ebc00119bd074e0008b1e839f000462c41cd80021aa2010c00100410726000871e838f00041fd404b8002012a0e2c0011b61070e00088808383000447a41bf80022dea0ddc00115dd06e60008a188367000460641af8002308a0d4c00117990696000897e834700044e041a1800227f20ccc00113a506460008a14831b00044f841898002278a0c3c001110906160008b84830300045a2417f800230c20bec001143905e60008abc82eb00045cb417380022f020b2c0011829058e0008c4682b700045c9415980022c1a0abc0011899054e0008af682a30004585414f800230820a4c001154105160008b14827f00045a9413b80022cea09cc001174904d60008a828267000454641298002187a091c001141d04860008518823f0a5c01841158002010402540fd8da220cc82695d501df44d45bc40dda3da4d2c2ac40d5a9c652ec2ac40cd8002146c02c801d00ea52f4a5d8e7880eb01d4758959b10c222fa03ad36f02f900f618c81c90e8d00de0c281d30e91007600080592c0d0036000802d1492003401b8a4508ce290c00e8a5300da294201bc00114a20074b598a52801b293c000801d14a60034523927d14a100360008a51006e21148a5800c806f000400e8a53006e00b45248a510c0e1c14522811f149a1a9c98b8a20806f0004528801d14a6181c0168a49112a226401e8a470e0a291432080370a3629340df8a4e807b0004528803d108a452c9e193db14624b4c041403d803a57545294037812644a41cc851b007900764b6801d02c201d4510803724fe29340668a471dee1f4c3d8924f291e2912066c02d09c6292201bc00100ea28840b0802d1492147c02c851d148a00dc52380bb0c6a3804217950d070a0e1c9678a4c80eb000400e802d14924cec89892010f9a156c28f8059148e29341d1967914890076000802d1492290400e8a2123fe0164b3a401d80020074528402d819a01d48f3802c819b00045298a510ec2293a03ac001148e294452780458d0a1a8c27481a9278d00b6522845b005a20f4383909512d900b60008a51001b181c3678685149d00060068000804700e44b8401f82d220a441993c70caa195c9838508803b0c945994017917e487c6934013a252085c98f400d803e144c03a854f0ab2479400e8c2b23ea008c0668013002e00340228343173d008e3638c2b0a2601d4349801f0ab200b41b7801d10ce008a016c4a70752166200fc6932412006c8fa8075003e0374254401f803630ac6e4802d0a8a007a022c1b502de03f4011804527ee002c2e5934f0a2a404a01bd21f006d02d6288846724e902ce1a69496816342248709110814b52f49c4853a805f00bc00440958c0e18b2034c1c514b21864701401f803e300c774402d80ea144c2a7855302a200b202dc1290003000400f405186920d0c5aa4001802605bc05e8013003a0cd4011801f20ca0004153805b00d20144521406980460074713801e80b70074000833520ca189400e86e7004625541538589003d000619a9065003a008c34f8001173a0f543738c4111da4a2a000c01d066a419400f805b004657645a58b550002)))) (q (q (ReplayFast.packedGroup 6 0x25e0cc81a3012e07a419d80a901a20c640d280b305d2207c0ed8079002601740d0817b016102ce0d1929523ce01740d0802902f64b32054c29b03c101f64e3868903a901ae0c885ad00fa18940d1806b01a20b94264407d832216b434480d100d71b9c0d181e90e9659fa027c6ef22e641e2016c325004d0026004802d04f20ba2016c0ff005a046c6468107238e22fa016c11b191a535407496ed1a4d0026027800904f200b2004c009161205640358aba809f02a4004804f004e0cb40ad815902ae1aac1a48279045243d421181e70365013e0548009009e06ec0ab404f801200ec03e82290c5209e4054860b196630dc32988490e1243d42aa875721ae0edc024820502e2530c05b80d7009e002c646812f046e009c46296a7065a0c9c0ae877b0e82056a054c0090196033401d8065009e01f6584870102b101960058c8d008604bca6a8d26805b046c00580870715002603282f9001209e4305802d0d6601f419080b3039d01f617c89bf019e096a016c06505f200241148279005a0c1c305807d015226fc06789ef06721bc487840a980ca002401683070c160c8405485411b760a62054c06505f2002411482790c16056c0e783391ab243c203ec63d00fa007c0dc407d867e182c0e880b30f0a02a40ad4065801208a413c802d0c1602ec03e863d01aa06a45ad89d100ca228441d90d702821f7c3598e5481ab00ec01990eb0aae07bc00180fb037101f618380bb007603545d780330aae01f206ac2790c16043ca56880a81770c1c8f380bb03522ebc4e8845b053102ee8f386b50d4201f60f7830700fa27bc06a800324fd01f611482790c16043c05d880b1012452c3ad907b00fa530a06ac60b13de06cc5b88c09065a1b5486c814080fb0d140ad400980fa0024174803302b200b4183832d0aae000c87581ad01aa2b8a03ecabb06760be403e40a98c16435c2fe957d02c501fe34d84ca80fb056455d8009051a0bfa01dc9fb035e01f401d8079060d00ee0d781ad00fe2bb401d8bff01522ee419280d58c0e1962054c07f15da14bc054407f835e01fc419909d07ea2ee441e8707209a4c4c61280330aae00cc297800321d650545ff40b39bde0fd201dc0b3007602a60548c25006608e2054c1af0dce01f603e80a8807702cc03c8c25035e2a04196861500760e0c0b08c7525a607ba01dc1af0076186c07e868b183502ce5dc8a81025a06ba054c0ef184901f6422914b00f901fe0d7807da6a62a0203cc02d0ffa199c8ff8507113a32b43e686c900fe19c431f8029094a01f406a8d270a8a039cadb91ab046207946ae800b18f625e40cd8d24805b227401480a9195a01e401691371cf101f644e807c815332b403c889d0a0e1be403ec02d006605ba03cc0dd2696055203ad2352cc648ca021c167020d00ce019807505c2001c007830d00f232b402186b30d6a44dc90f807d001654dc0fd805f1d262ae455883fd157501f60038cad006601d4170800f061a01e490f86b502cd01e60038cad0d6618fc03c40758066001c65686b300ea18fc117807981c654dc08b40758ce6001c65686b5226e487c45f800b00ea0c3c1a78fe71c66067c76a4075800e32b490f86b30bea59141869055021a141c9b98103015100ce0038cad0d6a19cc99980b3005b17bc0834007805a0c1c03a86850d66001c019800301964b4c013800f065a0b845248a892aaa28a2019c0f3005a0c1c35980332566235c2e692af023a41242d68b80806703cc339802d000e01d402186b3040200cc911830f2c8a01e4735832d14922a247628a2880f319cc18785ff24461acc35a855b00f900ce8ff832f01e60804418803309ce1acc35a86710ce6199c059923900f242fc25584a908560482079c02d0d6a19cc33392cb00aa00fc0989137014601e40129333018a08fa03ac02d0d6a0614359817f060e010c34e867300e900ce016830700861acc35a869d0ce600cc0bf818500eb04cc03a832f03020b9434495330966182c2d686232802078c23f815280eb06140bf9223061e4b2c03a8152806700b402e8033001a1acc0168b81060e1a1434e8be910721f642d68de6806700b418386850d6600cc41688270fe6452c07992d3000e2fa454495e1145103ce1838685038e372a019c02d060e1a1435986b50d3a1a3c3608de705c216b45a08a8925a60cbc0bd800705220ad2016c13b006600b408a8043026a053c197816b133603cc0d141bb865a009a09ac673244604d20b5c0cb207d053e01689bf02b60cb40d6928d27b504ee019802d008613a44df815b065a4f6c419913d0ad504d635a92cb0ce60c448078eeb032a067c7ba94311c91045635a802881e703cc83d40338066010c35a813b2ced02a601380a9007900ce33986b30ce204d40a781150ab6000c0658032829f19cc18880cb00b504d648b92af065e1ad489b811d029e47fc09a414f8d6a366cb098781291e11dc5484135a55e1ad489b811d0d6604d41ae411d8d664acc1a7913103f100ce1878235062250d40188121127607f408e80331dbe354209dc6710cce50ec9ca892f1a1504e68fd907b004504d6858805e816300a42874075ac8a3b12021c6b5008601d453d80750d6a19cc6568a73148e02c451380bb068a3904059c1ff243e0c5a058c0750d6a19cc5238cad0d6618fc1179223266647fc89b80e30a0e) (ReplayFast.packedGroup 6 0x270a017c01f0066260450d832f25a6270c17485c1103e19f450b401f803e01f401785d10025007e017801323f2007c17440138026479c019818d000200fc017401382fa075c0dc95d9108e1dcc42487e700721adc34f86250392069400982e9045e4b4c06893e903460a240f1834905b10026004897c807f05a401f40ef800200cc06889811436044c3188a1080274c5c1a588490026435c992818c81db270c4df959f034503a618b96011189038e13c80e1ab86260203fc1c90aaa01fa06dd4e30a8a141ca9f959b25ca22fa062c0810da101fe04d802680f30d2c1a48178809f05bc1c5403f806605bc008803f009e01e4292406f820a11e201fc03302de00441eb86c90a5e116c29286f50d6a0e4c6578f1b007e300403791e300fe231201fc6b51e3630048f1803f25d603ac46240b182d211f4351828d194a049c19d937b0ee21eec16d40698a0e0042029c16f002100ae04086ce802301a497280111baa031479c4011a02a00ac03c838b00d23ce402980110189014e029802e80d33ce405890148023004411780d680a70d0c2e3402ba08a016c034802b25ca2d7a015c0690056014c01580692566235c472800b01660d3c06d80e10d2e173c42a40e18d06235c959814b12a6239400592e5020212ac090805b0702173c639402b80d235940a58e692566235c000803f12a6002c972812f025600ac085940b03ee09ac0ee82e90612124a01fc69b007d037e07395f480d328dc10080690bbe4ef4228805a800b00149a440dd946a256454240dba69a014206cc5271035035ea5e9663252d035654a80990066025c007800b01a9005e005801681ab01d445f408f917e4ef413f90e4810b00ec0d086fd13fd00f6013803d0a064ef440d8507011e0212067c8510929031680a819d1c9d02fe9de80a08177015c00740b78a52033429640b585d209e40d2408f844e149a040c6850d1a07ba012c025001900ce0408079011e0ba40198c350006245a019c081011e0ba403c80330df202ae36580cb00061a6c1c440a3852a047a047c0a30066023c03c80330df21494051c0330d4201e437c80030f9a479c06880a30322068c0dc85ad0719028e02e93c3178e20ec4f689ef0fe657844da409d8442037a047d1d72b89023605b8830810300cc3fe40659ea238d40cb8ff680bf0c644ff921913c90146007800706b9013e03c80608093506449f4041abea003a012c349068a28ba008c0e7252e009406240078082001c05a834d0016012419780110196013a008c6cb002217b402f8d2725560c5c66b829702560144040834080bf05dca7180518196028c50d80d913860b9402f87ed1859013e02d813c809302d40658041000e01f2020c041009202d4065802e80830cbc05a82770632032c05180d900820d2431281c90346436c4df4041a9e6189442488450fce452cb168051031201048094049816a013c1538343069a002c13b83191fce3d7426f932f0fce211483980650c4a119402480b7020e403c0ae86bb0606175444f40499fce050c69e82770fea00447df86030092080c32686492aa603841db81ed0e9e0704386401180220fc2032c34309be435c116908f031e097a027c34300163d740278065011a06b40d2408d80ca013c099406580160d3418c834309be34e47ae8fe7009e09dc115960f011a06140d681b100c90236312809c80cb1f9c3ab831905de1de438d86250c1658b4a98808d0155013e0278343063241c40af884d22ea1bbc422914b2656008a027c343063212b4422804e800f019435a86f7000e479c85380b50196002c05b808f00b901960328007816a032c8fc87fd000e00a2047c0b501961b2400585e50c7a134c08394d700b65abc07b808e816f22fc3a28106816b002c1c5800b016a025441840b58016486a059c58707f102c60cd8ef281534054727819f1de5027e9b48136812f003c104835a812b026489c4045808a25d2041c4591b3900a601480be80fb286c0be802f0d0a26040f9822b242e20cc84e89c3023243c2035c00f01e20d6a01cc06b037100a601c8028808b11540114029805e00a44c0817d14361a14b2489c2807300e401780450646241a022c02903d100e601481a501b62602014c0390052068c02289be805300a4093802f06760a340b784b102d2134403e8ea08053049c017833b096200a40dc807900ba13a476e913702d23c7203ec319063e05ec06840518d1a04e2017c19913a2025c054802f00fa0342017c097138e020c02e819913a21a140178dcb1066413405480bf2382275441d87f320ee1f7c1eb883924fe141c01380290d461f648c3801500a2189c431885f05364f644e693c90b6a56e426395231232027c04a81bd08ba1d340f540a983322744342808300ba025c0178dcb1066413400a8051138e1c8427d92db0a2212044ea92a11dca1ad428e84d9056603b204bc09713aa02a405f808300ba066403680b500a102a604b89d513a249f40cc409781060174390851f23ce15444d880bf00aa453a041c9d1012e020c4ea819923ce011405f409793a2271c07c8198810727443b08198807301e402e402f805e271cb59807913a900be0178323007100be0178015012e01441918970805f00bc04b8685278e25240f8402f810602a4068831900f2479c02e80bf005205ec09384e91dba0cec1a2802f1389)) (q (ReplayFast.packedGroup 6 0x592008c0610d0a00b45d994270ad500361838021001a07d45e1400d860e0084476832506021b4a003c8d125ca0424004400580220034002800b000e003c91a82372436008ca6a4005802a00340088013297a00cc00280f501ce31ec054800907d202ac001858f0d6e164c94086510a550056008800d002601040088005065e002400190148027001403b805106b63d74b099485237e1d7400440118022001480940118a0e001480a400d801a01a400881370026002401a8478802702fc0044011801a004400d800880234b94002934d19160022006c009186a02f2002c00d002600241978011000a000c1c54005802600341978009000600140088831102e486a008c011069e004e0028033004e0024009832d00490046008800d001e0cbc00f4011800a0044a1880a9297a0042006c00d002a0044a5e8015001a0014008943101510056006853b001a004400b800500324e8400a40199062064c9c494d511d6065469240178032005c006800500522a2c0db8a96805320c401982090cfa05ec0544019802e00341a7801110620d3c04a921a802f00340088005002a50c4054800d00220014a5e8015810e0d72006c00d000a002428380cd008601bc40b808e801b0024066853f036a0014097800d286239e2006c1b5001203340978005013e14fc0048137006a0282002c00500164b4c117800d00ea005c02880150012006400dc0cd00210036002800b25a6003400480150032004446280cd00510066004800b29ae006406d850c8033002c01740158012002c02c803a801b001400592d3000e01448a4800929ae031c2814005a5a608bc006801501ae0014b32814c800b08bc01f8015001a035c059800525a6002446b92b3045e1b2c00180a9002252ec04c8641003206ac2c8885500e20de409085ea8033173c0e283f710a9001601f801501664b4c004800d045e035c00180a9002252ec320822f01ce54f404c88d725661b2c00288550b9a497c0b6859516c50016a5d842111ae10cc0758591000a15e41f280ac802b00340118014802f44dc99e4015801a08bc02880752435003600680150072004200ac009019a00340248015005600a2006c019007e00cc96981b70b0e08bc06b81a700120c6400b801102ba5434a9e855b010202a4a5d809904d200c4088904500362154b7094a1012648146e58579107a0e0c39c818b014e0374006403f80124b4c05d835a80474b4c00fc0030011005e00f801700460024066803b805e004201cd2d3045e14ec1ae809d294500be052921a803f005c011801f005244dc90d802b8a0e023c0044029845e00cc0089149062e00249de85070a5a315421e820700c5007e011822f01d2005c01191371036141c43b4017804600cc017801f002e44dc06c401f807200cc017802925a608bc04c80170a4e007ca9b855b1826028c04596b4803f008c0178099007200cc969802b226e149c004953702da040c0648eb70242348c0ef801e807300bc8df822f00f60a0c07295370fb9005e0048023005e00cc969802b0ab600a419382130076001c00b80388077488c026806480734b4c0118033005e084c014800700723adc9728f930206005425780c302d900e6003953725a6048431881df2d6900be008914901960022015c13f06920512014c00d06920522011d53700460066969800900ae003ca9b822f001600cc36580cb018202dc28381b5036e19041d984cd0032387451996e1175a02442e18128804700cc01192d30012015c00780b3045e035c00888432cca087c03992d310de0512011c1570692056a00fc1831bf1005e00493bd1d16005601983b3016e033a009c07902a20d140ba4009802e004c00481a10ec200ea004c015002e5754422914b002600a40e4876100564b4c0044015802600a40198015002e017402d90450a46575442587070372019c274935920ea06247398122802f004c0148033002a01740a389fe802b005c00a801f00463234515802f001e08843408c53011a018a017c017002600a4004832f01a21a24174801500661b2c017817d1302017ca8380af142100be00980290066005c004832f01a21a24011834d063209dc00f81c9024a0ba4314852f0dd20d2c2aa8465108e3d747f38709030e070c3ec82eb0105008e00b8013005200240e482e90066046c0358279016a0c64070401f802e004c01480330016046c03583190045005e009802925a608bc00b914901aa488a00bc319002a004c01481c925a60344019801702fa286c4c0868d0226017c0d58a10802f004c0148033024a4b4c01780d0802b004c0148033024a072400b80d1003e0c6400a802f8c4a1ba40428847108a1dcc8a580c5037203b41a48440802b004c0148033002a00fc0be4023802600a40e4803305d2002407180b4803f005c00980290066049404b800f04ee002c110807f08a6528c0314017802600a401992d3065e0ba40bd8017023609e402289808027004c303801f005e01b401c82e900120d2c6e895c310920c6401187e72a2209e448480d12aa619f40ec4039805e004c0368625003e0b7c01186e9108a452c83d80b8805f007c01980131436260401780d1013641ec41d88390f4e1db43ec803913860224a6e82410c8a45f401fc0ef13c900e600f8033005e026c01380d11436046c07f834d000e14bc27d80d32bbe) (q (ReplayFast.packedGroup 3 0x400e800500a50006001800d0002032ca4780071802478a003c00d0002032c001927f0016235c95985cd10a90006006803302de0034019800300021a6c02a8006801b001400680cb00a5003600280530006003400280010d364acc46b804711ca4d3473484d509ae09c405b400d800600140b78007801e037c09b40038022004c00180cb0d3600340d6801519da001c0b7804b051e149c05b83e50962133c24082f3084237b4250803c802b004c065803302de001a006c0050019004e002804e802300443a4801101963ac490d4011a77a00440658830802300dc037400d801a014c0658061060e00440c281730162) (ReplayFast.packedGroup 0 0x120004002816e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32552 : (runProg 6 (evenMask 217) (s32552,get4 s32552 0) p32552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h45 h46 h47 h56 h64 h78 h79 h86 h91 h95 h96 h106 h109 h120 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s32552 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,Z7761,(R u1 Z4 1)⟩,⟨(R u4 Z976 4),(R Z4883 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1961,Z5732,Z1961,Z1961⟩,⟨(R u117 Z2752 117),(R Z6928 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4041 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1213 96),(R (R Z5162 u86 86) u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6100 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2945 121),(R Z7119 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4398,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1470 u61 61),Z5302,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u106 Z2279 106),Z6394,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3331,Z7302,Z3331,Z3331⟩⟩,⟨⟨Z660,(R (R Z4767 u78 78) u86 86),Z660,Z660⟩,⟨(R u106 Z1755 106),(R Z5489 u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2611,(R (R Z6747 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3591,Z7499,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3841,Z7810,(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R (R Z5058 u86 86) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1977,Z5809,Z1977,Z1977⟩,⟨Z2806,Z6969,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z219 65),(R Z4154 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1302,(R Z5192 u86 86),Z1302,Z1302⟩,⟨(R u106 Z2180 106),(R (R Z6168 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3001 57),(R Z7179 u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4510,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1508,Z5339,Z1508,Z1508⟩,⟨Z2444,Z6506,Z2444,Z2444⟩,⟨Z3378,(R (R Z7367 u47 47) u95 95),Z3378,Z3378⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4788 u78 78),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1816,Z5527,Z1816,Z1816⟩,⟨Z2663,Z6788,Z2663,Z2663⟩,⟨Z3651,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3880,(R (R Z7848 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R (R Z5088 u86 86) u91 91),Z1088,Z1088⟩,⟨Z2018,(R Z5860 u124 124),Z2018,Z2018⟩,⟨(R u117 Z2848 117),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z317,Z4246,Z317,Z317⟩,⟨Z1335,Z5223,Z1335,Z1335⟩,⟨Z2220,Z6250,Z2220,Z2220⟩,⟨(R Z3075 u64 64),Z7216,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4664 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1568,Z5398,Z1568,Z1568⟩,⟨Z2485,Z6630,Z2485,Z2485⟩,⟨Z3467,(R (R Z7410 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4811 u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1854 68),Z5570,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2690,(R (R Z6838 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3722,(R Z7630 u47 47),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3994 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1156,(R Z5113 u86 86),Z1156,Z1156⟩,⟨(R u56 Z2046 56),(R Z5994 u95 95),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u57 Z2927 57),(R Z7064 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4310,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1394,Z5261,Z1394,Z1394⟩,⟨Z2239,Z6326,Z2239,Z2239⟩,⟨(R Z3207 u128 128),(R Z7263 u95 95),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u45 (R u15 Z603 15) 45),(R Z4722 u124 124),(R u45 (R u15 Z603 15) 45),(R u45 (R u15 Z603 15) 45)⟩,⟨(R u1 Z1663 1),(R Z5445 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3540,Z7463,Z3540,Z3540⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z4846 u78 78) u124 124),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1909 117),(R Z5677 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2735 53),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3763,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R (R Z7768 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),(R Z4888 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1965,(R Z5744 u124 124),Z1965,Z1965⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6934,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4046 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1239 57),(R Z5173 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),Z6114,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2950 57),(R (R Z7136 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4416,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1478,(R Z5311 u124 124),Z1478,Z1478⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z6426,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3339,(R (R Z7306 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z669,(R Z4772 u78 78),Z669,Z669⟩,⟨Z1787,(R Z5494 u91 91),Z1787,Z1787⟩,⟨Z2635,(R (R Z6763 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3596,(R Z7513 u95 95),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R (R Z7817 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R Z5066 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1998 u47 47),Z5838,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6980,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨Z249,(R (R Z4178 u86 86) u124 124),Z249,Z249⟩,⟨Z1313,(R Z5205 u124 124),Z1313,Z1313⟩,⟨(R u106 Z2185 106),Z6182,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z3011 57),Z7186,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z517,(R Z4542 u124 124),Z517,Z517⟩,⟨Z1518,Z5357,Z1518,Z1518⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z6529 u64 64) u128 128),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3413,(R (R Z7382 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z759 15),(R Z4794 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u4 Z1825 4),Z5533,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2668,Z6795,Z2668,Z2668⟩,⟨Z3677,(R Z7574 u46 46),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3884,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1099,(R (R Z5095 u86 86) u91 91),Z1099,Z1099⟩,⟨Z2025,(R Z5867 u124 124),Z2025,Z2025⟩,⟨(R (R u56 Z2881 56) u64 64),(R (R Z7030 u64 64) u128 128),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨Z330,Z4266,Z330,Z330⟩,⟨Z1339,Z5229,Z1339,Z1339⟩,⟨Z2224,Z6270,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7223 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4674,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u15 Z1572 15),Z5403,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2493,(R (R Z6650 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3491,Z7439,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z851 65),(R Z4817 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1862 68),Z5579,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2715 u120 120),(R Z6850 u95 95),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3729,(R (R Z7642 u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4003 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1174,(R Z5132 u86 86),Z1174,Z1174⟩,⟨Z2060,(R Z6018 u47 47),Z2060,Z2060⟩,⟨(R u121 Z2932 121),Z7072,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4326 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1404,Z5279,Z1404,Z1404⟩,⟨Z2248,Z6342,Z2248,Z2248⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7282 u64 64) u128 128),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u15 Z615 15) 45),(R (R Z4751 u78 78) u86 86),(R u45 (R u15 Z615 15) 45),(R u45 (R u15 Z615 15) 45)⟩,⟨(R u65 Z1694 65),(R Z5452 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z6716,Z2560,Z2560⟩,⟨Z3547,(R (R Z7473 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨Z938,(R Z4852 u78 78),Z938,Z938⟩,⟨Z1931,(R Z5690 u124 124),Z1931,Z1931⟩,⟨(R u117 Z2739 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3780,(R (R Z7722 u64 64) u128 128),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R (R (R Z7791 u46 46) u47 47) u95 95),(R u1 Z14 1)⟩,⟨(R u4 Z990 4),(R Z4893 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1969,Z5797,Z1969,Z1969⟩,⟨(R u53 Z2760 53),(R Z6942 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4124 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1270 121),(R Z5178 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2169 106),Z6130,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2977 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4488,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1496 u95 95),(R Z5320 u91 91),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2385 106),Z6466,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3353,(R (R Z7352 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z708 15),(R Z4778 u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1797,(R (R Z5500 u91 91) u124 124),Z1797,Z1797⟩,⟨Z2645,Z6773,Z2645,Z2645⟩,⟨Z3633,(R Z7522 u95 95),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R (R Z7832 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u117 Z1065 117),(R (R Z5073 u86 86) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2004,Z5845,Z2004,Z2004⟩,⟨(R u53 Z2820 53),Z6990,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4194 u91 91),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1319,(R Z5211 u91 91),Z1319,Z1319⟩,⟨Z2189,Z6210,Z2189,Z2189⟩,⟨(R u57 Z3015 57),Z7195,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4604,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1530 96),Z5362,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2472,Z6562,Z2472,Z2472⟩,⟨Z3420,(R (R Z7392 u46 46) u47 47),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4799 u78 78) u91 91),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1833 4),Z5540,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u56 Z2673 56),(R (R Z6805 u64 64) u128 128),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3684,(R Z7579 u95 95),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z3978 u78 78) u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1131,(R (R Z5100 u86 86) u91 91),Z1131,Z1131⟩,⟨Z2029,Z5958,Z2029,Z2029⟩,⟨(R u57 Z2914 57),(R (R Z7036 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4290,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1347,Z5234,Z1347,Z1347⟩,⟨Z2230,(R (R Z6290 u64 64) u128 128),Z2230,Z2230⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7244 u46 46),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4686,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1646 96),(R Z5416 u124 124),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2502,(R (R Z6669 u64 64) u128 128),Z2502,Z2502⟩,⟨Z3501,(R Z7450 u47 47),Z3501,Z3501⟩⟩,⟨⟨Z885,(R (R Z4823 u78 78) u124 124),Z885,Z885⟩,⟨Z1871,Z5586,Z1871,Z1871⟩,⟨(R u53 Z2721 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3737,(R (R Z7656 u46 46) u95 95),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4014 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1179 u95 95),(R Z5137 u86 86),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2077 u120 120),Z6034,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2937 121),(R Z7079 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4350 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1420 u32 32),Z5284,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2261,Z6354,Z2261,Z2261⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7290 u47 47),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4756 u78 78) u86 86),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R Z1734 u42 42),(R (R Z5461 u91 91) u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2598,Z6734,Z2598,Z2598⟩,⟨Z3574,(R (R Z7478 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨Z956,(R Z4857 u78 78),Z956,Z956⟩,⟨(R Z1948 u46 46),Z5697,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2743 117),Z6911,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3787,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R (R Z7802 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R (R Z4901 u78 78) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1973,Z5802,Z1973,Z1973⟩,⟨(R u117 Z2784 117),Z6957,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4131 u86 86) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1282 u91 91),(R (R Z5184 u86 86) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2176 106),Z6150,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2981 121),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4502 u124 124),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1500,Z5331,Z1500,Z1500⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6490 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3372,(R (R Z7361 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z716 15),(R Z4783 u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1808,Z5521,Z1808,Z1808⟩,⟨Z2659,Z6781,Z2659,Z2659⟩,⟨Z3642,(R (R (R Z7538 u64 64) u95 95) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3876,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1077,(R Z5082 u86 86),Z1077,Z1077⟩,⟨Z2010,Z5852,Z2010,Z2010⟩,⟨(R u117 Z2844 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 Z290 15),Z4228,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1326,(R Z5217 u91 91),Z1326,Z1326⟩,⟨(R Z2212 u47 47),Z6226,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3068,(R Z7199 u47 47),Z3068,Z3068⟩⟩,⟨⟨(R u4 Z554 4),Z4650,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1564,(R Z5387 u124 124),Z1564,Z1564⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R (R Z6597 u64 64) u95 95) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3456,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4806 u78 78) u91 91),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1838 4),(R Z5556 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u56 Z2679 56),Z6823,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3716,(R Z7588 u95 95),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3986 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1146,(R Z5108 u86 86),Z1146,Z1146⟩,⟨Z2034,Z5974,Z2034,Z2034⟩,⟨(R u57 Z2920 57),(R (R Z7052 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4302 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1363,Z5252,Z1363,Z1363⟩,⟨Z2235,Z6302,Z2235,Z2235⟩,⟨Z3203,(R Z7254 u47 47),Z3203,Z3203⟩⟩,⟨⟨(R u68 Z590 68),(R Z4698 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5425 u91 91),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R Z2506 u128 128),Z6682,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3534,(R (R Z7458 u47 47) u95 95),Z3534,Z3534⟩⟩,⟨⟨(R Z911 u86 86),(R Z4840 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5661,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u53 Z2728 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3756,(R (R Z7677 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4027 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u56 Z1186 56),(R Z5147 u86 86),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R Z2082 u120 120),Z6078,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2941 121),Z7093,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z387,(R Z4366 u91 91),Z387,Z387⟩,⟨Z1447,Z5297,Z1447,Z1447⟩,⟨(R Z2268 u42 42),Z6370,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z7298 u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z654,(R (R Z4762 u78 78) u86 86),Z654,Z654⟩,⟨(R u106 Z1746 106),(R (R Z5478 u91 91) u124 124),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2607,Z6742,Z2607,Z2607⟩,⟨Z3582,(R Z7484 u46 46),Z3582,Z3582⟩⟩,⟨⟨(R Z968 u91 91),(R Z4871 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1952,(R Z5705 u124 124),Z1952,Z1952⟩,⟨(R u117 Z2748 117),Z6917,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3797,(R (R (R Z7740 u64 64) u95 95) u128 128),Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3808,(R (R Z7762 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u4 Z978 4),(R Z4884 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1962,(R Z5735 u124 124),Z1962,Z1962⟩,⟨Z2753,(R Z6929 u47 47),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z173 68),(R Z4042 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1216 96),(R Z5163 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6102,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2946,Z7123,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z418 65),(R Z4410 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1471 u61 61),(R Z5304 u124 124),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u106 Z2281 106),(R (R Z6398 u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3333,(R Z7303 u46 46),Z3333,Z3333⟩⟩,⟨⟨Z663,(R Z4768 u78 78),Z663,Z663⟩,⟨Z1761,(R (R Z5491 u91 91) u124 124),Z1761,Z1761⟩,⟨Z2613,Z6749,Z2613,Z2613⟩,⟨Z3593,Z7501,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R (R Z7812 u46 46) u47 47),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R Z5061 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1978,(R Z5814 u124 124),Z1978,Z1978⟩,⟨(R u56 (R u53 Z2807 53) 56),(R (R Z6970 u64 64) u128 128),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨Z225,(R Z4162 u86 86),Z225,Z225⟩,⟨Z1305,(R Z5193 u91 91),Z1305,Z1305⟩,⟨(R u106 Z2182 106),Z6170,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3002 57),Z7182,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4511,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1509,Z5352,Z1509,Z1509⟩,⟨(R Z2448 u109 109),Z6510,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3380,(R Z7368 u95 95),Z3380,Z3380⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4790 u78 78),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1817,(R Z5529 u124 124),Z1817,Z1817⟩,⟨Z2665,(R Z6789 u46 46),Z2665,Z2665⟩,⟨Z3671,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3881,(R (R Z7849 u46 46) u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,(R (R Z5090 u86 86) u91 91),Z1090,Z1090⟩,⟨Z2021,(R Z5861 u124 124),Z2021,Z2021⟩,⟨(R u56 Z2869 56),(R (R Z7015 u64 64) u128 128),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z323,Z4250,Z323,Z323⟩,⟨Z1336,Z5224,Z1336,Z1336⟩,⟨Z2221,Z6254,Z2221,Z2221⟩,⟨Z3076,Z7217,Z3076,Z3076⟩⟩,⟨⟨(R u4 Z563 4),Z4666,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u15 Z1569 15),(R Z5400 u124 124),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2487,Z6634,Z2487,Z2487⟩,⟨Z3469,Z7412,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4812 u78 78) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1857 68),Z5571,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2695,(R Z6839 u95 95),Z2695,Z2695⟩,⟨Z3725,(R (R Z7632 u64 64) u128 128),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3995 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1158,(R Z5114 u86 86),Z1158,Z1158⟩,⟨(R u56 Z2047 56),Z6002,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2928 57),Z7066,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4314 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1396,(R Z5265 u124 124),Z1396,Z1396⟩,⟨Z2240,Z6330,Z2240,Z2240⟩,⟨(R Z3208 u128 128),(R (R (R Z7264 u64 64) u95 95) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u45 Z609 45),(R Z4723 u124 124),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u1 Z1668 1),(R Z5447 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3542,(R Z7464 u46 46),Z3542,Z3542⟩⟩,⟨⟨Z917,(R Z4847 u78 78),Z917,Z917⟩,⟨(R u117 Z1913 117),Z5678,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6883 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3775,(R Z7688 u95 95),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3827,(R (R (R Z7781 u64 64) u95 95) u128 128),(R u1 Z11 1)⟩,⟨(R u4 Z986 4),(R Z4889 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1966,Z5746,Z1966,Z1966⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z6937 u95 95),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4047 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1242 57),(R (R Z5175 u86 86) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2164 106),Z6118,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2951 57),(R (R Z7141 u46 46) u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4418,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1479,Z5312,Z1479,Z1479⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z6442,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3341,(R Z7316 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R Z676 u46 46),(R Z4773 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1788,(R (R Z5496 u91 91) u124 124),Z1788,Z1788⟩,⟨Z2636,Z6764,Z2636,Z2636⟩,⟨Z3613,(R Z7518 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R (R Z7822 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R Z5067 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2001 u47 47),(R Z5840 u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2817 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z250,(R Z4182 u86 86),Z250,Z250⟩,⟨Z1315,Z5207,Z1315,Z1315⟩,⟨(R u106 Z2186 106),Z6184,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3012 57),(R (R Z7187 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4546,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1519,Z5358,Z1519,Z1519⟩,⟨(R Z2452 u79 79),(R (R Z6530 u64 64) u128 128),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3415,(R (R Z7387 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4796 u78 78) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u4 Z1827 4),Z5535,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2670,Z6796,Z2670,Z2670⟩,⟨Z3680,Z7576,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3885,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1100,(R (R Z5096 u86 86) u91 91),Z1100,Z1100⟩,⟨Z2026,Z5868,Z2026,Z2026⟩,⟨(R u56 Z2882 56),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R Z332 u79 79),Z4270,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1340,Z5230,Z1340,Z1340⟩,⟨Z2225,Z6274,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7226 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4681 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u15 Z1573 15),(R Z5405 u124 124),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2495,Z6654,Z2495,Z2495⟩,⟨Z3493,(R Z7441 u47 47),Z3493,Z3493⟩⟩,⟨⟨Z864,(R Z4819 u78 78),Z864,Z864⟩,⟨(R u68 Z1863 68),Z5580,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2716 u124 124),(R (R Z6852 u46 46) u95 95),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3732,(R Z7649 u47 47),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4004 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1176 u95 95),(R Z5133 u86 86),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2061,Z6022,Z2061,Z2061⟩,⟨(R u121 Z2933 121),Z7074,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4334 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1409,Z5280,Z1409,Z1409⟩,⟨Z2250,(R (R Z6346 u64 64) u128 128),Z2250,Z2250⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7286 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4752 u78 78) u86 86),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1698 65),(R Z5453 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z6725,Z2576,Z2576⟩,⟨Z3563,Z7474,Z3563,Z3563⟩⟩,⟨⟨Z940,(R Z4853 u78 78),Z940,Z940⟩,⟨Z1937,Z5692,Z1937,Z1937⟩,⟨(R u117 Z2740 117),Z6901,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3782,(R (R Z7726 u64 64) u128 128),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3831,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R (R Z4895 u78 78) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1970,(R Z5799 u124 124),Z1970,Z1970⟩,⟨(R u53 Z2761 53),(R Z6943 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4126 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1271 121),(R (R Z5180 u86 86) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2173 106),(R Z6134 u95 95),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7162 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z436,Z4489,Z436,Z436⟩,⟨(R Z1497 u95 95),(R (R Z5324 u91 91) u124 124),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u106 Z2386 106),Z6470,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3355,(R Z7353 u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z710 15),(R Z4779 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1799,(R (R Z5506 u91 91) u124 124),Z1799,Z1799⟩,⟨Z2647,(R Z6775 u46 46),Z2647,Z2647⟩,⟨Z3635,(R Z7528 u47 47),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,Z3873,Z7835,Z35⟩,⟨(R u117 Z1067 117),(R Z5074 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2007,Z5846,Z2007,Z2007⟩,⟨(R u53 Z2821 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4198,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1320,(R Z5213 u91 91),Z1320,Z1320⟩,⟨Z2191,Z6214,Z2191,Z2191⟩,⟨(R u121 Z3036 121),Z7196,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z546,(R Z4610 u124 124),Z546,Z546⟩,⟨Z1533,Z5366,Z1533,Z1533⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6566 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3422,(R Z7393 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4801 u78 78) u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1834 4),Z5552,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2675,Z6808,Z2675,Z2675⟩,⟨Z3686,(R Z7584 u46 46),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3982 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1134,(R (R Z5101 u86 86) u91 91),Z1134,Z1134⟩,⟨Z2030,Z5962,Z2030,Z2030⟩,⟨(R u57 Z2916 57),Z7038,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4291,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1349,Z5247,Z1349,Z1349⟩,⟨Z2232,(R (R Z6292 u64 64) u128 128),Z2232,Z2232⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z7245 u47 47),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4690,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1649 96),Z5417,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2503 u128 128),(R (R Z6670 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3527,(R (R Z7452 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨Z889,(R Z4824 u78 78),Z889,Z889⟩,⟨(R u53 Z1874 53),Z5654,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2724 53),Z6872,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3738,(R (R (R Z7659 u64 64) u95 95) u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4023 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1180 u95 95),(R Z5139 u86 86),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2079 u120 120),Z6038,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2938 121),Z7080,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4358 u91 91) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1431 96),Z5292,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2264 u42 42),Z6358,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3254,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3254,Z3254⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4757 u78 78) u86 86),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1735,(R Z5474 u91 91),Z1735,Z1735⟩,⟨Z2599,Z6736,Z2599,Z2599⟩,⟨Z3575,(R Z7480 u47 47),Z3575,Z3575⟩⟩,⟨⟨(R Z964 u91 91),(R Z4858 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1949 u46 46),(R Z5699 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2744 117),(R Z6913 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3789,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,Z7803,(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R (R Z4902 u78 78) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1974,(R Z5804 u124 124),Z1974,Z1974⟩,⟨(R u117 Z2785 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4134 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1288,(R Z5186 u86 86),Z1288,Z1288⟩,⟨(R u106 Z2177 106),(R Z6158 u47 47),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4506,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1505,Z5333,Z1505,Z1505⟩,⟨Z2432,Z6494,Z2432,Z2432⟩,⟨Z3373,(R Z7364 u95 95),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4784 u78 78) u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1813,Z5523,Z1813,Z1813⟩,⟨Z2660,Z6783,Z2660,Z2660⟩,⟨Z3644,(R (R Z7556 u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3877,(R (R Z7842 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1079,(R (R Z5085 u86 86) u124 124),Z1079,Z1079⟩,⟨Z2011,(R Z5854 u124 124),Z2011,Z2011⟩,⟨(R u117 Z2845 117),(R (R Z7005 u46 46) u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z301 15),Z4230,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1328,(R (R Z5219 u91 91) u124 124),Z1328,Z1328⟩,⟨(R Z2215 u47 47),(R (R Z6230 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3072,Z7200,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z555 4),Z4654,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u15 Z1565 15),Z5388,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2481,(R (R (R Z6598 u64 64) u95 95) u128 128),Z2481,Z2481⟩,⟨Z3460,(R (R Z7397 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4807 u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),Z5557,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2681,Z6827,Z2681,Z2681⟩,⟨Z3718,(R (R Z7596 u64 64) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3987 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1151,(R Z5109 u86 86),Z1151,Z1151⟩,⟨(R u56 Z2038 56),Z5978,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z2921 57),Z7053,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4303 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1364,(R Z5255 u124 124),Z1364,Z1364⟩,⟨Z2236,Z6306,Z2236,Z2236⟩,⟨Z3204,(R (R Z7256 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u68 Z592 68),(R Z4699 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z5428 u91 91) u124 124),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2507,(R (R Z6686 u64 64) u128 128),Z2507,Z2507⟩,⟨Z3536,(R Z7459 u95 95),Z3536,Z3536⟩⟩,⟨⟨(R Z913 u86 86),(R Z4842 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1900 117),Z5662,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2729 53),(R (R Z6878 u46 46) u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3758,(R (R Z7681 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4038 u78 78) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u56 Z1195 56),(R Z5158 u86 86),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2083,Z6082,Z2083,Z2083⟩,⟨(R u121 Z2942 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4374,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1449,Z5298,Z1449,Z1449⟩,⟨(R u106 Z2269 106),Z6378,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3261 u95 95) u128 128),Z7299,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z655,(R (R Z4763 u78 78) u86 86),Z655,Z655⟩,⟨(R u106 Z1749 106),(R Z5479 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2608,(R Z6744 u46 46),Z2608,Z2608⟩,⟨Z3585,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4873 u78 78) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1954,(R Z5706 u124 124),Z1954,Z1954⟩,⟨(R u117 Z2749 117),(R Z6923 u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3801,(R (R Z7747 u64 64) u128 128),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3809,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u4 Z980 4),(R (R Z4886 u78 78) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1963,Z5737,Z1963,Z1963⟩,⟨(R u56 (R u53 Z2754 53) 56),(R (R Z6931 u64 64) u128 128),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4043 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5164 u86 86),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6106,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2947 57),(R (R Z7127 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4412 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1472 u61 61),Z5306,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2293 u124 124),Z6412,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3335,(R Z7304 u47 47),Z3335,Z3335⟩⟩,⟨⟨Z664,(R (R Z4769 u78 78) u91 91),Z664,Z664⟩,⟨Z1765,(R Z5492 u91 91),Z1765,Z1765⟩,⟨Z2623,Z6753,Z2623,Z2623⟩,⟨Z3594,Z7510,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R Z5062 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1981,(R Z5815 u124 124),Z1981,Z1981⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6976,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨Z228,(R Z4164 u86 86),Z228,Z228⟩,⟨Z1310,Z5194,Z1310,Z1310⟩,⟨(R u106 Z2183 106),Z6174,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z3003 57),(R Z7184 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z493,Z4526,Z493,Z493⟩,⟨Z1510,Z5354,Z1510,Z1510⟩,⟨(R (R Z2449 u79 79) u109 109),Z6514,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3382,(R (R (R Z7369 u64 64) u95 95) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4792 u78 78),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1818,Z5530,Z1818,Z1818⟩,⟨Z2666,(R Z6790 u47 47),Z2666,Z2666⟩,⟨Z3674,(R (R Z7566 u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3882,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1093,(R (R Z5091 u86 86) u91 91),Z1093,Z1093⟩,⟨Z2023,Z5862,Z2023,Z2023⟩,⟨(R u56 Z2878 56),(R (R Z7021 u64 64) u128 128),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4254 u91 91),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1337,Z5226,Z1337,Z1337⟩,⟨Z2222,Z6256,Z2222,Z2222⟩,⟨(R Z3077 u64 64),(R Z7218 u95 95),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4670,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u15 Z1570 15),Z5401,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2489,(R Z6642 u47 47),Z2489,Z2489⟩,⟨Z3470,Z7428,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z845 65),(R Z4814 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1859 68),Z5575,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6845 u47 47),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3726,Z7633,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3996 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1161,(R Z5129 u86 86),Z1161,Z1161⟩,⟨Z2052,Z6006,Z2052,Z2052⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7067 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4316 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1398,Z5266,Z1398,Z1398⟩,⟨Z2241,(R Z6334 u46 46),Z2241,Z2241⟩,⟨Z3209,(R (R Z7271 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u45 (R u15 Z612 15) 45),(R Z4726 u124 124),(R u45 (R u15 Z612 15) 45),(R u45 (R u15 Z612 15) 45)⟩,⟨(R u65 Z1689 65),(R Z5448 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3543,(R Z7465 u47 47),Z3543,Z3543⟩⟩,⟨⟨Z932,(R Z4848 u78 78),Z932,Z932⟩,⟨Z1924,Z5679,Z1924,Z1924⟩,⟨(R u117 Z2737 117),Z6886,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3776,(R (R Z7696 u64 64) u128 128),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R (R (R Z7786 u64 64) u95 95) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R (R Z4891 u78 78) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1967,(R Z5750 u124 124),Z1967,Z1967⟩,⟨(R u53 Z2758 53),Z6940,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4048 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u57 Z1248 57),(R Z5176 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2166 106),Z6122,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2953 57),(R (R Z7142 u47 47) u95 95),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4470,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1481,(R Z5313 u91 91),Z1481,Z1481⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R Z6446 u64 64) u128 128),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3351,(R (R Z7319 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z706 15),(R Z4775 u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1789,(R Z5497 u91 91),Z1789,Z1789⟩,⟨Z2639,Z6765,Z2639,Z2639⟩,⟨Z3620,Z7520,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R (R Z5070 u86 86) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2002 u47 47),Z5842,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2818 53),(R Z6983 u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z251,(R Z4186 u86 86),Z251,Z251⟩,⟨Z1316,(R Z5208 u91 91),Z1316,Z1316⟩,⟨(R u106 Z2187 106),Z6186,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z3013 57),Z7191,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4594,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1520,(R Z5360 u124 124),Z1520,Z1520⟩,⟨(R (R Z2453 u79 79) u109 109),Z6540,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3417,Z7390,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z762 15),(R Z4797 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u4 Z1828 4),Z5537,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u56 Z2671 56),(R Z6802 u46 46),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3682,(R (R Z7577 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3886,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1129,(R (R Z5097 u86 86) u91 91),Z1129,Z1129⟩,⟨Z2027,(R Z5872 u124 124),Z2027,Z2027⟩,⟨(R (R u56 Z2883 56) u64 64),(R Z7034 u47 47),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨(R Z333 u79 79),Z4278,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1343,(R Z5232 u124 124),Z1343,Z1343⟩,⟨Z2226,(R Z6282 u47 47),Z2226,Z2226⟩,⟨Z3158,(R (R Z7237 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z580 68),(R Z4682 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1643 96),(R Z5409 u124 124),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2498,(R Z6662 u47 47),Z2498,Z2498⟩,⟨Z3495,Z7442,Z3495,Z3495⟩⟩,⟨⟨Z877,(R Z4820 u78 78),Z877,Z877⟩,⟨(R u68 Z1864 68),(R Z5584 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2717 u120 120) u124 124),(R (R Z6853 u47 47) u95 95),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3733,Z7650,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4006 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1177 u95 95),(R (R Z5135 u86 86) u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2065,(R (R Z6026 u64 64) u128 128),Z2065,Z2065⟩,⟨(R u121 Z2934 121),Z7076,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4342 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1415 u32 32),(R Z5282 u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2252,(R (R Z6348 u64 64) u128 128),Z2252,Z2252⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7287 u46 46) u47 47),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z4753 u78 78) u86 86) u91 91),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1706,(R Z5455 u91 91),Z1706,Z1706⟩,⟨Z2581,Z6732,Z2581,Z2581⟩,⟨Z3566,(R Z7475 u46 46),Z3566,Z3566⟩⟩,⟨⟨Z942,(R Z4854 u78 78),Z942,Z942⟩,⟨(R Z1945 u46 46),Z5693,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2741 117),Z6902,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3784,(R (R Z7727 u46 46) u47 47),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R Z4896 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1971,Z5800,Z1971,Z1971⟩,⟨(R u53 Z2762 53),Z6944,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4129 u86 86) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1279 121),(R Z5181 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2174 106),Z6142,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2979 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z440,Z4490,Z440,Z440⟩,⟨Z1498,(R Z5325 u91 91),Z1498,Z1498⟩,⟨Z2388,Z6474,Z2388,Z2388⟩,⟨Z3357,(R Z7358 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4781 u78 78) u124 124),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1803,(R (R Z5507 u91 91) u124 124),Z1803,Z1803⟩,⟨Z2648,Z6777,Z2648,Z2648⟩,⟨Z3637,(R (R Z7530 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3874,(R (R Z7836 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5079 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2008,(R Z5850 u124 124),Z2008,Z2008⟩,⟨(R u53 Z2822 53),(R Z6998 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4206,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1322,(R Z5215 u91 91),Z1322,Z1322⟩,⟨Z2198,(R Z6218 u46 46),Z2198,Z2198⟩,⟨(R u121 Z3037 121),Z7197,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4614,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1539 96),(R Z5370 u124 124),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6568 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3424,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4802 u78 78) u91 91),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1836 4),Z5553,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u56 Z2677 56),Z6816,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3689,Z7586,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3984 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1135,(R Z5103 u86 86),Z1135,Z1135⟩,⟨Z2032,Z5966,Z2032,Z2032⟩,⟨(R u57 Z2917 57),Z7042,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4294,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1353,Z5249,Z1353,Z1353⟩,⟨Z2233,Z6294,Z2233,Z2233⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z7247 u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4692,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5419 u91 91),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R Z2504 u128 128),(R Z6674 u46 46),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3530,(R Z7456 u95 95),Z3530,Z3530⟩⟩,⟨⟨Z890,(R Z4825 u78 78),Z890,Z890⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5657,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u53 Z2725 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3739,(R (R Z7666 u64 64) u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4025 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1181 u95 95),(R Z5142 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2080 u120 120),Z6042,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2939 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4361 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1432 96),(R Z5295 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2266 u42 42),Z6362,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3258 u128 128),(R (R Z7292 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4759 u78 78) u86 86),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1736 u42 42),(R Z5475 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2602,Z6738,Z2602,Z2602⟩,⟨Z3577,(R (R Z7482 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨Z966,(R Z4869 u78 78),Z966,Z966⟩,⟨(R Z1950 u46 46),Z5700,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2745 117),(R Z6914 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3791,(R (R Z7732 u64 64) u128 128),Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3839,Z7806,(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R Z4903 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1975,Z5806,Z1975,Z1975⟩,⟨(R u117 Z2787 117),Z6964,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4142 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1299,(R (R Z5190 u86 86) u124 124),Z1299,Z1299⟩,⟨(R u106 Z2178 106),Z6162,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2999,(R (R Z7172 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z466 u42 42),Z4508,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1506,(R Z5337 u124 124),Z1506,Z1506⟩,⟨Z2433,Z6496,Z2433,Z2433⟩,⟨Z3375,(R Z7365 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z719 15),(R Z4785 u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1814,Z5525,Z1814,Z1814⟩,⟨Z2661,Z6785,Z2661,Z2661⟩,⟨Z3645,(R (R Z7561 u46 46) u47 47),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3878,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1082,(R Z5086 u86 86),Z1082,Z1082⟩,⟨Z2012,Z5855,Z2012,Z2012⟩,⟨(R u117 Z2846 117),(R (R Z7006 u47 47) u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z304,Z4234,Z304,Z304⟩,⟨Z1329,(R Z5220 u91 91),Z1329,Z1329⟩,⟨Z2216,(R (R Z6232 u64 64) u128 128),Z2216,Z2216⟩,⟨(R Z3073 u64 64),(R (R Z7201 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4656,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1566,Z5389,Z1566,Z1566⟩,⟨Z2482,(R (R (R Z6600 u64 64) u95 95) u128 128),Z2482,Z2482⟩,⟨Z3462,(R Z7408 u47 47),Z3462,Z3462⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4808 u78 78) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1851 68),Z5567,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u56 Z2683 56),(R (R Z6828 u64 64) u128 128),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3719,(R (R Z7601 u46 46) u95 95),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3988 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1152,(R Z5110 u86 86),Z1152,Z1152⟩,⟨(R u56 Z2040 56),Z5986,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u57 Z2922 57),Z7058,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4304 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1365,Z5257,Z1365,Z1365⟩,⟨Z2237,Z6312,Z2237,Z2237⟩,⟨(R Z3205 u128 128),(R Z7260 u95 95),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z599,Z4702,Z599,Z599⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5429 u91 91),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6694 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3538,(R (R (R Z7460 u64 64) u95 95) u128 128),Z3538,Z3538⟩⟩,⟨⟨Z914,(R Z4843 u78 78),Z914,Z914⟩,⟨(R u117 Z1903 117),Z5674,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2731 53),(R Z6879 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3759,(R Z7683 u46 46),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4039 u78 78) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u56 Z1198 56),(R Z5159 u86 86),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6094,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2943 121),(R (R Z7106 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4376,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1450,(R Z5300 u124 124),Z1450,Z1450⟩,⟨(R u106 Z2270 106),Z6382,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3263 u95 95),Z7300,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z657,(R (R (R Z4765 u78 78) u86 86) u124 124),Z657,Z657⟩,⟨Z1750,(R Z5480 u91 91),Z1750,Z1750⟩,⟨Z2609,(R Z6745 u47 47),Z2609,Z2609⟩,⟨Z3586,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3586,Z3586⟩⟩,⟨⟨Z970,(R Z4874 u78 78),Z970,Z970⟩,⟨Z1957,Z5707,Z1957,Z1957⟩,⟨(R u117 Z2750 117),Z6925,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3803,(R (R Z7753 u64 64) u128 128),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R (R (R Z7767 u47 47) u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),(R Z4887 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1964,Z5741,Z1964,Z1964⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6933,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨Z175,(R Z4044 u78 78),Z175,Z175⟩,⟨Z1235,(R Z5172 u86 86),Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z6110,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2948 57),(R Z7128 u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4414,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1473 u61 61),(R Z5310 u124 124),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z6422,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3337,Z7305,Z3337,Z3337⟩⟩,⟨⟨Z666,(R Z4770 u78 78),Z666,Z666⟩,⟨Z1782,(R Z5493 u91 91),Z1782,Z1782⟩,⟨Z2634,Z6754,Z2634,Z2634⟩,⟨Z3595,(R (R Z7511 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1023,(R Z5064 u86 86),Z1023,Z1023⟩,⟨Z1984,Z5816,Z1984,Z1984⟩,⟨(R u56 (R u53 Z2809 53) 56),(R Z6978 u46 46),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨Z248,(R Z4166 u86 86),Z248,Z248⟩,⟨Z1311,Z5196,Z1311,Z1311⟩,⟨(R u106 Z2184 106),Z6178,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3010 57),(R Z7185 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4530,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1517,Z5356,Z1517,Z1517⟩,⟨(R (R Z2450 u79 79) u109 109),Z6526,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3412,(R (R Z7376 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z758,(R Z4793 u78 78),Z758,Z758⟩,⟨(R u4 Z1822 4),Z5531,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u56 Z2667 56),(R (R Z6792 u64 64) u128 128),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3675,Z7567,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3883,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1098,(R (R Z5093 u86 86) u91 91),Z1098,Z1098⟩,⟨Z2024,(R Z5866 u124 124),Z2024,Z2024⟩,⟨(R (R u56 Z2880 56) u64 64),(R (R Z7026 u64 64) u128 128),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨(R Z329 u79 79),Z4258,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1338,Z5228,Z1338,Z1338⟩,⟨Z2223,Z6266,Z2223,Z2223⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7220,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4672,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1571,Z5402,Z1571,Z1571⟩,⟨Z2491,Z6646,Z2491,Z2491⟩,⟨Z3471,(R (R Z7433 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z849 65),(R Z4815 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1860 68),(R Z5578 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2714 u120 120) u124 124),(R (R Z6847 u64 64) u128 128),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3727,Z7641,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4002 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1165,(R Z5131 u86 86),Z1165,Z1165⟩,⟨Z2058,Z6010,Z2058,Z2058⟩,⟨(R u121 Z2930 121),Z7071,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4322 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1403,Z5278,Z1403,Z1403⟩,⟨Z2242,(R Z6338 u47 47),Z2242,Z2242⟩,⟨Z3211,(R Z7274 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u45 (R u15 Z614 15) 45),Z4730,(R u45 (R u15 Z614 15) 45),(R u45 (R u15 Z614 15) 45)⟩,⟨(R u65 Z1692 65),(R (R Z5451 u91 91) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6710 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3546,(R (R Z7467 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨Z935,(R Z4850 u78 78),Z935,Z935⟩,⟨Z1925,Z5687,Z1925,Z1925⟩,⟨(R u117 Z2738 117),Z6899,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3778,(R (R (R Z7704 u64 64) u95 95) u128 128),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,(R (R (R Z7790 u64 64) u95 95) u128 128),(R u1 Z13 1)⟩,⟨(R u4 Z989 4),(R Z4892 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1968,Z5752,Z1968,Z1968⟩,⟨(R u53 Z2759 53),Z6941,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4122 u86 86),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u121 Z1268 121),(R Z5177 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2167 106),Z6126,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2955 57),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4478,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1495 u95 95),(R Z5315 u91 91),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R Z6458 u95 95),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3352,(R (R Z7342 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z707 15),(R Z4777 u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1790,(R Z5498 u91 91),Z1790,Z1790⟩,⟨Z2644,Z6769,Z2644,Z2644⟩,⟨Z3632,(R (R Z7521 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),(R Z5072 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2003 u47 47),(R Z5844 u124 124),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2819 53),(R Z6989 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4190,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1317,(R Z5210 u91 91),Z1317,Z1317⟩,⟨(R u106 Z2188 106),Z6190,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3014 57),(R Z7193 u95 95),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4598,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1527 96),Z5361,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2454,Z6552,Z2454,Z2454⟩,⟨Z3418,(R (R Z7391 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z765 15),(R Z4798 u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1831 4),(R Z5539 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u56 Z2672 56),(R Z6803 u47 47),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3683,Z7578,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3963 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1130,(R (R (R Z5099 u86 86) u91 91) u124 124),Z1130,Z1130⟩,⟨Z2028,Z5954,Z2028,Z2028⟩,⟨(R (R u56 Z2885 56) u64 64),(R (R (R Z7035 u47 47) u64 64) u128 128),(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨Z334,Z4286,Z334,Z334⟩,⟨Z1346,Z5233,Z1346,Z1346⟩,⟨Z2228,Z6286,Z2228,Z2228⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z7238,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4683 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1644 96),(R Z5415 u124 124),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2501 u128 128),Z6666,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3498,(R (R Z7443 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z882,(R Z4821 u78 78),Z882,Z882⟩,⟨Z1865,(R Z5585 u124 124),Z1865,Z1865⟩,⟨(R (R Z2718 u120 120) u124 124),(R (R (R Z6855 u64 64) u95 95) u128 128),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3735,(R (R Z7651 u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4008 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1178,(R Z5136 u86 86),Z1178,Z1178⟩,⟨Z2067,Z6030,Z2067,Z2067⟩,⟨(R u121 Z2936 121),Z7077,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4346 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1417 u32 32),Z5283,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2259,Z6350,Z2259,Z2259⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z7289 u46 46) u64 64) u128 128),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4754 u78 78) u86 86),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1712,(R Z5458 u91 91),Z1712,Z1712⟩,⟨Z2582,Z6733,Z2582,Z2582⟩,⟨Z3568,(R Z7476 u47 47),Z3568,Z3568⟩⟩,⟨⟨Z950,(R (R Z4856 u78 78) u124 124),Z950,Z950⟩,⟨(R Z1946 u46 46),(R Z5695 u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2742 117),(R Z6908 u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3786,(R Z7728 u46 46),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R Z4897 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1972,Z5801,Z1972,Z1972⟩,⟨(R u53 Z2763 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4130 u86 86) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1280 121),(R Z5182 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2175 106),Z6146,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7167 u46 46) u47 47),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z461,Z4494,Z461,Z461⟩,⟨(R Z1499 u95 95),Z5328,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u106 Z2391 106),Z6486,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3359,(R Z7359 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z713 15),(R Z4782 u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1805,(R Z5508 u91 91),Z1805,Z1805⟩,⟨Z2649,(R (R Z6778 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3641,(R (R Z7536 u47 47) u95 95),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3875,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1070 u86 86),(R Z5081 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2009,(R Z5851 u124 124),Z2009,Z2009⟩,⟨(R u117 Z2843 117),Z6999,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z281,Z4218,Z281,Z281⟩,⟨Z1325,(R Z5216 u91 91),Z1325,Z1325⟩,⟨(R Z2210 u47 47),(R Z6222 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3039 121),(R Z7198 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4649,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1551 u78 78) u86 86),Z5371,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6582 u95 95),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3427,(R Z7395 u47 47),Z3427,Z3427⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4804 u78 78) u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1837 4),Z5554,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u56 Z2678 56),Z6818,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3691,(R (R Z7587 u64 64) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z3985 u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1137,(R Z5106 u86 86),Z1137,Z1137⟩,⟨(R u56 Z2033 56),Z5970,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u57 Z2918 57),(R Z7050 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4301 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1358,Z5251,Z1358,Z1358⟩,⟨Z2234,Z6298,Z2234,Z2234⟩,⟨(R (R Z3183 u46 46) u61 61),(R Z7248 u95 95),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4697 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5424 u91 91),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R Z2505 u128 128),(R Z6678 u47 47),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3531,(R (R Z7457 u46 46) u95 95),Z3531,Z3531⟩⟩,⟨⟨Z899,(R Z4838 u78 78),Z899,Z899⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5660 u124 124),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u53 Z2726 53),Z6876,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3741,(R (R Z7672 u64 64) u128 128),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4026 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,(R Z5146 u86 86),Z1182,Z1182⟩,⟨(R Z2081 u120 120),Z6074,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2940 121),(R Z7086 u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4362 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5296,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2267,(R Z6366 u95 95),Z2267,Z2267⟩,⟨(R (R Z3259 u95 95) u128 128),Z7297,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z653,(R (R Z4761 u78 78) u86 86),Z653,Z653⟩,⟨(R u106 Z1743 106),(R Z5476 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2605,Z6740,Z2605,Z2605⟩,⟨Z3579,(R (R Z7483 u46 46) u47 47),Z3579,Z3579⟩⟩,⟨⟨(R Z967 u91 91),(R Z4870 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1951,Z5701,Z1951,Z1951⟩,⟨(R u117 Z2747 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3792,(R (R Z7738 u47 47) u95 95),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3840,(R (R Z7807 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R Z5057 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1976,(R Z5808 u124 124),Z1976,Z1976⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z6967 u46 46),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4146 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1300,(R (R Z5191 u86 86) u124 124),Z1300,Z1300⟩,⟨(R u106 Z2179 106),(R (R Z6166 u64 64) u128 128),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z3000 57),Z7173,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4509,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1507,Z5338,Z1507,Z1507⟩,⟨Z2435,(R Z6498 u95 95),Z2435,Z2435⟩,⟨Z3376,(R (R Z7366 u46 46) u95 95),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z722 15),(R Z4787 u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1815,Z5526,Z1815,Z1815⟩,⟨Z2662,Z6787,Z2662,Z2662⟩,⟨Z3647,(R Z7562 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3879,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,(R Z5087 u86 86),Z1087,Z1087⟩,⟨Z2014,Z5856,Z2014,Z2014⟩,⟨(R u117 Z2847 117),(R Z7007 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z310,(R Z4242 u124 124),Z310,Z310⟩,⟨Z1331,(R Z5221 u91 91),Z1331,Z1331⟩,⟨Z2219,Z6234,Z2219,Z2219⟩,⟨(R Z3074 u64 64),(R (R Z7214 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4662 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u15 Z1567 15),Z5397,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2484,(R (R Z6626 u64 64) u128 128),Z2484,Z2484⟩,⟨Z3465,Z7409,Z3465,Z3465⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1853 68),(R Z5569 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u56 Z2684 56),(R Z6836 u47 47),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3721,(R (R (R Z7604 u64 64) u95 95) u128 128),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3993 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1153,(R (R Z5112 u86 86) u124 124),Z1153,Z1153⟩,⟨(R u56 Z2044 56),Z5992,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2926 57),Z7062,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4306,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1367,Z5259,Z1367,Z1367⟩,⟨Z2238,Z6322,Z2238,Z2238⟩,⟨(R Z3206 u128 128),(R (R Z7262 u47 47) u95 95),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u15 Z602 15),(R Z4721 u124 124),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5430 u91 91),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3539,Z7462,Z3539,Z3539⟩⟩,⟨⟨(R Z915 u86 86),(R Z4844 u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u117 Z1907 117),Z5675,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3762,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4040 u78 78) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1203 u32 32),(R Z5160 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 (R u45 Z2100 45) 57),(R (R Z6098 u64 64) u128 128),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u121 Z2944 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4394,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1469 u61 61),Z5301,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u106 Z2272 106),(R Z6390 u47 47),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3317,Z7301,Z3317,Z3317⟩⟩,⟨⟨Z658,(R (R Z4766 u78 78) u86 86),Z658,Z658⟩,⟨(R u106 Z1752 106),(R Z5488 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2610,Z6746,Z2610,Z2610⟩,⟨Z3589,(R (R Z7488 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R u4 Z973 4),(R Z4875 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1959,(R Z5722 u124 124),Z1959,Z1959⟩,⟨(R u117 Z2751 117),Z6926,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3805,(R (R Z7758 u64 64) u128 128),Z3805,Z3805⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32552 ok32552)
