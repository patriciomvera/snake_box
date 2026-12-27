import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s27551 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 1026919682362613892) (lf 918829992099020846) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7047028807) (lf 1035953265466703926) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 8560009903114404757516) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 8925921324) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994319) (lf 1144040759793533030) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092016033906830) (lf 981897976518230094) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859763) (lf 972867685371379732) (lf 1859763) (lf 1859763))) (node (node (lf 7674638256168252850316) (lf 98965107179572) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1098981675520925860) (lf 119854284357676) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901719) (lf 1022399588314824718) (lf 8120901719) (lf 8120901719)) (node (lf 3178761) (lf 7674692296060883664922) (lf 3178761) (lf 3178761))) (node (node (lf 10805797005) (lf 981902375571374166) (lf 10805797005) (lf 10805797005)) (node (lf 8523341871) (lf 7600896326860307644468) (lf 8523341871) (lf 8523341871)) (node (lf 128108474179749) (lf 936839988602601510) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522875) (lf 107763951239216) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 119857371365430) (lf 2751782949) (lf 2751782949)) (node (lf 13893198019) (lf 7896125300132025040954) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 8560145011103226118156) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 8926461996) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715618958) (lf 95665833492524) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912791199888) (lf 1035945569556414550) (lf 114912791199888) (lf 114912791199888)) (node (lf 8121147479) (lf 12616957972) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836929063844724740) (lf 9060614198) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825639449) (lf 139646433427500) (lf 3825639449) (lf 3825639449)) (node (lf 1126021967331868874) (lf 124805710135316) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293455) (lf 104464342564896) (lf 3293455) (lf 3293455))) (node (node (lf 105014166282383) (lf 119855828041818) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228358177) (lf 963869284357554228) (lf 4228358177) (lf 4228358177)) (node (lf 135805189808295) (lf 101161714286648) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342663) (lf 118759604551736) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1613957) (lf 98966650789940) (lf 1613957) (lf 1613957)) (node (lf 15637749925) (lf 981896879556739148) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082829) (lf 981886981670387770) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040714415) (lf 8560009904213916385294) (lf 16040714415) (lf 16040714415))) (node (node (lf 96217938927759) (lf 918829990555516974) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318457376912) (lf 125351036895276) (lf 97318457376912) (lf 97318457376912)) (node (lf 14564352197) (lf 1144034160576266330) (lf 14564352197) (lf 14564352197)) (node (lf 1024123) (lf 84672461881366) (lf 1024123) (lf 1024123))) (node (node (lf 3825410071) (lf 1026922978682372154) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124557991190806554) (lf 837765196256067630) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122609976598687) (lf 1022405086678351898) (lf 122609976598687) (lf 122609976598687)) (node (lf 3277083) (lf 101166076067876) (lf 3277083) (lf 3277083))) (node (node (lf 8191210140627843072142) (lf 126452763656294) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13624713411) (lf 1144013269855338548) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738601) (lf 124807858061382) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490139) (lf 7969930293024530235454) (lf 3490139) (lf 3490139)))) (node (node (node (lf 598033) (lf 125354929586183) (lf 598033) (lf 598033)) (node (lf 12550758539) (lf 117658348290134) (lf 12550758539) (lf 12550758539)) (node (lf 12322920480632667160590) (lf 927853681746493516) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 811091) (lf 114358739402766) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 1144009971790233646) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286613) (lf 112157702848556) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653084887) (lf 1022395190134030348) (lf 135804653084887) (lf 135804653084887)) (node (lf 1720444884832141374) (lf 8560145016600784257046) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 50031738707979) (lf 112159112495180) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107771) (lf 1035923579323858990) (lf 8389107771) (lf 8389107771)) (node (lf 1859683) (lf 1022435873407041568) (lf 1859683) (lf 1859683)) (node (lf 3457327) (lf 103365233573926) (lf 3457327) (lf 3457327))) (node (node (lf 8338730055520019054755) (lf 95668115193900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834057990211) (lf 1035941170838618166) (lf 47834057990211) (lf 47834057990211)) (node (lf 909355) (lf 6493893502061884063756) (lf 909355) (lf 909355)) (node (lf 3539303) (lf 8560262142076933308496) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 56628540137507) (lf 95668115832878) (lf 56628540137507) (lf 56628540137507)) (node (lf 7047094345) (lf 1144039658134208566) (lf 7047094345) (lf 7047094345)) (node (lf 7584194661) (lf 7674593209172499939340) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812062219) (lf 112159112134700) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169870) (lf 10604216440) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436465225) (lf 1026933973060452430) (lf 5436465225) (lf 5436465225)) (node (lf 8389599349) (lf 1044926379994693652) (lf 8389599349) (lf 8389599349))) (node (node (lf 5570207763) (lf 1144013269854748679) (lf 5570207763) (lf 5570207763)) (node (lf 31339772698647) (lf 1035953265466703916) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901657) (lf 1022425976594284558) (lf 8120901657) (lf 8120901657)) (node (lf 3293449) (lf 999913476820959258) (lf 3293449) (lf 3293449))) (node (node (lf 10738679948) (lf 117656670568534) (lf 10738679948) (lf 10738679948)) (node (lf 69823216672815) (lf 7896125296833490157620) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003056068993060733092) (lf 16845684774) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375425) (lf 122057602596912) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 10604183606) (lf 3288670245) (lf 3288670245)) (node (lf 14698504331) (lf 918836586618650682) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 9395994636) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887797121270329483268) (lf 9060712492) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62125695688749) (lf 918833285130780716) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107619411) (lf 1144031961552912470) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 936856480001851412) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256632912558071889926) (lf 8926494774) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716906541208) (lf 810743598760230958) (lf 101716906541208) (lf 101716906541208)) (node (lf 9224371956382669815962) (lf 124807857881108) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277077) (lf 118757993938976) (lf 3277077) (lf 3277077))) (node (node (lf 105014032031895) (lf 1144034161046044762) (lf 105014032031895) (lf 105014032031895)) (node (lf 4094107697) (lf 981883683135504436) (lf 4094107697) (lf 4094107697)) (node (lf 9076843046387410583718) (lf 1130531062167699512) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457359) (lf 127555697705016) (lf 3457359) (lf 3457359)))) (node (node (node (lf 319495) (lf 10603642887) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 112160790249548) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 1035930176393625658) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454063665) (lf 7674593210272011567118) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113810124955787) (lf 981880385338818606) (lf 113810124955787) (lf 113810124955787)) (node (lf 3959857203) (lf 8321941548) (lf 3959857203) (lf 3959857203)) (node (lf 16376332498) (lf 125352647983204) (lf 16376332498) (lf 16376332498)) (node (lf 2089211) (lf 8560009908611962896406) (lf 2089211) (lf 2089211))) (node (node (lf 5972893717) (lf 102263641997370) (lf 5972893717) (lf 5972893717)) (node (lf 103916399648939) (lf 7896125293534955274286) (lf 103916399648939) (lf 103916399648939)) (node (lf 1004422578034032798) (lf 1022431474957811738) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260709) (lf 7674728330355460833316) (lf 3260709) (lf 3260709))) (node (node (lf 270353) (lf 9060679792) (lf 270353) (lf 270353)) (node (lf 55530505150531) (lf 1035930175722176566) (lf 55530505150531) (lf 55530505150531)) (node (lf 15638249700) (lf 124808529150032) (lf 15638249700) (lf 15638249700)) (node (lf 3408225) (lf 122058542121022) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1106053) (lf 10604290160) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 119857371545690) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858267791) (lf 963882478765523020) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023669) (lf 14899331086) (lf 2023669) (lf 2023669))) (node (node (lf 5436088337) (lf 918833289090400308) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025198314593337380) (lf 1026933971449659436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 1022405085738827788) (lf 135804250415255) (lf 135804250415255)) (node (lf 1148555360443678942) (lf 8560262110191096102934) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10671579275) (lf 963883579015348302) (lf 10671579275) (lf 10671579275)) (node (lf 4094074925) (lf 1144009971320356910) (lf 4094074925) (lf 4094074925)) (node (lf 1892579) (lf 1022408385884373028) (lf 1892579) (lf 1892579)) (node (lf 3473717) (lf 114360350015526) (lf 3473717) (lf 3473717))) (node (node (lf 55528894341157) (lf 112160789856300) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 1144027563506122806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133264657432618) (lf 738667307118788620) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457387) (lf 13959397456) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 88859811120685952419553286) (lf 98966650617908) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107537483) (lf 1144040757645852726) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 792710506405560332) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476770955) (lf 119855693643820) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155279) (lf 95661135872044) (lf 105015240155279) (lf 105015240155279)) (node (lf 7583965261) (lf 9371981930616901648462) (lf 7583965261) (lf 7583965261)) (node (lf 8389566517) (lf 96763197653012) (lf 8389566517) (lf 8389566517))) (node (node (lf 5570256915) (lf 113258623778870) (lf 5570256915) (lf 5570256915)) (node (lf 93696104703966975552176150) (lf 1144039658134208556) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1794139) (lf 124809469083662) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 127553684439066) (lf 3244301) (lf 3244301))) (node (node (lf 12617777292) (lf 117656804851798) (lf 12617777292) (lf 12617777292)) (node (lf 140200551866527) (lf 918833288083767348) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731273252903) (lf 124806381666352) (lf 57731273252903) (lf 57731273252903)) (node (lf 3547567) (lf 8560136028093227171896) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 10604306437) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 927843788423544890) (lf 7046832169) (lf 7046832169)) (node (lf 51132458688525) (lf 8412643141396086767674) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523735119) (lf 1044913185855012878) (lf 8523735119) (lf 8523735119))) (node (node (lf 918813498284261508) (lf 139647037456428) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7583703085) (lf 1026919677798285356) (lf 7583703085) (lf 7583703085)) (node (lf 1794259) (lf 1035947768579670106) (lf 1794259) (lf 1794259)) (node (lf 17114783975) (lf 13959299092) (lf 17114783975) (lf 17114783975))) (node (node (lf 711652314142883974) (lf 918836587625283642) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416516248) (lf 95665565122606) (lf 12416516248) (lf 12416516248)) (node (lf 8389369933) (lf 127558583386132) (lf 8389369933) (lf 8389369933)) (node (lf 3211543) (lf 14899478560) (lf 3211543) (lf 3211543))) (node (node (lf 122608365592731) (lf 125353252028516) (lf 122608365592731) (lf 122608365592731)) (node (lf 1441185969646010416) (lf 1026919679409291316) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 66527500755045) (lf 1022431477239513148) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424599) (lf 107764756545596) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1368199) (lf 112160790339660) (lf 1368199) (lf 1368199)) (node (lf 3020251147) (lf 1026933975342153806) (lf 3020251147) (lf 3020251147)) (node (lf 1062963875027697804) (lf 102262635364410) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974965) (lf 8560117990604973473806) (lf 974965) (lf 974965))) (node (node (lf 7600770206283894702214) (lf 1035923580867362862) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550840499) (lf 1026922976333217836) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 126451891175526) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675347548) (lf 7969786155846221561878) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805780631) (lf 102263642095674) (lf 10805780631) (lf 10805780631)) (node (lf 9224227824150620029098) (lf 927837188266770478) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241853521) (lf 1022407286104293408) (lf 6241853521) (lf 6241853521)) (node (lf 3260711) (lf 127554355527716) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 9060712560) (lf 1335331) (lf 1335331)) (node (lf 13758931139) (lf 963882476215304246) (lf 13758931139) (lf 13758931139)) (node (lf 15638233256) (lf 15235530844) (lf 15638233256) (lf 15638233256)) (node (lf 3375461) (lf 114362363281476) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1187973) (lf 10604216325) (lf 1187973) (lf 1187973)) (node (lf 90671650296583557193433100) (lf 1035953269224816740) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122609439694991) (lf 112158240014412) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007219) (lf 972859988789870612) (lf 2007219) (lf 2007219))) (node (node (lf 11879456911) (lf 981883683873701940) (lf 11879456911) (lf 11879456911)) (node (lf 103915996995749) (lf 113258019799084) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804116066455) (lf 1022418279878557708) (lf 135804116066455) (lf 135804116066455)) (node (lf 9408965512754617893054) (lf 14899396630) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14698111123) (lf 113257214492677) (lf 14698111123) (lf 14698111123)) (node (lf 12685107381) (lf 918833285130797108) (lf 12685107381) (lf 12685107381)) (node (lf 64328745951333) (lf 1022425978070679588) (lf 64328745951333) (lf 64328745951333)) (node (lf 3473719) (lf 127554489745446) (lf 3473719) (lf 3473719))) (node (node (lf 88255274414894044026257412) (lf 125354929586220) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023109831) (lf 117655797940278) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941707) (lf 9395404812) (lf 1941707) (lf 1941707)) (node (lf 3408241) (lf 14496268376) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 1035920284480454790) (lf 102265185058870) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893214411) (lf 8322482230) (lf 13893214411) (lf 13893214411)) (node (lf 8389500973) (lf 101164465455116) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624270987) (lf 126452763508780) (lf 13624270987) (lf 13624270987)) (node (lf 105015105872015) (lf 981880382318559276) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553901283135817486237712) (lf 1144027563506466894) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007221) (lf 12348489748) (lf 2007221) (lf 2007221))) (node (node (lf 12013756563) (lf 119855827861558) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 8053981228) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584816600607743361050) (lf 124804636262420) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162383) (lf 96767761055776) (lf 3162383) (lf 3162383))) (node (node (lf 122606352326811) (lf 1026940570868416602) (lf 122606352326811) (lf 122606352326811)) (node (lf 139650796044446) (lf 927840486801653812) (lf 139650796044446) (lf 139650796044446)) (node (lf 135805726957799) (lf 11812167728) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162439) (lf 107764488110136) (lf 3162439) (lf 3162439)))) (node (node (node (lf 303109) (lf 10603560967) (lf 303109) (lf 303109)) (node (lf 12416524455) (lf 102265185599546) (lf 12416524455) (lf 12416524455)) (node (lf 59929625468941) (lf 8486466146488078221370) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911055) (lf 7674539167076483022862) (lf 16040911055) (lf 16040911055))) (node (node (lf 9961593089371192508422) (lf 95666571755566) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318457376912) (lf 112155286749228) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134467) (lf 119854821408858) (lf 14430134467) (lf 14430134467)) (node (lf 13872496543863466164312) (lf 753684) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 963857191810515078) (lf 963872583899070522) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 94905178124558541550665770) (lf 8043618181331607306286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202699612367) (lf 1022431474689376278) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326231) (lf 999895885305741348) (lf 3326231) (lf 3326231))) (node (node (lf 122608365592719) (lf 1144039658604183652) (lf 122608365592719) (lf 122608365592719)) (node (lf 1597507) (lf 98964368916532) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 1044959920871243838) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359067) (lf 12617220156) (lf 3359067) (lf 3359067)))) (node (node (node (lf 598023) (lf 119857371717722) (lf 598023) (lf 598023)) (node (lf 11745452195) (lf 113260301877326) (lf 11745452195) (lf 11745452195)) (node (lf 44535523106831) (lf 1144016568390221882) (lf 44535523106831) (lf 44535523106831)) (node (lf 1007735) (lf 103363622961166) (lf 1007735) (lf 1007735))) (node (node (lf 1140973581) (lf 95666572296238) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 927853678659469356) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419557713788950) (lf 8322482288) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 114852565098911132447113276) (lf 8560117995003019984918) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14563942553) (lf 981896878013235276) (lf 14563942553) (lf 14563942553)) (node (lf 9224227823600260169882) (lf 981880383795314734) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 193520221225040) (lf 1022420480244023328) (lf 193520221225040) (lf 193520221225040)) (node (lf 3440941) (lf 96768163708966) (lf 3440941) (lf 3440941))) (node (node (lf 11476967587) (lf 9060712568) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878448541828) (lf 112158508154934) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 893003) (lf 1818723) (lf 893003) (lf 893003)) (node (lf 3359079) (lf 122059078991942) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1384593) (lf 95666437472300) (lf 1384593) (lf 1384593)) (node (lf 1433647) (lf 1144039660281905252) (lf 1433647) (lf 1433647)) (node (lf 8191291231262545068174) (lf 1144026463994839116) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056419) (lf 828750296124751892) (lf 2056419) (lf 2056419))) (node (node (lf 14026940557) (lf 98964972896308) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 117655261069356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 124809469067276) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3416479) (lf 8560036932408750424090) (lf 3416479) (lf 3416479))) (node (node (lf 102815008776339) (lf 113258624122958) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341807) (lf 1026919677798301748) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076771388835266596) (lf 1044959919126413348) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391803) (lf 8560118009296671146032) (lf 3391803) (lf 3391803))) (node (node (lf 810740302977712260) (lf 10604216364) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1035945575865442438) (lf 119854284357686) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1958091) (lf 82472767504396) (lf 1958091) (lf 1958091)) (node (lf 3359091) (lf 15570108508) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155655) (lf 3375481) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 927837191353778222) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 125351842578486) (lf 5436416069) (lf 5436416069)) (node (lf 1663147) (lf 87970325725196) (lf 1663147) (lf 1663147))) (node (node (lf 1812045835) (lf 9060139052) (lf 1812045835) (lf 1812045835)) (node (lf 34637770743823) (lf 10604183664) (lf 34637770743823) (lf 34637770743823)) (node (lf 1712209) (lf 981897976786665550) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 1044925280483049492) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 98964972994612) (lf 1204243) (lf 1204243)) (node (lf 31339772796951) (lf 119854821228588) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973401625) (lf 1022405085873045518) (lf 5973401625) (lf 5973401625)) (node (lf 3211529) (lf 103364428267546) (lf 3211529) (lf 3211529))) (node (node (lf 12684894363) (lf 1026938371710943318) (lf 12684894363) (lf 12684894363)) (node (lf 34638576148527) (lf 837768494790950964) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041039229124) (lf 1022431475763118118) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211583) (lf 108863462883376) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 3288670247) (lf 125354929586230) (lf 3288670247) (lf 3288670247)) (node (lf 14698537163) (lf 8043699252721969889338) (lf 14698537163) (lf 14698537163)) (node (lf 7584211047) (lf 104463000387596) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887652990688889487364) (lf 8053424135) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 1144009971319816236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027440272) (lf 1035945570361720918) (lf 14027440272) (lf 14027440272)) (node (lf 8121147447) (lf 104459779162132) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243022085866012676) (lf 8926462006) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8120639541) (lf 139646433460268) (lf 8120639541) (lf 8120639541)) (node (lf 1126021967331868826) (lf 124806381305876) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178773) (lf 107762877497376) (lf 3178773) (lf 3178773))) (node (node (lf 122606352326799) (lf 119855693889626) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228325425) (lf 963869284625989684) (lf 4228325425) (lf 4228325425)) (node (lf 9076870068535266394310) (lf 124806918537272) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457357) (lf 1044936275599786040) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1105927) (lf 98966650806324) (lf 1105927) (lf 1105927)) (node (lf 12416589993) (lf 1035940075085283404) (lf 12416589993) (lf 12416589993)) (node (lf 112713566560397) (lf 9371927876426256826426) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 87970459942926) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113810124972175) (lf 927837189676056622) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879645328) (lf 126450682740780) (lf 11879645328) (lf 11879645328)) (node (lf 16443449541) (lf 1035953266674679908) (lf 16443449541) (lf 16443449541)) (node (lf 1040507) (lf 6789122477532624715798) (lf 1040507) (lf 1040507))) (node (node (lf 5972893719) (lf 102262098051077) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559987) (lf 837765196524503086) (lf 105016045559987) (lf 105016045559987)) (node (lf 140202699579551) (lf 1022407285701640218) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178789) (lf 103365099356196) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140077751713934) (lf 126452763689062) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13624729795) (lf 918836583665713206) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642313) (lf 124809469542470) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539291) (lf 936853182272372798) (lf 3539291) (lf 3539291)))) (node (node (node (lf 598041) (lf 125354929872996) (lf 598041) (lf 598041)) (node (lf 837765199679471754) (lf 117658348355670) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912858300559) (lf 9371873843126332932172) (lf 114912858300559) (lf 114912858300559)) (node (lf 811059) (lf 118756785979406) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 98964972421172) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 112158239719468) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 124803965157388) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884832075838) (lf 104463671476246) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1270046982567772170) (lf 112159112527948) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 33539064504365) (lf 1035923580129165358) (lf 33539064504365) (lf 33539064504365)) (node (lf 827491) (lf 124805307924512) (lf 827491) (lf 827491)) (node (lf 3522863) (lf 8560145025396877279270) (lf 3522863) (lf 3522863))) (node (node (lf 1351717) (lf 98966650126380) (lf 1351717) (lf 1351717)) (node (lf 56630151012419) (lf 113257214492726) (lf 56630151012419) (lf 56630151012419)) (node (lf 811083) (lf 7674485122781442850828) (lf 811083) (lf 811083)) (node (lf 3260777) (lf 118761215164496) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 286731) (lf 3473785) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 98966650142772) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047159881) (lf 126451354222646) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 8560036924712169029644) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885902347) (lf 113258623778860) (lf 2885902347) (lf 2885902347)) (node (lf 97318524510351) (lf 139648580960376) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434569) (lf 1035941171509903438) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121131109) (lf 11140382740) (lf 8121131109) (lf 8121131109))) (node (node (lf 1812127763) (lf 102263507337270) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 125351842578476) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900403601495359512) (lf 936826794463068174) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3326217) (lf 114359544709146) (lf 3326217) (lf 3326217))) (node (node (lf 12617777306) (lf 117655261069319) (lf 12617777306) (lf 12617777306)) (node (lf 11732696719070832541742) (lf 8043699249423435006004) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 9003074083391570215076) (lf 936845486160740400) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 11811913776) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 10604216374) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 918836586887086138) (lf 1679437) (lf 1679437)) (node (lf 8523735143) (lf 14899314700) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731940491) (lf 139646432804869) (lf 9731940491) (lf 9731940491)) (node (lf 3288719401) (lf 927840484519739436) (lf 3288719401) (lf 3288719401)) (node (lf 6107586627) (lf 117656066654294) (lf 6107586627) (lf 6107586627)) (node (lf 7986798679) (lf 972886377069330452) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777027746147745798) (lf 9060712502) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416614568) (lf 837765192095285294) (lf 12416614568) (lf 12416614568)) (node (lf 6241869901) (lf 124808529051668) (lf 6241869901) (lf 6241869901)) (node (lf 3293461) (lf 122056528855072) (lf 3293461) (lf 3293461))) (node (node (lf 122606218076311) (lf 1035953267547095140) (lf 122606218076311) (lf 122606218076311)) (node (lf 4094107681) (lf 9371927873127721943092) (lf 4094107681) (lf 4094107681)) (node (lf 9076870067985174806694) (lf 12348842040) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178833) (lf 7674701321951836094524) (lf 3178833) (lf 3178833)))) (node (node (node (lf 581639) (lf 10604306486) (lf 581639) (lf 581639)) (node (lf 3154485291) (lf 1144026466142371916) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 1035930176930496570) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992464) (lf 91268994875406) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113811198697611) (lf 1026916381478387758) (lf 113811198697611) (lf 113811198697611)) (node (lf 3959873587) (lf 139646432886828) (lf 3959873587) (lf 3959873587)) (node (lf 134154915823812) (lf 1144039658134306916) (lf 134154915823812) (lf 134154915823812)) (node (lf 2056411) (lf 87970996813846) (lf 2056411) (lf 2056411))) (node (node (lf 3825475609) (lf 102263507845178) (lf 3825475609) (lf 3825475609)) (node (lf 103916399648923) (lf 918829989012013102) (lf 103916399648923) (lf 103916399648923)) (node (lf 1144036915530088606) (lf 124804905271322) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3309861) (lf 114360215797796) (lf 3309861) (lf 3309861))) (node (node (lf 10805829785) (lf 8322416645) (lf 10805829785) (lf 10805829785)) (node (lf 11953832472922519257092) (lf 102262098051126) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108541542568) (lf 124809469624400) (lf 128108541542568) (lf 128108541542568)) (node (lf 3473761) (lf 12751437886) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1187975) (lf 10604306544) (lf 1187975) (lf 1187975)) (node (lf 33538393350157) (lf 119857371611226) (lf 33538393350157) (lf 33538393350157)) (node (lf 131406606508239) (lf 9371909871923351961676) (lf 131406606508239) (lf 131406606508239)) (node (lf 2056437) (lf 127552879132686) (lf 2056437) (lf 2056437))) (node (node (lf 5436219409) (lf 927840488210939956) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 1035941170838618156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 1022407284762116108) (lf 118211661586583) (lf 118211661586583)) (node (lf 1148555360443678910) (lf 118757322850326) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12550660251) (lf 981897977524863054) (lf 12550660251) (lf 12550660251)) (node (lf 8389107765) (lf 1144009971320422446) (lf 8389107765) (lf 8389107765)) (node (lf 1859779) (lf 1022413883442593828) (lf 1859779) (lf 1859779)) (node (lf 3522869) (lf 118758396592166) (lf 3522869) (lf 3522869))) (node (node (lf 88253503491431971867082756) (lf 113260301500460) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 981902372551442486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958125) (lf 936825693675880460) (lf 1958125) (lf 1958125)) (node (lf 3539307) (lf 14899871824) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 98966650683444) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107553867) (lf 8053981238) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 96766418878476) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624254603) (lf 119855827861548) (lf 13624254603) (lf 13624254603)) (node (lf 131404458762415) (lf 918829986595848236) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843418129) (lf 113257751642190) (lf 62127843418129) (lf 62127843418129)) (node (lf 7852564533) (lf 122057602236436) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403111059) (lf 117656670355510) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730988573316399126) (lf 126451354222636) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696388745191374922) (lf 1044959917650018318) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3260685) (lf 8560027928508030550048) (lf 3260685) (lf 3260685))) (node (node (lf 88521357615255) (lf 117656804884566) (lf 88521357615255) (lf 88521357615255)) (node (lf 140200551768223) (lf 918833288352202804) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563847118798918) (lf 1044959919931719728) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195205) (lf 103366441533496) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 8925839367) (lf 1089541) (lf 1089541)) (node (lf 7046897705) (lf 1035930179480633402) (lf 7046897705) (lf 7046897705)) (node (lf 44535388872717) (lf 8486430117691059191866) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 9529622542) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171471) (lf 810743599364210734) (lf 1171471) (lf 1171471)) (node (lf 7583703081) (lf 98964099989548) (lf 7583703081) (lf 7583703081)) (node (lf 1728707) (lf 1035947769116541018) (lf 1728707) (lf 1728707)) (node (lf 17114783959) (lf 1044953867785797652) (lf 17114783959) (lf 17114783959))) (node (node (lf 7895918115861830975622) (lf 927843786745823290) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716906541208) (lf 7527109347266800336942) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610245099727) (lf 138004279394324) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227927) (lf 127554087092256) (lf 3227927) (lf 3227927))) (node (node (lf 105014031999119) (lf 125352379449351) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441185969646010400) (lf 1035926878395613236) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 66528037642343) (lf 124807186972732) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473751) (lf 108864268189756) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1630343) (lf 113260301951054) (lf 1630343) (lf 1630343)) (node (lf 3154468899) (lf 1035941174596911182) (lf 3154468899) (lf 3154468899)) (node (lf 1062962225558880396) (lf 102262903799866) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958563) (lf 101164599672846) (lf 958563) (lf 958563))) (node (node (lf 7600842263877932630150) (lf 95666438012974) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12148170915) (lf 1035930175722176556) (lf 12148170915) (lf 12148170915)) (node (lf 48934106587159) (lf 126452159610982) (lf 48934106587159) (lf 48934106587159)) (node (lf 14020088513050675347516) (lf 96767089967126) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12416393367) (lf 1144016568994218042) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029082) (lf 927837189072076846) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241853473) (lf 1022408385615937568) (lf 6241853473) (lf 6241853473)) (node (lf 3309863) (lf 6789194543922755797030) (lf 3309863) (lf 3309863))) (node (node (lf 2617548835) (lf 139646903238768) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 1026932871938015286) (lf 125907840311491) (lf 125907840311491)) (node (lf 909421) (lf 127558583386204) (lf 909421) (lf 909421)) (node (lf 3391845) (lf 127556503011396) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1253509) (lf 10604290172) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 125354929684580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609439662223) (lf 112158508449868) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023651) (lf 1044917583901540372) (lf 2023651) (lf 2023651))) (node (node (lf 14026940559) (lf 1026919677798285319) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447589) (lf 1144027563506122796) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571270) (lf 1022421578413490188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 127553416003606) (lf 3227907) (lf 3227907))) (node (node (lf 12550627467) (lf 113258624057422) (lf 12550627467) (lf 12550627467)) (node (lf 12685099188) (lf 927840484519755828) (lf 12685099188) (lf 12685099188)) (node (lf 57731139018789) (lf 936838889090973732) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522871) (lf 7010591507102250238000) (lf 3522871) (lf 3522871))) (node (node (lf 88255274414894044227608580) (lf 126454441230380) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 963883583311200390) (lf 117656066375734) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1941675) (lf 5903633720499123699724) (lf 1941675) (lf 1941675)) (node (lf 3441009) (lf 14899937368) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 1035923583082487942) (lf 112160789856310) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13758980291) (lf 139646433427510) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 7674692288364302270476) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476885643) (lf 8926396460) (lf 11476885643) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 1026916379263352876) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858316945) (lf 1144027563506499662) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023543) (lf 936852081955274772) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 125353251864630) (lf 14161240211) (lf 14161240211)) (node (lf 3825655849) (lf 8322416684) (lf 3825655849) (lf 3825655849)) (node (lf 12765696388194831515674) (lf 124804904730644) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211535) (lf 828750298540867616) (lf 3211535) (lf 3211535))) (node (node (lf 88521357582479) (lf 1035947769988956250) (lf 88521357582479) (lf 88521357582479)) (node (lf 139650795946142) (lf 927840487338524724) (lf 139650795946142) (lf 139650795946142)) (node (lf 131407277777095) (lf 16845766704) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211591) (lf 108863999754296) (lf 3211591) (lf 3211591)))) (node (node (node (lf 565253) (lf 10604306476) (lf 565253) (lf 565253)) (node (lf 15637749927) (lf 1144016570537721914) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947140) (lf 963872582355566650) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911023) (lf 6493974567954688507918) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723237347941498886) (lf 837765197128482862) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879694504) (lf 113254932594732) (lf 11879694504) (lf 11879694504)) (node (lf 14430134419) (lf 119855089844314) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543863466164280) (lf 1818644) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1253401) (lf 981886982274367546) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 8412553062806469427246) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245034143) (lf 124804636835862) (lf 122610245034143) (lf 122610245034143)) (node (lf 3162395) (lf 96768029491236) (lf 3162395) (lf 3162395))) (node (node (lf 7010483411371519295630) (lf 1144039658738401380) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4765294659) (lf 1144013269855240244) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227529) (lf 15235268670) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391835) (lf 14899707964) (lf 3391835) (lf 3391835)))) (node (node (node (lf 335877) (lf 119857371734106) (lf 335877) (lf 335877)) (node (lf 12550791339) (lf 1144027565653999694) (lf 12550791339) (lf 12550791339)) (node (lf 12322920481182758551622) (lf 8043708269816829296716) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 974947) (lf 8560145012202737745934) (lf 974947) (lf 974947))) (node (node (lf 2214731791) (lf 95665833492485) (lf 2214731791) (lf 2214731791)) (node (lf 837768498751226002) (lf 963882476215304236) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610110882003) (lf 139646433427568) (lf 122610110882003) (lf 122610110882003)) (node (lf 2089087) (lf 101165136543766) (lf 2089087) (lf 2089087))) (node (node (lf 14564139161) (lf 1026932874152804428) (lf 14564139161) (lf 14564139161)) (node (lf 1548349) (lf 981880384332185646) (lf 1548349) (lf 1548349)) (node (lf 193520221224992) (lf 1022421579755667488) (lf 193520221224992) (lf 193520221224992)) (node (lf 3457325) (lf 8560118003799113007142) (lf 3457325) (lf 3457325))) (node (node (lf 12013838499) (lf 139646903238776) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1144026463994478646) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 2056414) (lf 892971) (lf 892971)) (node (lf 3408231) (lf 13288308806) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1384601) (lf 95666571690028) (lf 1384601) (lf 1384601)) (node (lf 26941189349415) (lf 126454441312358) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781587041621250719886) (lf 1144026463994871884) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056403) (lf 87967104499732) (lf 2056403) (lf 2056403))) (node (node (lf 11879587985) (lf 98965107114036) (lf 11879587985) (lf 11879587985)) (node (lf 1098981675520925874) (lf 117656066375724) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9076798002144061472918) (lf 1044959917515800588) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3514795) (lf 96767358402586) (lf 3514795) (lf 3514795))) (node (node (lf 102815008776331) (lf 113258624155726) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341883) (lf 98964100005940) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132933) (lf 16845668388) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440955) (lf 101166881374256) (lf 3440955) (lf 3440955))) (node (node (lf 1026913085091496068) (lf 139648580960300) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4899528773) (lf 119854821228598) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 6493974566855176880140) (lf 1958059) (lf 1958059)) (node (lf 3391859) (lf 15571075176) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 286727) (lf 3408249) (lf 286727) (lf 286727)) (node (lf 30239724216359) (lf 1026916383156109358) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047028805) (lf 125352379449398) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023323630321834) (lf 7674584201973245181964) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2885787659) (lf 102263507337260) (lf 2885787659) (lf 2885787659)) (node (lf 34637770711055) (lf 10604216432) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436465229) (lf 8486529207877977800782) (lf 5436465229) (lf 5436465229)) (node (lf 9224480056518695862450) (lf 11006148628) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1543675923) (lf 98965107212340) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930791) (lf 119855089664044) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426882121) (lf 1022408384407977998) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 8560145018799807512602) (lf 3227913) (lf 3227913))) (node (node (lf 12684845197) (lf 1035945571099918422) (lf 12684845197) (lf 12684845197)) (node (lf 69823216705591) (lf 837768495059386420) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074085041039229092) (lf 124805710577702) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244351) (lf 114361021104176) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 126454441230390) (lf 3825541159) (lf 3825541159)) (node (lf 13893197963) (lf 8486421110491804434490) (lf 13893197963) (lf 13893197963)) (node (lf 8523751535) (lf 108861046964236) (lf 8523751535) (lf 8523751535))) (node (node (lf 9887797105876965343236) (lf 9060679724) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450033) (lf 98959670804524) (lf 1450033) (lf 1450033)) (node (lf 14027423888) (lf 117655798153302) (lf 14027423888) (lf 14027423888)) (node (lf 8523800679) (lf 1044939574134423572) (lf 8523800679) (lf 8523800679))) (node (node (lf 1243022086067363844) (lf 8053506055) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 8120639513) (lf 810743594062610478) (lf 8120639513) (lf 8120639513)) (node (lf 1126021967331803290) (lf 124806918242324) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195157) (lf 108862389141536) (lf 3195157) (lf 3195157))) (node (node (lf 122608365609119) (lf 119855828107354) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228325409) (lf 981883682330198068) (lf 4228325409) (lf 4228325409)) (node (lf 9076870068535266394278) (lf 101163324899384) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359055) (lf 12348784696) (lf 3359055) (lf 3359055)))) (node (node (node (lf 122887) (lf 10603642885) (lf 122887) (lf 122887)) (node (lf 15637815465) (lf 112160790151244) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323589) (lf 8486529196882861523002) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856716849) (lf 7674584203072756809742) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 113811198713999) (lf 927837189810274350) (lf 113811198713999) (lf 113811198713999)) (node (lf 1466419) (lf 7516635180) (lf 1466419) (lf 1466419)) (node (lf 134154915823812) (lf 1035953266943115364) (lf 134154915823812) (lf 134154915823812)) (node (lf 1007707) (lf 7969714098252183502870) (lf 1007707) (lf 1007707))) (node (node (lf 2214797333) (lf 102263507779642) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559979) (lf 9371783754641110941742) (lf 105016045559979) (lf 105016045559979)) (node (lf 140202699514015) (lf 1022420479841370138) (lf 140202699514015) (lf 140202699514015)) (node (lf 3195173) (lf 7674701308757696561188) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 126452897906790) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 981886979388424246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642281) (lf 1044959921408114758) (lf 66528037642281) (lf 66528037642281)) (node (lf 3318163) (lf 114361960628286) (lf 3318163) (lf 3318163)))) (node (node (node (lf 598057) (lf 126454441484390) (lf 598057) (lf 598057)) (node (lf 24741897609229) (lf 1144031963700510806) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609573945543) (lf 963882477960216652) (lf 122609573945543) (lf 122609573945543)) (node (lf 679987) (lf 122055320895502) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 98965106638900) (lf 5435957261) (lf 5435957261)) (node (lf 33538661720085) (lf 112158508154924) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415303) (lf 1022399588180606988) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310388959) (lf 108861718052886) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1270064574753816586) (lf 112159246745676) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 68723570860085) (lf 95665565597742) (lf 68723570860085) (lf 68723570860085)) (node (lf 843875) (lf 124809469231136) (lf 843875) (lf 843875)) (node (lf 3309873) (lf 104464745218086) (lf 3309873) (lf 3309873))) (node (node (lf 29140078338083) (lf 10603642924) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630687948871) (lf 113257751363638) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 78074720927756) (lf 811051) (lf 811051)) (node (lf 3359083) (lf 122059750080592) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548875) (lf 3506553) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 927840489888661556) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 126451891093558) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 7674638245168773726220) (lf 7584194637) (lf 7584194637))) (node (node (lf 9597722763) (lf 113258757996588) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155303) (lf 139648580960380) (lf 105015240155303) (lf 105015240155303)) (node (lf 7583965263) (lf 1035941172046774350) (lf 7583965263) (lf 7583965263)) (node (lf 8121131061) (lf 936845484885409812) (lf 8121131061) (lf 8121131061))) (node (node (lf 5570224147) (lf 102263641554998) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407855654) (lf 125352379449388) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384921) (lf 1022431474152505358) (lf 14564384921) (lf 14564384921)) (node (lf 3178765) (lf 10335518746) (lf 3178765) (lf 3178765))) (node (node (lf 103364831690892) (lf 117656804786262) (lf 103364831690892) (lf 103364831690892)) (node (lf 105015911243935) (lf 8412634130898297126964) (lf 105015911243935) (lf 105015911243935)) (node (lf 1892455) (lf 1022431476434206768) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 14899609648) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 139648580960310) (lf 7046766629) (lf 7046766629)) (node (lf 44535388921869) (lf 9371864826031473524794) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927759) (lf 127552744914956) (lf 7449927759) (lf 7449927759))) (node (node (lf 13758472331) (lf 139646903238700) (lf 13758472331) (lf 13758472331)) (node (lf 3288719377) (lf 963869282075574316) (lf 3288719377) (lf 3288719377)) (node (lf 6107586579) (lf 1026940569324912730) (lf 6107586579) (lf 6107586579)) (node (lf 7986798647) (lf 1044943972181000212) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546404981246148614) (lf 139646903238710) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416614552) (lf 918829986595913774) (lf 12416614552) (lf 12416614552)) (node (lf 8389369947) (lf 15234465812) (lf 8389369947) (lf 8389369947)) (node (lf 3326229) (lf 1044923081460252704) (lf 3326229) (lf 3326229))) (node (node (lf 105014032031887) (lf 125353251962980) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094042145) (lf 1026919678603984948) (lf 4094042145) (lf 4094042145)) (node (lf 1908841) (lf 12349038648) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 8560145037491505184828) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1171591) (lf 102265185673274) (lf 1171591) (lf 1171591)) (node (lf 3020251171) (lf 963883580558852174) (lf 3020251171) (lf 3020251171)) (node (lf 1062963875027697860) (lf 1035930177198932026) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13577312605488510992432) (lf 7674638246268285353998) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 113811198828687) (lf 1026916381612605486) (lf 113811198828687) (lf 113811198828687)) (node (lf 3959840803) (lf 918836583665713196) (lf 3959840803) (lf 3959840803)) (node (lf 16376283332) (lf 125352648048740) (lf 16376283332) (lf 16376283332)) (node (lf 2056379) (lf 91269531746326) (lf 2056379) (lf 2056379))) (node (node (lf 5972959257) (lf 102263642062906) (lf 5972959257) (lf 5972959257)) (node (lf 105015911276699) (lf 8412643134799017001006) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144036915530023070) (lf 1044959918455324698) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3162407) (lf 11006607396) (lf 3162407) (lf 3162407))) (node (node (lf 10805829777) (lf 8926494832) (lf 10805829777) (lf 10805829777)) (node (lf 97926681079912863791333380) (lf 102262634922038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108541542568) (lf 1044959922079203408) (lf 128108541542568) (lf 128108541542568)) (node (lf 3490145) (lf 14899724350) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1253511) (lf 10604290168) (lf 1253511) (lf 1253511)) (node (lf 33538124849165) (lf 119857371643994) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609573945487) (lf 981896876469731404) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007267) (lf 720658405899026452) (lf 2007267) (lf 2007267))) (node (node (lf 9731956877) (lf 927840488345157684) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447603) (lf 113257214492716) (lf 103916265447603) (lf 103916265447603)) (node (lf 122609976533143) (lf 1022408384273760268) (lf 122609976533143) (lf 122609976533143)) (node (lf 1148555360443547838) (lf 122055857766422) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14698143899) (lf 1026933973664432206) (lf 14698143899) (lf 14698143899)) (node (lf 8389107757) (lf 1144009971320455214) (lf 8389107757) (lf 8389107757)) (node (lf 1859747) (lf 1022418281489170468) (lf 1859747) (lf 1859747)) (node (lf 3408183) (lf 122056931508262) (lf 3408183) (lf 3408183))) (node (node (lf 88255274378863047984037892) (lf 117658348077100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486173379) (lf 1026938369496236086) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941731) (lf 972854491231715340) (lf 1941731) (lf 1941731)) (node (lf 3285391) (lf 127557308317776) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 783718705347707014) (lf 98966650716212) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6107521091) (lf 8322416694) (lf 6107521091) (lf 6107521091)) (node (lf 7315693613) (lf 7674674273965792755724) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403045515) (lf 125353251864620) (lf 10403045515) (lf 10403045515)) (node (lf 131403519221903) (lf 927837185984806956) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965257) (lf 113258020077646) (lf 7583965257) (lf 7583965257)) (node (lf 2007269) (lf 11811553300) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 117656804573238) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 126451891093548) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191374874) (lf 15234875406) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3293453) (lf 90170691190816) (lf 3293453) (lf 3293453))) (node (node (lf 88521357615247) (lf 1144031961552699397) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015844126878) (lf 8043708256622689763380) (lf 105015844126878) (lf 105015844126878)) (node (lf 108203214782563847118798886) (lf 11811971120) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260741) (lf 8560145035292481929272) (lf 3260741) (lf 3260741)))) (node (node (node (lf 106501) (lf 10603560965) (lf 106501) (lf 106501)) (node (lf 11342766245) (lf 102265185501242) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140365) (lf 927843785336537146) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449731119) (lf 5903633721598635327502) (lf 7449731119) (lf 7449731119))) (node (node (lf 43433863553039) (lf 810743599498428462) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703057) (lf 98964368425004) (lf 7583703057) (lf 7583703057)) (node (lf 1728659) (lf 1035947769384976474) (lf 1728659) (lf 1728659)) (node (lf 16577781975) (lf 14496235540) (lf 16577781975) (lf 16577781975))) (node (node (lf 963853893275631750) (lf 927843786880041018) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1531963) (lf 7600896323561772761134) (lf 1531963) (lf 1531963)) (node (lf 140202699612375) (lf 1022405086409916438) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277079) (lf 6789149506826970382372) (lf 3277079) (lf 3277079))) (node (node (lf 122606218043535) (lf 125353252061284) (lf 122606218043535) (lf 122606218043535)) (node (lf 1441185969645944864) (lf 9371981916323250487348) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 62129454243913) (lf 16845865020) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490135) (lf 114361826410556) (lf 3490135) (lf 3490135)))) (node (node (node (lf 204807) (lf 113260301967438) (lf 204807) (lf 204807)) (node (lf 3959808043) (lf 113260301779022) (lf 3959808043) (lf 3959808043)) (node (lf 1062963875027648652) (lf 1144016568390123578) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 958547) (lf 7674692289463813898254) (lf 958547) (lf 958547))) (node (node (lf 7600842271574581174406) (lf 95666572230702) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12148170899) (lf 102262098051116) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 1144040757645934694) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675216444) (lf 7674674279463350894614) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14563877015) (lf 927853682350473292) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150619963546) (lf 963865985285799982) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241787937) (lf 1022413883174158368) (lf 6241787937) (lf 6241787937)) (node (lf 3375405) (lf 7010555472807673069606) (lf 3375405) (lf 3375405))) (node (node (lf 2886000675) (lf 139647037456496) (lf 2886000675) (lf 2886000675)) (node (lf 15369543875) (lf 112157702848566) (lf 15369543875) (lf 15369543875)) (node (lf 893027) (lf 811100) (lf 893027) (lf 893027)) (node (lf 3424613) (lf 114362497499206) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1384581) (lf 10604306556) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307651596) (lf 125354929750116) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131406606491791) (lf 1144026463994773580) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023635) (lf 10066509844) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 1026919680147488820) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025317) (lf 981902372551442476) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 1022425976460066828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260675) (lf 87971265249306) (lf 3260675) (lf 3260675))) (node (node (lf 14698111115) (lf 113257214492679) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 963869282075590708) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 1022431475628900388) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309881) (lf 7674674293757002055728) (lf 3309881) (lf 3309881))) (node (node (lf 125906229436579) (lf 10604118060) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035941177349128326) (lf 1026940568519524406) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958115) (lf 7305586270103599759372) (lf 1958115) (lf 1958115)) (node (lf 3457393) (lf 127557845188696) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 113260301500470) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698520779) (lf 139646433460278) (lf 14698520779) (lf 14698520779)) (node (lf 15906676941) (lf 8560136003903971360780) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624369291) (lf 7516553223) (lf 13624369291) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 95665028186156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027440332) (lf 981902374027870294) (lf 14027440332) (lf 14027440332)) (node (lf 8523817079) (lf 122058407641108) (lf 8523817079) (lf 8523817079))) (node (node (lf 945853788618670227) (lf 126452897726518) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3825655833) (lf 139646433361964) (lf 3825655833) (lf 3825655833)) (node (lf 122610245066907) (lf 124805307432980) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 101165807632416) (lf 3244303) (lf 3244303))) (node (node (lf 105014166282391) (lf 1035947770123173978) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228358201) (lf 927840487606960180) (lf 4228358201) (lf 4228358201)) (node (lf 131407277777063) (lf 1022420481854636088) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227975) (lf 8560226100085774745656) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1155205) (lf 95668115906606) (lf 1155205) (lf 1155205)) (node (lf 11879653541) (lf 927853684028194892) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947084) (lf 8486484160886587736122) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718415) (lf 6789122473134578204686) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961593105863934074886) (lf 837765197262700590) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 97318457376912) (lf 117653515976748) (lf 97318457376912) (lf 97318457376912)) (node (lf 14698569923) (lf 1144034160576168026) (lf 14698569923) (lf 14698569923)) (node (lf 13872496543863466033208) (lf 15570108436) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1677910037) (lf 981886982408585274) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550600218) (lf 8486340039101441851438) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140202699612319) (lf 124809469149206) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195163) (lf 7305739405685070168100) (lf 3195163) (lf 3195163))) (node (node (lf 8191075032088930599054) (lf 126451354222599) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5570601027) (lf 98964368982068) (lf 5570601027) (lf 5570601027)) (node (lf 62129454227497) (lf 16845881406) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440987) (lf 127555966140476) (lf 3440987) (lf 3440987)))) (node (node (node (lf 204817) (lf 125354929586181) (lf 204817) (lf 204817)) (node (lf 11745452171) (lf 981902377114878038) (lf 11745452171) (lf 11745452171)) (node (lf 100949364581849158054887438) (lf 8412643151291691417676) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974931) (lf 107761669537806) (lf 974931) (lf 974931))) (node (node (lf 3288473615) (lf 95666438111278) (lf 3288473615) (lf 3288473615)) (node (lf 1482805) (lf 981896874993221676) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 139646433460336) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720444884832141422) (lf 8560136009401529499670) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1269787) (lf 112159112429644) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 981880384600621102) (lf 4094124085) (lf 4094124085)) (node (lf 193520221159456) (lf 1022425977802244128) (lf 193520221159456) (lf 193520221159456)) (node (lf 3522861) (lf 101166210285606) (lf 3522861) (lf 3522861))) (node (node (lf 11476983971) (lf 139646903238780) (lf 11476983971) (lf 11476983971)) (node (lf 47834058006599) (lf 981897974504865846) (lf 47834058006599) (lf 47834058006599)) (node (lf 1007727) (lf 15571116136) (lf 1007727) (lf 1007727)) (node (lf 3457383) (lf 14899789894) (lf 3457383) (lf 3457383)))) (node (node (node (lf 756688309946728580) (lf 98964972404780) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 26941189349391) (lf 126454441377894) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125297806) (lf 963883577471844430) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056371) (lf 1044923081459761172) (lf 2056371) (lf 2056371))) (node (node (lf 14027071633) (lf 98964972961844) (lf 14027071633) (lf 14027071633)) (node (lf 1098979476296319140) (lf 1144031961552699436) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798001593970114710) (lf 16845471756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3547567) (lf 8560117997202043240474) (lf 3547567) (lf 3547567))) (node (node (lf 120409073901723) (lf 113258758373454) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228309039) (lf 98964368441396) (lf 4228309039) (lf 4228309039)) (node (lf 130307766132901) (lf 1022413883576811558) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473723) (lf 103365904662576) (lf 3473723) (lf 3473723))) (node (node (lf 8412526037914533249156) (lf 95668115259438) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 119855089664054) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 6789122472035066576908) (lf 1859787) (lf 1859787)) (lf 3424627))))) (node (node (node (node (node (lf 548871) (lf 3424633) (lf 548871) (lf 548871)) (node (lf 30239724199971) (lf 95668115734574) (lf 30239724199971) (lf 30239724199971)) (node (lf 5973352521) (lf 125352647884854) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 90169349013516) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 102263641554988) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122169894) (lf 139648580960368) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434573) (lf 1026933972792016974) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007157) (lf 972868784883023892) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 1144013270325116980) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930775) (lf 1144034160575987756) (lf 34638441930775) (lf 34638441930775)) (node (lf 8120901705) (lf 1022418280012775438) (lf 8120901705) (lf 8120901705)) (node (lf 3260681) (lf 108861986488346) (lf 3260681) (lf 3260681))) (node (node (lf 12684894349) (lf 117655261069317) (lf 12684894349) (lf 12684894349)) (node (lf 69823216705583) (lf 7600977391653600460852) (lf 69823216705583) (lf 69823216705583)) (node (lf 8707908163813707907236) (lf 1044959919260631078) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3350935) (lf 118759067680816) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 10604118070) (lf 7046766631) (lf 7046766631)) (node (lf 14698504387) (lf 918836586081779770) (lf 14698504387) (lf 14698504387)) (node (lf 7584211023) (lf 114358605185036) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887797121270128132100) (lf 8926494764) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3288719405) (lf 837768490630152236) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 117656066588758) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 12751192084) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 9060679734) (lf 1237015) (lf 1237015)) (node (lf 94300641405253634983526424) (lf 810743598491795502) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1126020317460381850) (lf 124807186710548) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227925) (lf 114359947362336) (lf 3227925) (lf 3227925))) (node (node (lf 87421577519247) (lf 119855828140122) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228259873) (lf 981883682867068980) (lf 4228259873) (lf 4228259873)) (node (lf 8781695141208057757862) (lf 1044959920468590648) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408207) (lf 14899675192) (lf 3408207) (lf 3408207)))) (node (node (node (lf 188423) (lf 10604290102) (lf 188423) (lf 188423)) (node (lf 15637881001) (lf 112160790216780) (lf 15637881001) (lf 15637881001)) (node (lf 114912724033677) (lf 1026922977138868282) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722499121) (lf 90169483231246) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 96217938911371) (lf 963865986829303854) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691421747) (lf 8053506092) (lf 3691421747) (lf 3691421747)) (node (lf 14497235140) (lf 125352379547748) (lf 14497235140) (lf 14497235140)) (node (lf 1007675) (lf 720658409925640214) (lf 1007675) (lf 1007675))) (node (node (lf 3825410069) (lf 102262098051079) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559963) (lf 7600977388355065577518) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144036915530088654) (lf 1022425977399590938) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3227941) (lf 104464611000356) (lf 3227941) (lf 3227941))) (node (node (lf 270361) (lf 8926462064) (lf 270361) (lf 270361)) (node (lf 1613893) (lf 1026922976333217846) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 1022435876628267088) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375457) (lf 118760007204926) (lf 3375457) (lf 3375457)))) (node (node (node (lf 79791760605869320014184452) (lf 126454441500774) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 1026940572411920474) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405666967751) (lf 963882478497087564) (lf 131405666967751) (lf 131405666967751)) (node (lf 111830139851395718072385586) (lf 9530212366) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288604689) (lf 918833288956182580) (lf 3288604689) (lf 3288604689)) (node (lf 64324987297813) (lf 1144026463994478636) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 1022401787203895308) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310257855) (lf 114359276273686) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10671579283) (lf 1144026464464650316) (lf 10671579283) (lf 10671579283)) (node (lf 68723570860077) (lf 95665834033198) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876195) (lf 1044959918857977888) (lf 1876195) (lf 1876195)) (node (lf 3424565) (lf 108862791794726) (lf 3424565) (lf 3424565))) (node (node (lf 55528894308389) (lf 102265185058860) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 113258019799094) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 614443) (lf 720652908340871180) (lf 614443) (lf 614443)) (node (lf 3391851) (lf 1044949469739319376) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286739) (lf 3539321) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 963869286907691060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 126452159529014) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 7969786150348663422988) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403029131) (lf 117656670355500) (lf 10403029131) (lf 10403029131)) (node (lf 97318524477583) (lf 810743593928343596) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465169) (lf 1035941172315209806) (lf 5436465169) (lf 5436465169)) (node (lf 8389566565) (lf 972874282441244692) (lf 8389566565) (lf 8389566565))) (node (node (lf 3422773267) (lf 112159112134710) (lf 3422773267) (lf 3422773267)) (node (lf 93696104730989123407855638) (lf 125352647884844) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564376728) (lf 124804099964942) (lf 14564376728) (lf 14564376728)) (node (lf 3195149) (lf 14899429402) (lf 3195149) (lf 3195149))) (node (node (lf 12617728140) (lf 117656670634070) (lf 12617728140) (lf 12617728140)) (node (lf 140200551866543) (lf 918833287546896436) (lf 140200551866543) (lf 140200551866543)) (node (lf 61029942616103) (lf 936845487771353136) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522881) (lf 127555160834096) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (node (lf 3825606697) (lf 918836589168787514) (lf 3825606697) (lf 3825606697)) (node (lf 42336231399437) (lf 8043708259921224646714) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927727) (lf 720654007852498958) (lf 7449927727) (lf 7449927727))) (node (node (lf 13758505101) (lf 139646432804871) (lf 13758505101) (lf 13758505101)) (node (lf 7583703087) (lf 981883680853491756) (lf 7583703087) (lf 7583703087)) (node (lf 1761491) (lf 9371972930014716657754) (lf 1761491) (lf 1761491)) (node (lf 7986667575) (lf 13288128532) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171532435) (lf 918836587491065914) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716906541208) (lf 95665028251694) (lf 101716906541208) (lf 101716906541208)) (node (lf 68725718605901) (lf 15235530772) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162391) (lf 10738171936) (lf 3162391) (lf 3162391))) (node (node (lf 122606218076303) (lf 125351842578439) (lf 122606218076303) (lf 122606218076303)) (node (lf 3825606689) (lf 1026919679140855860) (lf 3825606689) (lf 3825606689)) (node (lf 62129454243941) (lf 1022425979681292348) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408215) (lf 104466221613116) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1237127) (lf 102265185689658) (lf 1237127) (lf 1237127)) (node (lf 3959791659) (lf 981897979068366926) (lf 3959791659) (lf 3959791659)) (node (lf 936861435992506508) (lf 9371981919621785370682) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13577312605488510795824) (lf 96766553096206) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6420178585566483398790) (lf 1035923580733145134) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3959840787) (lf 981886979388424236) (lf 3959840787) (lf 3959840787)) (node (lf 16376332484) (lf 1144039658134372452) (lf 16376332484) (lf 16376332484)) (node (lf 68727329366109) (lf 7010555464011580047382) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5973155865) (lf 102263507877946) (lf 5973155865) (lf 5973155865)) (node (lf 105015911211163) (lf 8486430111093989425198) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144036915261587614) (lf 16845586458) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3227943) (lf 14899511332) (lf 3227943) (lf 3227943))) (node (node (lf 88521290481808) (lf 8322416647) (lf 88521290481808) (lf 88521290481808)) (node (lf 11953940559313576148996) (lf 927853678659469366) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638249640) (lf 13959454800) (lf 15638249640) (lf 15638249640)) (node (lf 3514795) (lf 127556100358206) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384583) (lf 10604306552) (lf 1384583) (lf 1384583)) (node (lf 59926403915789) (lf 1144034162723766362) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967695) (lf 1035940071998275660) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007251) (lf 828744798566531092) (lf 2007251) (lf 2007251))) (node (node (lf 10805715087) (lf 981883683739484212) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740197) (lf 113257751363628) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068439) (lf 1022413881831981068) (lf 135804653068439) (lf 135804653068439)) (node (lf 1148555359906676926) (lf 10067083286) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12550627475) (lf 1035941173053407310) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810925) (lf 837768490630168628) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 1022420480512458788) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 14899527718) (lf 3424567) (lf 3424567))) (node (node (lf 88255274414891845003001860) (lf 119857371365420) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 117655261069366) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056429) (lf 1044912086343385100) (lf 2056429) (lf 2056429)) (node (lf 3375473) (lf 1044953867785830488) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1144013272002838580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107521035) (lf 139646433361974) (lf 6107521035) (lf 6107521035)) (node (lf 8389501005) (lf 8560117989505461846028) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476787339) (lf 125353386082348) (lf 11476787339) (lf 11476787339)) (node (lf 105015105904807) (lf 963865983540641836) (lf 105015105904807) (lf 105015105904807)) (node (lf 7583965201) (lf 1144027563506401358) (lf 7583965201) (lf 7583965201)) (node (lf 16443547829) (lf 1044936275599491092) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161207443) (lf 119855693643830) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 126452159529004) (lf 3825655861) (lf 3825655861)) (node (lf 12765696388745191309338) (lf 16845488142) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3326221) (lf 91270202834976) (lf 3326221) (lf 3326221))) (node (node (lf 105014166282395) (lf 1026940570734198874) (lf 105014166282395) (lf 105014166282395)) (node (lf 139650796044462) (lf 8486430114392524308532) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563297027211302) (lf 15235153968) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342661) (lf 104465953177656) (lf 3342661) (lf 3342661)))) (node (node (node (lf 172037) (lf 10604290092) (lf 172037) (lf 172037)) (node (lf 11879653543) (lf 102265185566778) (lf 11879653543) (lf 11879653543)) (node (lf 51132458639373) (lf 927843786141843514) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114718439) (lf 82472901722126) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961448974183116652550) (lf 95666437537838) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91882494582086001678942224) (lf 1144013269854748716) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698602707) (lf 9371981937213971415130) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 127550328897556) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 963857191877664902) (lf 963872583764852794) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 34638710399003) (lf 7896044228741662457902) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245099679) (lf 1022425977131155478) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293463) (lf 7674638258362913259556) (lf 3293463) (lf 3293463))) (node (node (lf 122608365592727) (lf 125353386279012) (lf 122608365592727) (lf 122608365592727)) (node (lf 1441184869865881632) (lf 98964100481076) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 62129454243881) (lf 1022431477373730878) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277145) (lf 118759872987196) (lf 3277145) (lf 3277145)))) (node (node (node (lf 335879) (lf 117658348478550) (lf 335879) (lf 335879)) (node (lf 3154468875) (lf 113260301844558) (lf 3154468875) (lf 3154468875)) (node (lf 1695823) (lf 1144016568390189114) (lf 1695823) (lf 1695823)) (node (lf 958515) (lf 8560136005003482988558) (lf 958515) (lf 958515))) (node (node (lf 1187857) (lf 95666438078510) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 102262903357484) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713788998) (lf 126452159676518) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 14020088513050138345532) (lf 828744800982728726) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12416458905) (lf 981896877879017548) (lf 12416458905) (lf 12416458905)) (node (lf 9224218816401005428890) (lf 963865986091106350) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973352481) (lf 1022418281220735008) (lf 5973352481) (lf 5973352481)) (node (lf 3391789) (lf 8560081975002093977638) (lf 3391789) (lf 3391789))) (node (node (lf 11208532131) (lf 8926494840) (lf 11208532131) (lf 11208532131)) (node (lf 15369609413) (lf 112158239719478) (lf 15369609413) (lf 15369609413)) (node (lf 1007725) (lf 127558584352872) (lf 1007725) (lf 1007725)) (node (lf 3457381) (lf 118760544075846) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1253521) (lf 139648581034110) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307602444) (lf 125354929782884) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781650092566125297862) (lf 112158508515404) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023603) (lf 10334978068) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 1035926879402246196) (lf 11879456909) (lf 11879456909)) (node (lf 846777897163571364) (lf 1026938369496236076) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9076798002144061571222) (lf 1022431474018287628) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293443) (lf 90170288537626) (lf 3293443) (lf 3293443))) (node (node (lf 14698373275) (lf 113258758275150) (lf 14698373275) (lf 14698373275)) (node (lf 4228341815) (lf 981883680853508148) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076773038304280612) (lf 124805576359972) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359035) (lf 999900284157624368) (lf 3359035) (lf 3359035))) (node (node (lf 125906229469349) (lf 10604183596) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035945575395639430) (lf 1035947767908483126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056431) (lf 8559964867118130970636) (lf 2056431) (lf 2056431)) (node (lf 3482023) (lf 1818716) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 117658348077110) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 7600977394952135344186) (lf 13758980235) (lf 13758980235)) (node (lf 15906668748) (lf 103363488743436) (lf 15906668748) (lf 15906668748))) (node (node (lf 7453250302387237781643) (lf 9060614188) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 95665565057068) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912791199888) (lf 1026938370301657174) (lf 114912791199888) (lf 114912791199888)) (node (lf 8121147495) (lf 1044938474622779412) (lf 8121147495) (lf 8121147495))) (node (node (lf 1243006692703223812) (lf 8926396470) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 8120639543) (lf 8322482220) (lf 8120639543) (lf 8120639543)) (node (lf 122610245001371) (lf 124805575901204) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 103364830920736) (lf 3260687) (lf 3260687))) (node (node (lf 122606352326807) (lf 119855693824090) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228358193) (lf 963869283820683316) (lf 4228358193) (lf 4228358193)) (node (lf 128108608413863) (lf 1022431476971077688) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260743) (lf 114361557975096) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1351813) (lf 95668115922990) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 963882481047224396) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082885) (lf 981886980865081402) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718383) (lf 7674566188674247294990) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961593105863866925062) (lf 918829990421299246) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879694480) (lf 119852807667756) (lf 11879694480) (lf 11879694480)) (node (lf 14698569875) (lf 1144034160576233562) (lf 14698569875) (lf 14698569875)) (node (lf 13872496543862660726840) (lf 8559982887014198624278) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2214797335) (lf 1026922978548154426) (lf 2214797335) (lf 2214797335)) (node (lf 94905178115550791936065562) (lf 837765195719196718) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202699579599) (lf 1044959918186889238) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244315) (lf 7674674287159932289060) (lf 3244315) (lf 3244315))) (node (node (lf 8191210140627843104910) (lf 126452897808486) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13356277955) (lf 1144013269855305780) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738633) (lf 1022431477910601798) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473755) (lf 108864402407486) (lf 3473755) (lf 3473755)))) (node (node (node (lf 335889) (lf 125354929856612) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 1026938373388664918) (lf 12550758563) (lf 12550758563)) (node (lf 12322920481182758551566) (lf 927853681478058060) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 974899) (lf 108861181181966) (lf 974899) (lf 974899))) (node (node (lf 5435957263) (lf 95666572329006) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286629) (lf 1026932871938015276) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881991) (lf 139646433460344) (lf 122610110881991) (lf 122610110881991)) (node (lf 14093884496544902529086) (lf 103364159832086) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50031738707987) (lf 112159246647372) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094124077) (lf 1026916380069101614) (lf 4094124077) (lf 4094124077)) (node (lf 193519952724000) (lf 1022431475360464928) (lf 193519952724000) (lf 193519952724000)) (node (lf 3408175) (lf 8560136018197622521894) (lf 3408175) (lf 3408175))) (node (node (lf 12013854883) (lf 139646433460231) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 1026933971449659446) (lf 56630687899719) (lf 56630687899719)) (node (lf 909387) (lf 5903597691702104670220) (lf 909387) (lf 909387)) (node (lf 3506535) (lf 127556637229126) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1138699) (lf 98965106622508) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 126454441410662) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125265038) (lf 981897975981359182) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1859795) (lf 10737680404) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 98964099989511) (lf 14027202705) (lf 14027202705)) (node (lf 1098981675319574692) (lf 1026940568519524396) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777753) (lf 124804099375118) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 101165404979226) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539877081226) (lf 981902375437156438) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341879) (lf 1144013269854765108) (lf 8523341879) (lf 8523341879)) (node (lf 134705812644037) (lf 1022425978204897318) (lf 134705812644037) (lf 134705812644037)) (node (lf 3506491) (lf 104465416306736) (lf 3506491) (lf 3506491))) (node (node (lf 1026919682161262724) (lf 837765198806204462) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973286983) (lf 1144034160575987766) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 7674566187574735667212) (lf 1859755) (lf 1859755)) (lf 3473779))))))
set_option maxRecDepth 524288 in
private def p27551 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f3437150e18df2209c37150af977a437c2c1cbbd0b0642bc8704583a15e2e9c1c086330d861b8c41186ff0fde20545de909317222acc36190f50c3242dc3688b9b0d0e1a3c20c8583175d441636b86171722107480250af920223f4803c6cd20060d5c80382d705b242ba2c1c61d07ae160c22685ad0906192c5db473b90221cea833d06700cd400e366860304be098480151038482173a3bac7c50ee9136625484d8a2031b341c786eea1ff19dc1a850fd8c4a1b723f4c7e90bd143ee35986e8a15b1b3434182d705b242b429450f98d9a148c3418358a1ef1be440b50938d8a104430b9092a1eb1b342b385690bfe1a045d78bb306ae1854352862b06b61b745de88230d1e1bfc40a86d2a18318641b690c121d543ce12d8604a1e3033423e50ef87ae1132876c8250f71429636285170a2a177c85250eba0fe1b8a874c6c30dc50afe15f8a12a1cf43745bd50e58c621b8a871c81710321e2a870c52d174d437635486e08f9b1b0441188270dfe1be440a87bb21b91bee37d87cca1bf14b427d50dd8a2e14542ec86550da1436e2968531174e10745c850d9822604e280bc6251bb31aa436e42bf9bb20afc2fc86cd0dde43626ecc2bf081a0dd41c8838d177e2dec59386a9177a37645598619202d43665df8b7b06fe3f3286bc2bb1f190afe15f8ba7177a43562968ff6a1a7186486086dca1a312cc25a8030a19f1b341c886f0857f1b340be852485770afc03c82baa13f1b340be909e89f705dc5d344f589f619d427a50cd8c661b0c35483890dbd432e21284210061432636186d1218f421c862c6c30d4a18ac36f50c38ad218e41f886b50b55430684386d6a17f0e3c37550bd8ad215b410b47e58dfe1f942f450bb8bd20a1c3f388190ebd1f0637d87c0a173185c29790b78d8642cc36890b5902a1bfc3dc8823207942ce20986310d86194432a86dd2012144a858c8190f7542be21490ad884e00c220dc41f083600c2804d0090f7542ae16c8030a1530ac432650a78b5e1652852c65d0db9428e2b5856d0061426e30e8bbd21362eba850c48d1f89427e25b85370a5141de83b86dca13b1a9c36e47a38fee1e8a84dc68f0da542663269097902e20643f85095a01a1fba849c8270df21eec41186ff102a14bc36886550a254246312908f8d861b7a846c2b10c9d422e066825b071a0a7a844c25b053d421e8368822a10b0db45595083855e3dfa3b1c36715651bf637e8762a10319045cd507f86fe2dea83ec3a9061941ee12a8286865b0cb42f4459787ca165a83cc7dd0fee1eca83bc6a916f541d61658338a0e7176c2f3864f04fa117a36ec6c30db941c60ad8332a0df1ee4836c82510291d863fb8760a0d7085431d8218a0d3014410a863b207d419e3f68706a0cb0efc1fa50638082024c22180b0860300fc11a81d703f90bde17b86710601418625b852280b7017c02d80830145417e1688350a0bb19dc34184f289b7136c2708684a0b7075c0fd50598d320bea1e1c053078610641f950579aba0ff46af4297852e0d3c0ee8262a0ab18e420c8604a09f0144827505380a208e403e5051872a18fc1cc504f843200bc1fb504d88ca128a825c05300f9412679990478c923c9a822c5690d921ac43425043830e0bfa3a2c8130e8940fe11a903ea083055c0e7503f80a2075c10c479990221e6281dc5d50db240e640a86ff0eee1fe419c85e50ccd17562ea85db0cce0ce43fe88090ef5408e3208480a03720943bb5019a06e1562804c6f9104d10f6242840f08794006800852899ab12142ae4ca18ac61a4c30a902296270b4417f45dd962617746694c8b8ace160a637c73310021c722eec5dd0dfe205453d8cd50d86322c3dd86f9104e402c2968531196231bc365816d207610742924c8b8c3233542ee86ff102a29ec361836d0da61b5c32a852d0a62406c6588c6f181712c45b0c6cb083a149a2eec7770f72208c66a8a7b19a6328436185dd191618c437186dd06ea197480d837b0702376c6248b61201240622eecc0b0bb9406e0ae816d196214b428a45dd9942177465886cb02da108c29245dd8d861b742ef86e106ea14b4289901b0bba3122650c6c3207632c4296903d1916150465086a7095240e281ec6c30c62104c36e865d0a2540ee36185370a76328464586a70c621b7281cc6dd0bbe144a3c7c6fd0f1d40de80687c6a06b1b5c2ed8338a0671b2c25b853308461482818c6cb096e14cc2118528a05f159c1eb858aa05b1a4430c836f0da5302e3548c0aa04f1b0c81647798d86409c37f8815203e1de437c8827205b1b8437186510ba61b4a80fc33b0cae407a815c827205320643bc50278d861ddc411833b0cbe1b82812c2c90671408e0f48578a04312142ac501f867a176c369501d8d861ee43dd86ff0df2205441386d10ba61b7280dc6cd0d861b7480485df0c66145c5b0815d2033096c1ac50178d8618cc12586df0bd2209c196c8190fcd0cae196807b06550cfe165833e8bbb19942f085dd202e0d8419c5017870a302a80ac5010d42404e34683230d794046153863307020ec436f900f8f1240364128822a01718641b686d6a013302c35482d7137e1b8436e8375071218843188a7b16c2322c12d80cd05460a7c11b8218a00f149c3418356a00b12c429350038a4e400625e84bf00613ffe20783e508b53ff603b807b0585) (q (ReplayFast.packedGroup 6 0x1ba2378c6c90de1086e028821a83f700fc0fd45258d961492291c6cb0a450d6636683588a531b2c29445218d961482293c6cb0a4d208e365882283c315b40f043c58ad60f12069c04d01a516ae2b485aa8267013c0994135809e04d209cc04f027104de027813681ab013406a40cf809a033a068c04d01a102c601e80b08263013c09845858ace16122c4c5670b1116a62b485a88b4f15a42d345a58ad216922d1c5690b4507e601f81f8840300fc10041fd807e07f20ffc03f03fd0f6602083d886a31b341a843538d9a0d4a1aac6cd06a90d5e3668356a05b1b0481645878ace161a2c5c5670b15450e3609142a27f1b0489f50e18d96438285ec0512179455613582671c0d454e28086b8a2a30ebc7994099813218128a7cf710c923da28a6d14d055e0ac4550514d96ce0a9c58d514b8d0a04748a351498bfe098412f8685097312e425d8030a28f17fc2fe809f21453cf678f8f93075e3df279ac1910316023c05847d7862e1f5c0f48f3d0b223cd28a2c04d00a20a728a1c6c50d8e31028a0c61503d209ca89fc6c50d86330289ec40f090a117a89dcfa7075e3cc289cc4af099544de21280c9013d1f46840900d0fa144d62b2862f0d5a44da40bc38722691e963d28816a26f082c2ca51358c661b7e36086dea2671a3c30886d38d821b4a3adc7f70eb544c618a82f6a01f403c1d9512f8e76058a896c37f218d41b612a90048dab1b0436a502584aa409236fc6d320da1b7a3d4c7f70f5144ae410878f0761431e36090c70da51f5e0f487d68eb307a43ac47638ec6449a894c2d106e20bfa3ebc6150ac61a4c1b482c7062e15dc3b4c2e90fae1fdc3b447d5849e0d7c80247598d26158c30a82a704960da42bb82730faa20243ac511b854e446a893c2c7062e0c32892c2211b0d442e8858066a2470a2c1488358a243019c88580a8a23f3d042b98f98a23b406c3c4511b84960a1a88cc4b10999445e3fb87d6a22b366c6bd826919f91c16400870500cd1eb63d68066a1b7019c86d81eaa2271f54404881aa2230a3410b510f89be139c0e0472f90221cba875c15721d51fee40c87fb0ccd42de29690b692d313544b447078e0e019a886c27f09aa231a392c8130e49442e3878702a213041409550ff82aa04c262cd0ff18b20e045a150ff86f643fa883c30f10521dbe404876ea20b1a4c3fec8090ffa199a38cc8110e3141e635584d720f2164a87fc37916d91c3e409870ea1eb0564875c0fb00f9439e07e807c933326644cb807ca1bf019c0f690db8e8a1c0a383c707023e1fb439447ad8e0a20043d6474790021d1a4ddc9b9137601f285fc0f300f942be80783b08cdf056c03e44cf845207aa263c4c70cde133a855c0fd09454216364863f217d1e063c087910f851ee636486b10c6e1baa19fc6c7070a437215fcbbd21562e9c296908506b642ac5d386c5067e2e0c27d8bbf057e181c36b8815104a1ee486f8a12a13703ec0e75085a10a0cfc5c184fb177e17ac2f785f320ee0e3c5938bb7055e0aec7be5077a1fe1baa3d8c8090f610cfe19f8bbc904712c429047dd81fe01f23bbc7910f010cfe19f8ab28ec71dc437fc7f70fb90cfe19f8825102a0d9c36386070ec6426c2988b90867f284c1b38777215e2e9c19f8bbf104641dc29b86ff213a2e8283bd0af20ee2e9a83ac6c7070a41d219fc24f142614f419f8b7a85130a9c14450af94261ee43bb824f06ce1b1c2f785eb215e2efc86f86ef06ea436a86fc5430a8a2e845cd852d08262eca857d0af049e0d9c3bb86c721b70ce41658b7aa15f0e145bd46df90461ddc36186df0cbe0ce237fc6310dfe2e6a855c4b10bde17c4293816d142541fe80d8814867f0b2c36385f10bde17ac19f833902ba0dd429486750de141de2f885ef02da1492802c6c706ee41d23b1c6c70c0e1d8c36b4bb38952144a3ddc0ff09491e9640c87c88a3f1b341c7863f0c0a147c214842721560d6237cc815104a1e922cbc5650b2d13ee27d87bb0df2209c361907f21cd13ee5de86c3057e2ecc5c884fb20ee177c3188b9b0a6240145d3851309522e842a08a12a00b13ec83b863117360afc37fc53b142513ee5d98b9109f61bfc2f88bbd0d9a424c8028ba6a1031a9431586dc97671bfc3038bbd0d862acc5db836d0c4a426c84390ea975f03c406846ff977a160c593825b0d9a13ec86d86ff0ace15a43408baf17660d64347861106ea432237fc6c3215e0d6c27d90db21be2e9c3668583164e096c84085130cba19545de890111fa1b5440a86ff104640f483b86e1173618841ba860506b2108421290ab85ae42aa86fcbbd0b062c9c12d86c30d9a437c83b88230dfe205488250e18bfa19fc29350df8c4218c430284231735436e86f8ba7177a1b3425890db0a4d437e2968bbc89f705745de90df09f642963e690a4a15f42bc0ae8bbd0b062c9c12d86c30d9a240447e816f02ee05cc5d390a3210214b428b50c187a200c2857cbbd0b062c9c12d86db0d860afc366890111fa0d541ab8375071a1a0416b82d916f643748038ba721262e4420d86050c821532840c40d0826420430247e79ffa1b8e12183328b071b0c319838121c2160c1ad86330d861d5c3f38817177a2acc1258619054e430413a86d30142194c34785e9175e10342188b9121360f5c22945838b0613ec5de90af0b0605741c086330d86) (ReplayFast.packedGroup 6 0x42c0945263811202e2930c0e901be38ea92fc74b0e05497603c80770665496e3cb8828a4b3074c0f54aa786da0d841b58aa687370d5c1cd8352a4af054409b525581de3952929c12124a31c94398524f8c721812926c633211d492e3b382eaa493096c82f5247845a419a922c38f04b6421433b8358a4871a2436a524186a60d5433b85fb0dd548fe3898728a47b096c1ac5239a0ce48e291dc69d0dc1201e1c78806a4731edc2855237862e0b1c1b49216a46b185c36b4133822604ca919c65d2463177c289522f858e0c3a916c82d103e43a437085d30ca21b42915c5fb06b148a61b08810a44f1a7490652258d321a12911c6390d6a0fc42d1522183d21a4c2bb521f858e1ff290ec3650ff1486e34f87fca4330384054521783d20ba2903c617240d485630886191615484e31f838f0de1472e1b882d12396480a82fc37120bd480e1b89202a4230c7c35e520f86961a12906c6d1210e1b828a4d14906ad178e2f18512a40b1a4430c9204a417186436852098d521a8c66d52078c322b82902c36f0db1480e1688352a4031f3437050118c6a40428ffc26106a947f62d685a4a3f71e5c35e51f98272436408a8352a3ef082c7b251f58d12459a8f9c2cb067547c60aa8136a3df10642a451ed8472086a403c63f04b6201a8f5c699099147a626484c70d2a0f628f3c2a70761479625784f2a3c741bc28b51e182ae0cc28efc2d105f547760a88130a3b71c9438051d982ee401a8ebc17716c147561af824f0679474e3208604a3a31e5c3bd51cf82b2143a8e6c2d10d09472e1ab839b84b60e6a3d6c40904661eb424c51c98d3a1a2480e51c7904e43dc36851c58c221a3c36851c384be098486851c1883a208a8dfc6b10c6e1ba28dec61906da1b4a80ed01d0a2617642ef86d12377421c36e51b98da2174c36e51b7a01a144c2ef86dca36b16b41ed85a2a3671f0428a51b189fe1ae28d7c4b1098946b684386d283b7076c0fc51ab877e0fca8d4c4b1234f0f5c26651a58a62459c2429111a222207a86ec53121b9430616990c10999468e36991a1a0fe0cea8cfc6370d6216ac2d1919d847617428cdcf2723333c9422c8e42879b1e6c3a683cca32f08ec10a5195a162144a033c3cb0f0e019a8c9c25b0545464604a80cea31f43dc402518d848e172a8c5c68b0b621aea8c4c7970f79461e1b88356a30b0a7c15082590431460e26b87b10f79460612d8350a2ff44ec7c6517d825a45ee39786f4a2f31a5464551778c3a43ba8bac095175d45ce04a80d0a2e31074290516f8a5610443f5516d8a623fda8b5c63f21f543ae29590eaa2d318fc37751678a62459630b86d0a0ef187483b5163a0de1b52400c48510014586344915f8c2e14bc884915da0de1b428adc7a90f7d448e31e90faa243137c28751118df61562884c4a90a5e43ae2088512a1bb12147f450d38826144a864c113026141e62088516a0ef1a541eb8c8aa0e7185c29890c8a077184436c5035847a07e2812c2450b9d407e31e86e881ab03c406a501184961f1223cc5f908f13dae7b585911fad402e1df83f6a00300d4890451f84b6147a7ffc63520e52ece36090d2904b1b0481d48198d8240d2409c56520f1175e36590008bab175c2ea48118d82407a404c6c32021201e3649076900318b47ff47ff8d9a448a3fcc6c720491fde02391088feb014488847ed848643aa3f5c6c51765133e01c84ce8fd31b0480547e38d8643723ecc0f705850cf6363833c8aeb158c2ba45938aca164a0f8c03903e107b601c81ec83df00e40f741eb807207aa1e6c03b07990f2e01d83ca879f00ec1e740a7806a029a051c0350145029601a80a4815300d4054412d808e04b2095c047025504a60238128824300dc09040b7808a02da05dc045017502e602280b8817f011405f40bd808a02f2107c049041d0836024820c824b00dc09241f3807207ca108c0490421048e01b8122823f00dc08f43e980960fa21f5c04b07d50f9e02583e68dc31b0c37045958aca16523abc8190ead1f4e40c87d28e13209438447cf904a1f62009c7ed00251e563f687948ea31fb43a847498fda1d22389c7ed0e251e7e3f687e28e3f1fb438f479d8fda1e7a379c8010de51d3e400874e8e672004399472790021c9a3c8c8010f391dce3c887728ed71e443b5475d8f221d723dac7cf0f691f163fb87e88f431fdc3fa47979012201a3b3c8090ecd1e1e3c387968f271e1c3d047658f8a1d923a9c7c50ea51d2e3e2874a8e9b204c3c9473d90261cf2385c8110e99199e3ff86668e131fe433345e98fd617a2033c70b00cd1c0e38480668e031c0c03346f58e02019a009c6f500251bde37b80128de71bcc00950a78c46159485350e58d86439219cc6c706710d06363834086771b1c19d46d18d821b4236cc6c10db11b5e36086d68a2f1b1428b451b8d8a146a289c6c50a25145636285148a331b1428c45778ac615da2bcc5630af143fe02790fe975f01345d751018c7e440287dc6c921f541a611a9068a0d70144835506580a64192845c6412115436602790d8a2b318c484e50618d96418282fc6cd20bd416e11a905a852f026c14b5157848e173a10ac0510429085e02882168433014410c421d80a208721fbc05307ed0fd602983f487e7014c1f943f980a60fe2376c6c90dd91bae36486ea8ddf1b2437746e98d92))) (q (q (ReplayFast.packedGroup 6 0xc042b784f10092392c3c38e531a2a345c0258e5f09d61684479913b0b3e39ac2c6805900ae1adc2e3879f0f6e142c94d8134860313c40248e4b0f0e394c0258e5f09d6167c73583011c8e249473186b711fe26cc0f488a285b7077c16d49258092392c68a8d170096397c27585a111e644ec95348f38096397c0248e4b09d6167c73585a109e2345c68a86710d2a1e1c1808e531c8e4dcc73192b91cba23cc71944eb8092392c0258e5f1a2e345449282190056077c9ba84eb209e04d29bac04b1cbe01247258925043200ac9538e63207e391c27886950f0e394c9b985cd1cd54dce35b88ff26e30b8c71952a782aa4a9a492c04b1cbe01ec4928e6309ce0fdc0168134924b012472582391ca608ec73584f10d6e23fc18b892489e3012c72f84f109da39a2278d29b0d320124725804b1cbe345c68a84f0a53705440aa8e432536398a285c04b1cbe015402c84d109ce142c731536f895e12d409a48f385c615cc47944f1826a00b489d85a107ed13ae27584f10d09413e03d904ea6db08e410c529b8096397c2ab8e611cd24a6c276802d026a01dc826536b83ae07e2935c4a924d50d4616b825f06a1465e2d591970b454da62c5824119152d1e248848d168d4c063459300a6cf03d42285365809e01340e1536382fa42b40be85d706b142b634190ac8baf180c12f82610bad47ee1bf87e3063e47ec41453618d52423a9afc1b10a994d762b486b524494d6e38f8740a44b12bc91253598d4e12a49aa5357a35a1b729a8c4a926a14d56296901c8a3b1a0c28e900306b14d4e8378518a6a314b49a7c6d120de434a9a6d1bd212e42a29a5c6a10a5a14049a4c6d1268f463c35c5345a0de144a9a1c5930d720f6c27f84f2a6830fc4911933509fa16ac87f823b0056085299fc5350de14cf61ed848308ed4cee0a98136a673463c35e47cf8f9e205299bc81d0f42192a856c529085242b299ac3f10d6a13ca999d0f70da54cc6207845aa65f427c0be860306b14cb62dc86b8a6570b7c2bb5329a10e439282ac56920a94c9e8069080a05f1a548175325a5fe1ae2991d08f0bc20ce2990c6bb0fe71e5c3f9531f8d6a168a854c60f21514c762188274a6371f943aa525ba4b6423a100c24104014c661638708a62f14b486993158f82207c36b481387ca204a989c31f06ee1f5488ed11d07614c4615883b0a61f093c19c530d83ae0852985c24706614bd697a882a8fa71f4c3f85309a4de20a2983c5b90aee4bfc35d530587ae131c981c4cd095e143a980c5b90ae94bfe3e98804a5fb056497dc0fd039d4be616a82faa5ef12c48f552f58f421932979c69106ca1b4a978c17d18154b4684a86dca56705dc605525f896e2d82927c49d094a03cc240516b850a08321e1c3f707e60f0c9275157826a44ee08b81150d09435e3b286f488ab0414090444f88aa17c4227472d87f60eec08f872d07953d3e2c8820e8f27038401a8145024a1ca43899067000202923c3c15304720cba3b2c72f02511d0e0708035008e041438347398be6180c22845b58d2e162a23fc7930e7111e623c847e899f18dc37842b78eca0ada0e8d0d71e6245ac8df81d11fd6155c7f992ef0a1e4b4403d807705863e320e8d0d71e6245ac0e88f8d01fe0b0c03d850f1fe6154c7fb41d1a1ae3cc40e481c722d646fc15782b3056244ec1d691571f763fec19582dd05e63d3c01c85b51ede08e482782191fba0744025840124be133a2dac04903a6133c2da92b30e851c5e1e587870e2d4bbe97485cea5db01dc2874f6b9ed63fd2975c0f909454ba603d850ea5cf4af425252e58252003c10652e384863ff419852e184860b0296fcfb507523e7a96ec4b102da148a96dc7110149435e8b591cf21ae3fac96ccff30aa23fda96bc6690cea132296ac63f07261bba969c5eb0bf2114286bd16b01fa42ac31e901f0dde19a433a90d707264b3e0e792c782b2132286bd0d7055e0ac496391cf1fe54b1e54b8501153d1cb63c3872ca58b052494e516ba2464b1c8558feb258a0ac4157916b22464b3a968cfeb21bf19247fd45b5807216d42d790dea59f123454a52c79e624b1c7f592cd8aaa3fda965c15b06614b2603c84a2a58f4b14891849d05620ad415784a301f24b2496380811c554b260798e68a58f03e421580b70e361c3c0548e2aa58b45ac86b52c3822643fa960c4010e094afe305869106d61b4a95ec4410892181295dc2470ba14ae626084c30d094ade22392b581f21292959c70b041d4ac60769272a55f1c9c38e411982321a12956c105023d4aae273850e8b0316042e8471580c6018403281eb0e961cac38a92a98242002405152a180c60184005800f25414a9e2738134a54b1d2c38a52a38e22028a950c0a3253f48fc08f529d820e047a94dc46509da0fca94cc7f7252f1cc4392811ea52b018c03281ef024a4a4e3a5872aa513020494452918e1e1c6a947c12124a34944095528d810202ea944c0b925121c6a945c10b02ca04ac399873ea5131c3c0525287811a03b40685285a11e4a0e8158338a5031a6493fc2fb05fe49f611f81faa4f70b1c18b82e8a4f304fc931810b0e3a1ccc0955277808201f293acb8506be2ad256bc36906ba2b5a939c08d016149c61cb80cd073149be3cb86baa4db1ed4406526b8d42140426b482585962092934d1130ae9499e32f8338a4cb) (ReplayFast.packedGroup 6 0x5126354900d2036423c2f09004a88f184434785768cb318a432c44bf897a13ac2918525097e10a401844bd897a109c29054278d46509a8f1c4110a5e478c8e25445a6120c0297ac6250c120c042dc92f4a88718941b482b1272151061b482a704964502a1fc36104aa44cc83f9004a26b16c489a543d86c21b4c40a901b06f61aa480285e12359508640a85e1284150ee34985b928514c6e154824b263609d2990d3210c9950e61b7824b055240b4a1bd1410ebb1d7441051ada35a423a90ed2f320fe4872987c2c906c64c3aa14c3190d461aea973c0f925cd45263669148a38f182c8e3538d8c1650a29bfc22b2719019e1fd8066814f088405351fb8d3a47ea9bed37d26fd4c1634a9304a84b0d74a1253f98c164fe232cc60b0cb14fbe34e93ee8f03042c3c0471781be1c5a3a1c13f0e8550d634b91a6a3531a548d4542d859650b29b0c62526c1504e0aa9412a80b051ca0250e7809e439a9e6c0df27994e8606f93a0a73b10149ce459d8476167213bc14304ed4dce1109372a867051408f528981b24a227a7c2271e9d462e34f918aa82b0554a0a479b81da1e6a2c0c2410b01167e11d859ea71f108c9c753958d664e52980c60926014e1e0d79386a51b03649465431847a07ea930c0eb24c1481e3059206a42b182c90a47f7827a1fda3fac2370fe94c3611a930c80af011402b4d9381da364a267c6b1099d41a60eb9068a0b700fc82d542f8c820334151542d849e0e1419c542b86d60abc89592bea38f471c9b0540185aa5002a14d1ad26c1509e18f86baa84b0de488e87f8a84707340e5807ca843406c19c541f883a1492804c5172012423aa0ec5d30bb64a12337c2430cdd506e31d85a6a8330f6401480b0a82f09142e8541589d204d2a09c4dd0269504620380eb0de9503e34a8588a81b11941fc540b8d6a16a23c8c45901be1c4438687910e320f9c00680baa81303cc2369407835e45ca950c64108f51c569508714a80b0b8c092406584fe4e0a031d19f0b910186031806100c949de0ac80fd24ed4f8e07c93e28fbb09143ee409d813a026c302540381fa1292a00c2d3006110ee30b84110a5e10ea873c15121cd473636691cca7ff18fc1c986eaa7fb0dac1919133231e462a989c35f262505ce0b9816f21454fee207843aa7f30ac48de93d5a12e193a32cc2af0c990a86931810b27a90a6e15085fb053517a632d86590bd14fde41790e8a7eb149429384b70a9d157e87e90370abd4fce0779172a7e312dc29a8520a7df1a249ab53ed8a4e066429053eb82ca1cec3914d79820a35e2956c13d25594fa638793c8a7cf01ec9f2c079039d4f8e22380b0a7c31d240f553df8e3a4e0a08dc3f327520fda08cc11b02314f7621a93d981024f629edc5c9205f187481753d981b202929e6c08927411e06041803501d204fc02386f50e021cbc39d870f025204ac0b281632536029425487d50f0243aa38bc435251110ce219871727994f5e0e2818aa557055495553d598de04a2939c15924e54f4e16a90588b3b16742e7459f8b3e08629d8c15b27614f460ad850ea533041409e84d125314f3e223849ea79b039421980a4a797064c09853c9810602929e3c10525314f16359853f27314f0e2588526a783056407781cea52f05640e74d79827a4a5c6bc4133832604ca9dfc199039d4ef604080d901714eee23693b981e6128a9dbc1550a1d4ed60ad9052a737069c9cd53b38962148a9d8c24706654b0602592c085eb005400e807c85df0bd41778684a74b06ac9d253af81fa127a9d6c3c107b1019e02583bb00cd01960328269254207b43a387490e221ca40518009023d4eae1df900b07e64ea631c85a4a74f051494e40938122024c30253a589c64e6a9d1c285016d4dae11a936aa743116405c4707806e1c1a9cfc0370292101c383539d877616441f45191835a46429cdc155026549ce01e80f500f91e6e224927288c7118c23786048e9b0fec1dd83e707961d343cd53998c7a1bc23fcc35d06f21fe29cbc6890da54e5629f9212a72714fc89153918d520dfc18b90af211d4e3e29d8520a54b0a2c14a8604a4b3041c396427789aa04aa053c0a7254a4962138c2710bb609da9c6c1d30ea61d2c0f582a704194e2e01c8143008e102c92353898442074c0f7538788e645ca9c2c47323554e0e04480b6a7030254851527981b649e29bfca3b06ee28b29bec37b06fe28626cec2df1ada36741728d24a6f7036c68653798c92357a9bbc2e1028e0482892c13d1af304140944d699ad244946bc5375801e07aa9b9c2e524b14aa6076808d019d4a6e07090db8106028a6b7c0eb01ba3432693c1a305450b7e6b78d2705be347a6b7c2e105c635ba6b4c22d044e35a2827c1d321b5397638287010e221c949544d93811a034a6becd7d1b26088c6c34d7d8462089c6be45c78ace15b42e34d17827e04aa68ac04b008e34da4d9c5670ada09040fe49258952145247fc5690ad6137c1fb48f3a0520ce23b1c6ad06fa44d41058762914735e469882e31b4d1ede2a2854325da128a3cfc82720520cea3c3c5670ad201bc2e545c7847e07f22d0c6930ae60ba2285cd571aa20b8c68e44f181fe128a275c17502e200c2180c6250d3a423a02bc04700ae38da02cc5eb0be60a7a02bcd151a2e0124725804b1cbe13ac2d088f32276015c9538e6280af)) (q (ReplayFast.packedGroup 6 0x17e422953238a824cd28f9c68d285140ae363824f0c1e1f12804c4ff09893f0e2428fc298bb1a2c9964b87891a124462e4aa189222e1a1a0c3410bc2179c80446bf86b65494a9089f906b61a8c16592852a4a54845508385063e51243c483b1054a4c8c3b7830d04061afc8f98249067e40ac83a51f38c82548a35fc35b2a4a548418f838528921e241d981c905961a8c991876f061a0ec4111830f2a5e1b6c3cb87b1250a0cfc413902923e6042ca9a832b05e62a8458286bf1a2e1cdc398951d0e4a4ab474246bf8406140493586bf07b616442d6941b162d54d60858f971f4e151c0dc84d11ca6345c6379382aa670caca98c31f1f2d54bea90835b2a4a0e1419a837309621a6497b831f289213343c483b313f207140b694cb0312149c9769062aa3b074ca8e552d8a021562a95c40b0e0954a618f830eaa4f180c14e55258d461a24a1e5523819a0a72a90c35b2a3f50b43bb882f067d54763a9874b041e462c0f6551b87e213f2a8cc631173150f616583852879545e35a863b0b4954561ed845aaa2702b420f8450a45f0c649175511a83a46b298fc63b263d543e19c907f0db11f4e2dc87d2a71b18949c6550d8ece0ba2a85cda50b5554261aa85fb2985541e30586d0aa0b128c96951f9835647e2925d24b103553e61c282cb0a4e0574a7c86e0aa07082c3bd876f061946d6207864b236a116aa80c23b0535030603c80c12309178e40d88150ffa43b42f154ffa2ca421c8ac51c78c4a471a997c16d265d53f612a94eea64b16e49929300a9f71b1c1279473881e51caa7cd02b06814cbe35a83f1266a4b0c27e50ad82fa14dc856932ea6c714f49b154f78b66164a137c26504de1f12a7ac69d21f94276312909ca9e715a42e48ddca50b0e1c3198255250943c6066864121e2180c14f54f181660a8aa77c635081e1f92a4bc413292d53b637586ed0c7a1522a75c6310db9205e1b3824f0c32205aa74c0ef01a1019606e8064a99705b48304529a99653140b685288ef30dec3bc54e7a7e217e4a6245298bf214a2a72c17d20c1538e3598684a997532c82894c4a9c3108c29d8524a0c314dc83054df8c62534a404c3230d3a2022a50c2f10d09427e0e794a08a5312dc29a8528873705dc16891870736180c84f533f8c06149a8f3c63f267d438e87191e6a67f1acc99f54dd861e049c27b519787e21ad431c9196a49b0e0492654db83060702a6cc0cd053550f6a0e943ca11b183c84654d78c4a182c8d6480986d22022991c77b10524c8aa6ac0c7013d534e30c836d235953467978fa5075e3e2a1e9c56508260f4a879c6c90c7e43caa67c1772405533620e93f0a9971acc29a86eca99314e480f54c78a861bb2a62c53521f5112e29e839102fa112aa61c6b30a86433aa60c53d02da507aa5ec2d106e252ea8f3c36d23cd203e18f83772422203c3c783b2a917041409e948aa90b52f455e5399872615149cc51d1a90a47449085469a8d20edaa5fc1c5031152f64f294ad15214c669089319100552ee1c79180a6331a8c98c54b98c6e168aa56c6b30c7e52b2a2cc6230b661a7ca2c54b78a8a133aa59c2af296552d63cb9210a95b150ca5654b38c52193aa58c041007e162aa57c391294d13ce35984f2a95b0e4c37852118d4648425b7c31f16dd52ae20e8450a437159490d482586c20ddc41251e786fa479aa54c1530dc5529e0b59202a94b0d84360837705961abc2ea90390da5179680d85e48cc7500434245e58bca198c19c54a388461492a50c03d0311461e1689186a93f1024382549d871a0d52a4dd07f2379526620787c4a92f18d43e25495862e0baaa49c05100a616aa3a8c20d0ea21cd2a37c62328dd20963518824a9231cf40b1548f93ea0a9c503548d96020a9c5ac4477a01611da2cac6230b661a7c2ca5311a37a438c988548ba4a604a2a44c1070241521e2d9869f0d75161e30e8586a6230db498853d782ba4f5a19ec37904aa0cf2a42c37723e5520e0098734a903159431687c4a8ff12dc34243d38c5a1f92017c02f07a65142a2cd45921514c1e28c85e7067915de30781e90b724c1c2bb865f0ed14c3e30485b90c951f4e98087d30c9544761af911d261d51f69588188a8bb16b4a1351fd8c4616cca2e42878ec21e84143864d040647f2a3dc6370d621692989c2b1262551e612c821303c110b6216864ea8ef04640bf4a3994720d7c4fc5475871a492290fc6a3243d51ce30d87c48ec716cc3b1547180f201dc198546f8b661932a2dd45b177a0c5c60c545b863e516aa36c38f04b60d5266bc5b919ad112e1ac85fb0c061bc433a85288887110c2258604a47b0e3c91e53078c124c1aa35c5eb0bf21132a34c78f101d519e314864ca8c316b40f1858496d32da4a308b1c9837519c5df83171835369602983ef006136862fc852896d30ac41538b688e1336946d08708a8cf0c8c18f8b7ea8cb013c02681c0a8c703fc16150f9a1f2180c2925461855e2a8a82ed05d21fe13f2645d3690b9e322a504ca2b06fa2822a2fc60f04e9517685487f3284d516e1918b7ca8b31fcc35c545786620bf2a2ac0f10585175e2eb90ad06b1514e06681bea8a3162c9b481f8a1e31904878544f84b60e341ac5195a13a12a48ca88268fdf1f943f7544d84aa0b2c1058771861a0a1c3b08770a89716b432652f5855e4bd2061c0c308f1) (ReplayFast.packedGroup 6 0x459280fc545203d4d0624694b2a1c71aa4a1e507fa1c646f219ec361067a41fc9cb530986c21b52916c639268145761d4864ca25f44bc39147cf8d3e182c2d993488b2b182c2ca87cf0da1406634e930929e9402640e87a10cb133362d985af1999313e2489018989b40242ac4c4b8c2e14ac32e865122ba43aa624c52b212648b437087c10cba43aa622c09d28ed28ce07d82c280b301645194c3da47e4ab261cd097296530ce34a9460984b11647734b3d86461a3435d4ad389624e3a02ccc4d184a2cf4627805918721a9c6248ad30c4a0db45d94c258a6214b46128c3d179305b46054b3d989a2f24625868900b230e42808b3d2422201487b86d118961a2402c8c390a02484440290b1167a176430b8c2529821fac61e4b3d8a6214b461294c1187914de34e86dc80b3016462644f389fe132202ccc4b00b2313ca9b869d0dba209c87b88290f2e1a242798c25095e2cf429b8c3d0a5a4714aa14b3d8d125504308954280b313cc61280590a861acc62586ed0d120dd45e494c1187a14b4257953b0d460c7c40d88150ede1e5c876921121a613fc33294dc89e70164a9b840f090a2cf4627854318961a248fa8bc9103a206c18f86a30f521e5c35e84ff095e54542794b3d80b242e4a658c3c80b354dc6198541189a3124a9f8c4f18962f24354860b0d1201646129541102a403487e40598d12182c5e4849123ea14c440e91c70f420dd41c4864f0c962cf415285ad0b72033414d8059188a40fcaa3c6950b09551629691c4aa87131462255418da214b48e08c3caa7f31242a181d0aa7b1954368553b8fd22b4aa9bcc490c4a18a462794ad1679413e110904ea5cb1ccc3a792e4aa6b020405b553380820134078866ea8c31a343b3879724f651848f95531874e3e5aa6ac25b29a954960b5944eaa3708dc151474180261d040b1549d84b605aca4e550d8d320bfaa79d20506de07a4a86881aa73f03949cf54b586e2477e34c91dea3a7096c8e9549b8952434aa23d44722264712989c3d7098d47463d0877ca3470414383517b8b5a47ca7a3c36123a12656a4d87d4901f1404a5a430f901e4c4ca7982ef063e0d841958dab0d120b2c36386a306ee4f5ca8d860b0da6468c40d88210ede1e5c3fe878f1e8e0c3ca13811107660ec426981430b86171468b82b5132a45eaa8dc2ef0a0232a2a79d3130d12203c1778377063e0d849eb84ff25ee546c9888afd29e62c1aa8dcca9197a53ce25494a4901f0cd4989880f06560c7c1b083731f25203e9898699101e0d6c25784c909fe4f5e3449211100a474681490f7200a176c369480f895e1a241b08699099213fc8e893d7101d531e2b394f287a71b141e9536387224d8a017c61d005d4bd61c092f48f230ff43c854138d66531a910c6152441045e08b9412a183012486b47698ce243021b1c3630c2a48840f48768a6270bbc591931319b9540e2a983b296c72d5c5b183e516a553e6165950320d952e635894b8a8a742c43f553e1819a408a9d6c48527f54c3e3d091a08fe718242dc8c5d0fe64682947c7c90ab146c683f906ca343189c246864aa26b47143e79134a26344ec0984a7f94fe16cc5424f478d460124023890906320c426dec105251d36ee8148b1784aa0ce235fc627091a4c3a34bc36123421b5219fc6b52a350bbe19f82ef06c25492177c829104e40a43ea8b1705de42c43cb86bf1b7614048b792110d161a5a6ddc82720521f5457d4cb5877e0f6258bc82720521f5458b82ef095e1afc65a84ff23d532d641390b110521e5c90886550d1643ac34bcb0f0d2e2b9258bc6db05de1444414876f070a1a8c1658335065654cc1cc839704f20c7c1878fa70a8206c40d28eff1e3a0724a9a42ef904e40a458b82ef29f20e1436d8335072e54cc97b850f02b654c2177c3850db60cd458b83972a660b746de8dbb104e40a4414876f0d460b2ca9b8b5d063e1f54187830d1f2e08141058207095e32d475386b5255a0bbc39493e11e8d2c5e4139029162e53e4a2986c7059620a434586a30ac61ff4253856f0f2e1afc1c286db066a54ec9d69131083a46c2a9dc32b2a660e640b693b3034a0c7c9088fa50aa63c72a29c4b128a62d848d4816d14ed514e25886bf070a1b6c19a945302da148c29385f90c0620a43b786bf070a1a8c165831f061a080c0c58d27834a349aa9ccfa51f3e155478e545389620e6453b95330d2a4bdc8e792ed099a010479a4b17904e40a441483850596514c18f87d5162d54de1c283350db6532c1cc8fcd2a6654dc97b5453904e40a4a2994f98faa2c12a29c8290f2e1afc35184b728a61074a6594f9049e1a5c53b54538db60e1419a94cb07323f3481994531f8e54de75384d109c63b8c928c105255a04f492854539f9615442a98fc5275e3c82898c68b2261506e2a09452962f1a2c3cb876f0d46462c18686bb162e080ca0d4697a0ee1a5c2d691f3156954be246864eaa47183457254838c6251ca9d6c6bf0d460b2c36384b10d3213349d694f90bb644c419f5331890a4cc2104c20929055486296853115b946c62ed94f88d2f1a5c1eb9305099a131c0ad868305f544c634c8563105620a488b87970ffa129c8f584cd09fe0f1c89844c58d2a41dc1eb85ad23621312898c5790d7a078c89854998a5a4832189c049008e0c4aa14c6172931506e2d69516a65b)))) (q (q (q (ReplayFast.packedGroup 6 0x361a82ec5b3150140f6937881a9fcb3c5470182691e313f6630c93969f870e048414f099e5e3fc42ab8fe89c2b3e147a582691c4d38261578f8a99b7155466cc5531fc532e615382b111a51b6692586d8994b0d8436b4c4f89524722625c6170d1216cc99b916492a73f9473284591fb11f3e34487ce8fe73fac7ee84591cd101a603489508f9712dc8b8406980d2014c02787cb127a1fcc4a98c51096e13f435a8059129a243434491c112620dfc83947f380d21fca5dbc6b3096e271a49ac4232ac91f2e3e589310a5a01a4029804d09fe2edc49a84790832120c24085590c7a18e43e38cb912a52ede296806909fe2edc2ac848d12911fce03687f30a1d2ede2098053009e1f243e390b1201a434c3f5903d094e24e44a986b309f91f2e0348053009a13fc5db8479126a12143e54bb789fe120c3e547f38d6612bc4e347cb8a5a2504947406989fe1fcc49a8951194a24f429687cb1262312c034863d189e254a034c4ff0fe624d44a88ca5127a1f2c4988051003e0074034802121262edc40a90ed221224e429f84e12a16254c663d08100b12ede8fa894c928342c487b90eb0caa559a3e5c52d00a6013420c89490c16250423d84830ab21f2c3e487a1216243dc368865524622eda4a0c4190a5a17ac31e863908d6254c02c9081104e43dc8e290ef128132963f9893500da32925dbc94900a60144026847b0906192c2d690770b4e2edc4a04cb9a64e0162627c6210dba313c4a44ca58a66143a3f9c7f300da13fc4a6850f12a21a248d2893120ee16b465c86b9100640346498ca512a532e634e869f12a62c6402c4ca58a86213a649c6310a6d31c630890810b5e4c3c41547f398e2254c27f8941163201644a487f3129931c64a084ff129a1a2c8fd890c98a301b42874bb78b5e016258cc6370d62524a1cec3f727c10c06344860b0c4a1a7458c8301073a0e7c990430196321a2430586250d3a0c04a22915d10552c6630586892a7e4e5a541c61924cd27267048e1504720852007c121001e07ba144c24b0511271e027805309f91f8e4bb897300611bc633b905c889705f422586770d061bc23f0c4d51de11bf61d683a71f5d149631a82cb06ee1abc10585970fb61f8481486fd0ee641b483e907a87a70f4c65c852518a2175c9598c708baf3c242eb8375163210ac1e98cb919b214c41b687e30a7232922ebc5d70a4a31441e98cb91392271c8b48cdb26c62a0a2ebcb190856149462883d31972175ca678cd9176e14c41b787e30a72324c24e8fc28baf149462883d3197227244e381770bad149629283d31972532c5414ca5992631c424e90dc8a4b3364292882721ee32941b38b18994b0f4c65c9563226614c466391a918e114968b6852519b632941e98cb922b250f4649516d87a632e48e08c711e1345b466c452587a632e4784852502ba0f4c9d98cb899a312dc997452587a632e466885251e1314f4541452587a632e49028c930a4a1074784452587a6149465c520587a6528c65c4f0998e212742428f0899a30f4c65c816d15052d9610194f087a72c641e98bb719b214b41b79205102a43b4668956b150655b41c88b650dd955ae66c852d06e63eecab68a8299a3336c8b487e298271b1498b8661292d0f4e66c8b1907a6314460994af1505304e2968cdb22d20db43f143d396323364609956b1506336458c8c1306ea0d9c12786190a5a558c40a90ed2ada133c66883d3192655be31e86ee98270d9c127852d2ac6205480d83390596304a3f1ccdb0fc6421cab1556d8a861514652949b192555ae1bd8cda8ca318cc328556986563e5aab3c52f22c9558eab186d6aacb18f424055638c322c628b4c37f18251f8e3f18c1296cb304c3598ca5099e334437791690c4218f45b28c9306fa082c2cb87e10dfa446c58c46cb8cae1b4a2cbc6ab0b2d198e34c86cb0bfa10a43314823884614e441154f98d5a53e216dc5690d6a0fc431c833f0d0a16ac89d82daa8c310940648480a85b0de47bf45e58d8e1b4c40e88150bca5182941c5690ace173236fc24f06ce0dec328c6df0ca2195c9414651a11e194436f536186ce50b21c2c38526c1558630586d2aabf1f0441687c30eee1782aaec24103f5556e16b825f06b1556634c82ff05f608fc8f05557a10a0aea2efc5170a2a177c32e908e8b2f18b42cb501d89521a9c80e55558826145aa15c37d2855554e96591eaaaa3023c018547f8d9651faaa7c24f06be0ce2a88c6650cba19541b0837b28435074a8894210da5553634c803f05f9515e0b5918689b31a6403a803f00e6515a23fc2b113c10fa6248860d29650c0e26b84d907d20c0c23f812880ab1c9c37980550241413e2a191be9b43012482747f38d3e1fca378cda10de14f5e1b093d6aa97425c8d055498cca146a8a9c6a122a554de2b19536a9fb1b1ca7e426383b2098a9a1c69f2685447e18f911e8ae73e042b98f3aa7e706549f95543a31e4e5aaa0c36106f646b2a9fc6250d3a207440d88150f421e5c806864d0d760e8c18054df86fe537a8aec7a122b930be1b08c2ea36f43b48db553b982a0bbc62955378c2a404299fc177267e461aa8ac37f0fc517861bd85e0a9bb18cc1c090e8a8ef421c874526784960cb22f0d0e90dc21784933546184aa525a929c105027a494a53ec5af14f950f629d8a82a69318948744c399872) (ReplayFast.packedGroup 6 0x1bc2b381fd00a217d42ff8561034a349c3c38413065236743d5887f11f623d431a861506be4c6a3fac4fd0a1d1fb609e8dbc8f57159c43d88cd116a35b445c472182e6073a35bc19f1b0d173622b84a286c7115c85540bb8ad2115c8328d5d08b2357c6b285670ad60f64215844719d24f6438887270cfe19b468e84c903124ab49d28d3480bb499c2b4805d01763574832836308ca35921b1c56920ca02cc2fa85fd1abe11f447f8d610aa2358a05dd2670ace15ac05d844707b210ac1b1928919e90d8e22380fd016601041b1849980a619cc33f86810cf219b4264920522950d8e0298c5b02e7059cab840bb8166499c2fa85fd0cfe15a433680bb24ce05cc05985fd0bea11ec2b385ff0d0215b433693791a5255740c081871ae2410c6d7835706c505ce0b980b30bea17f42ff86810ace15a416f847b1b8a4de4acc842b0302061c6a38daf06ae173424c8c8f00b20d9c57545cd99122ba41b38c308933102406f85af09321eac38c926285bf17d42fe867f0ad219b405d4173816617d42fe867f0ad219b46df80bba0ca11f447f84c880bb499c0b982df0b9a01746e684010bfa0f6c2fa80b308f617fc2b480bb1b6e1adca9f943d1b060a8c1428b4e8d6f36dc6e680b30bea17fc2b385691b1a0a7c1408b4d169e16bc5a840bb9a5617f42fa80b308f61a042b4856d0cda02ec3fa943d0d6e367c8ae8d7505fa0b8c5cb46b78ad225bc02087ec8177373402280b31b1a35bc11880bb02ae17f42b385ed0ad61ada05dcdcd046217f42b385ed0ad602ec0ac86b787b2114405f80f522da34e205dcd9f1b9a159c2b48dc70d6e3234ab58c8680bb159c2b583d908564a24223804519f6100402e8cef01ba08c405d872102a2064c97d4721888e339467180bf827a468a05dc0dd088e010467380bb19ca498c38e8727185d02ee67380890462037420080fd008a02cc02790e702a2451c0818ce30e0e051c6789053047e33b4675827f03a602ec7a787530e4101762238cfb00822aac6738089017e017405c871d0e4e30bc672804f0fda33c40a38ce2817f111c07e8041017e09e49378ced0b220a146799575016619cc33f86810cf215a43368cf9034a219c8a54aab888e2aac0cc8cf8817f111c059804119ce022405f871d0e4e30bc672804f228e040c08f8ce2955703f462d45cd87b6173406c80dd1556111c9c08cee8b9b159c2b583d908560f6c2e687110e3a4f645558447270233bc5c080bc98b719fc33692ce970309e413f916919d92aae0598aaa8b9b159c2b583d908560f6c05985f50bfa4a242e68447170130be9568ce297031c9c2b385690b9646341208cf119d650146714aab8bea17f42e6c47b19ee17fc34085670ada19b40c081872aba0d5c17f8db11a560d8c6ba42df8ace15ac6af844707b233a4215928882e70b7c0b98d6285bf05cc93385fd07b617d4059848308f64de42ff86810ace15b43368181030e0d5c6d98d2d24fe159c2b681ff06c635da0b9c5fd07b617d4059848308f6499c2ff86810ace15b416f817326f206040c383571a8a346c94081ff1a860d8e1728b81173a0d9c55541739a8205cc241937882e717f42fa80b3090611ec020817312fa42f40b38a5882e717f42fa80b3090611ec2b6856b06c613ac296817286c717f42fa80b308f6159c2b4806f00a225bc2e6943282e706146ac896b02e630ba16fc5fd07b617d4059848308f6010433f85ed0ada15ac0ae80890a4e0b7c298852d18b625aca89803102064d6c9d042df8cfe17f40ae852707b617d4059848308f6320c2fe815d07b617d4059848308f60ff406f86810ace17b42b4856d0a56565c24c959908a232246478af10b5e566c0c3956525022e740ff82df05921a4c1b1559b8ace15a42e48d66ab33159c2b583d8ab2f1eacacac719279955962ff8681030e0d5c61b4d8789c615224ccc6110d1e431a3c3d5650f0e014403785670ad226844648999133a16bc6c344478ace15ac22355939b9611646e1413382a204caac8c04f022642f2ac7c67f0cda1322ac6d29101454d6e9ad8164ab1754845725589933a14b44e25551861622e285ec56d0ad600f4aa8428f846e0a3c85e558785220aeaac2c08301c6028aac1c2312581560604080a2a3230a448c8557f8e4a4e9aabec435015155ce083957287d70b9409040119e9e164400883eaaaf7066c0e755798092089c380527d8ada159c93e55778016028aabac15122d955ce0a28120aae305a4851556d86fe2caaab5c5b10b5e0f4aab2c5f50bfe558e02680510545550e32690972ac154fe2b4856d046e0862a85d54d120d476e092804b0802476aa78c24f2a1d35b618b81e91ad95136356862f07065132a51cd651a5e33e43a18d3ca87b50f46df5433a8663572a22c0e304d24002a1ecdcd0b22360aa19cd530b22359a9b6c5690ada4db29fec24328c5420e665908317754e061229282a6f317f42b385ed0ad611441ec53378ace15a48c6532f99d235541348d50a64f550c35d530f8d3e4ff2937c2372179111e22383d8a4cf19fc33684cca46337042aa8dbea40b15a42b584e707ed46a630b85310dad44ae89591329923188c3138c90a2e303b403e516d833a073a8b4c23b2179365e3248d96a2bb159c2b69430a1df359c9bc8d54a10707a458e507d801250ca839c1132701361e6898db9050a)) (q (ReplayFast.packedGroup 6 0x34ea336c05d1a9215546a545ffab1e339c67293a519f117d620087928a171c3c392850a8b9b033c2b4856d043e08646be4477819e017407480e71b190faeac783eb11fe34ba1f5c05d1a5a34a41f5805d019e348c23b8d31266e0ebc6924477a4ce111c671805d019e348c073959908561734692936d08ee34840798cff27b209fc38687192a6917360678d23075e017223bc401019e499cac78d230462111c671805d0096039cacc842b038a01040ad847719fe013485f823f1a3e09a48008189027e41cc68c4477a4ce563c0ad804120a634842c88ce3019e348cacc842b0bea17fc2b480b327b209fc14e871111a21d3c03e8f4f047e074c68f428fab1e499c2b484770d6e0a3c6a344779a1223fc688428f8ad21adca048dc2819f499c2f695990bfa033c228938100ba0714020856908ee013435b828f22ba35a4336940920e6375c6e18401294511de23b85cd0cd91c8607093a70cf348fc9e4466d819e52fc02e447788ee17b4933958f2b3217f4067845101fe10ac2fa8d1119f24f64251871109021c9c90292ad1a79173623b92672b1e17b4acc85fd019e11449c080ff00ba010447f93a50b9a33846898d091a0210043a18233044e341c9da8d048b9b11dc93385ed2b3217f40678451270203fc215805d01b619b42e692888cdb345467d8cf519ca100405f82272a7e33b223bc5ed24ce56642fe80cf08a203fc2158ce31a5e128c22b846d251233fa067d26700ba111c067867887d7155469540cf819e061493384472b1e017423b83eb0aaa343c6a58dd1274e23fc391959524610fae02e9267088e11dc1f58145019e06142b685672862563c6ba8d0d1a9201146e588ff270248c46e6822d080213aa23bc05d028a033c0c280f724ce111cac780410cfe1a04026808d051e428c081811d02aa481403e84772462087c12287870e0e0ff42008dcc819f03dc2b685672862499c223958f00821c8406795330cde17f42fa805308f60144021804f00ba0fac0a2866d0d020bfc2b492310eca35d46d88d3905ca36f447b83e511d91d9602e855507fa35dc69d8d85044202fa067c05d0e420514ac7856d0ace50c40678d9d024a1ca43c387650aaa35dc6d18dd1045623fc6e0804b10ff0ff4833476580ba499c22387648fa710048334787839201723b2cd9f075636c2390c05d24ce111c33ccd2b0aaa34b230ac5670ada07ec6b545c798de44922b5d3e90e01158607894068a1741f405244eb820e1c1a24cc0e701c233ba23bc04b009235fa1f5c0e926f5033e01b80391a3d02ee1d78d9e80bb499c06780bb00b90b7e06381ce8177563c07781590176073a0ffcd3f080234da05dc04d008203bcacc85fd0bfe17b42b6856b032a18542b08451006244dc251405d86ae033c02e80bb24cd05ce1838d7881770fac0ff8173008202ec02982df0e42111c24c43eb8cfe19b496340bb817605cc0e780410ce619fc34086790cda1c8423b818707d6452a23bd599008219fc340818f015a428c08e83eb833e34420ffc173008217f433f856d0ad643849f684eb00da073a0b9c5670ad61e1a067c05d24ce340c0679381266e1f4c933805d1a06033c9418d571aaa08bc6af80eb1a3a051c01b856b0ace0f6402680410bfa17b42b6823b0482354c6a8850b009205cc6b08451011a00c408181210e521cac833937f20ae0c249028d3482e713fcac740cf819e03cc251846d1ac904ee1bd8058819f359c6af84091a3a033c67480e5027605cc0a381491aae54cc6b0417383fe35441478d530092359c116803900821c043928173253a35020b9c28f1aa603c4026856d0ad6025483980311a6a040c860830b2322356a09dcd5f019e33a40728d1d1ace10240ff8d51045a013402090ef265e22740c49073017e34d2067cd1d019e04ec09e81491a6a358428784e31ac9033e026856b0ada01040468031020634746af8d6703fe354433f866d10fe03ac6aa828f1aa6074c0678279052205cc1f581210e461c2c7a785c71ab90fae16e94a90a1505ce6ad8d51051e354c0818d1d0cfe1a0469a811d061606143b28d590e460faa067c04d0ad615b4020808d006203b433f86811b26033c23b8173023911de2fa85fd0ad206d4097847690ff359c0ff8d51045a357c204887f009a15ac2b68041011a00c408187071a3921fe33f866d0096011c6ae8d350b8f481426441ff9ace013402085fd0ace17b42b4856d0ad607fc6af840924fa355c1198d1d22ba56640a38d5521de1144075808d0062040c38389bd2ad626ba0ffc04d008219fc07981ff047e171c03e815b23d507fe2b486b71aba10042238ce9006a159c2b68d5722ba07fc82d8d5505ba354c0718d1d028e049439295788fa7111c9c087d319d2355407185670ad60f6421593371a3a355c0a380a90e221c9c09282dd1366142a3e9c5670ada557499747878f0e0f623d5cd971bb91e1e2fe85ed01fa4d9a30ac56d0ad6013404686148d6f11a483246158062158633f86810336065408e43578ace15a42e440bb8ad201340288d091a26343c68285912b110176933805d06ae02ea1b1c6090fa50d5e93383630cfe19b4264856908ae4194ac980410bfa159c2f6856b07b211440c0867f0d02115c2fe85270d6e04742f6845101ea02840ac80b30bfe159c2b6856b2a26061c018928106ae450c03492970ada) (ReplayFast.packedGroup 6 0x1a7413286db00e6010440588051006203488b90b1236e1bec9108517094e057442684cb09fe143c2ad81c528364df2423d16f2312454a09dc7ef0ea215b4132842f0bae14ac345869d10b243ac8db87c10f8e200c41690810276211c28086bd074a156a42cc56d085e1a7413284a70952211c42c885f210204ea42fc82b1052445c3cb8852827704ec2b64859885e09942b685b102751fbe3a8856d04ca10bc2eb869d0dc220ac4148827222e1e5c858902921d645bc253866510a616b42d888470fdd214e345804124421ae427f84cb109b1a6448148478ada488c41bc93705de244a3f7d54f00b117b62b6842f0d3a17b43f786e08bdb096c295856d08220994217868b0d3a010441488270f2e42c48758517094e05741ac867105a2132c27f85ed0d791fbe2eb856d06fe24a23a8c8a70baf15b4132842f0d1642e48af90931282420440285d711160994217868b1132223c911945d1101175e132856d23c60574309842f0d3a1a2ca4c83750a56472433290b90bae214c3a8893305de24423a8c42f23ea206c3b3881d222e09942b6825b289e0d5433882d106b6210447584770b4232822ebc2650ada184c217869d0d16526429591c90bae15b41bf88468baf09948f1815d094e15b48499081085e1a2c8af85d72a2215b402c8937264613fc8fd890a8baf513c3388720885f1adc4eb89610a6200fc7a68265114207a43c988fc84cb20dc35b856d0d8601c401e803f008210bc4d889610d2a162c30385d7094a0994450442f8ea21a5439042658c4a12447138f4b1fa2373c325842f04ca1fba420c69d00821a248fa881b102a1e5c87686b922a613fc26584a7096212bc875897e906f16b4020803f281e26c43a8c6b712b626d444a856d23ea2054410900d0f1e1d44152836d12360dfc3c3c31f07611d462b68c9312da15b448d82ef127e422c42f46b7807e40bc039804100ea1d4435b8787136a24a4198911e8f0f15b43a887870fcb1adc2d6803f205e1b6c3b287e50a5a313c41b8983135a488c2d989aa906f16b42dc85b11312488c2ee47e5933e16e44cb46b78b5a00fc8178073008226c43c3956b1382488c35b478780e200f402084a3089d1d563aa86b88ea301d401f902f0ba201cc038803d00821d444eb84c7089e3fe428784a30a5a40cc4d14751807e01d481785d11ea23af42b6869d0f0e27344d686110ea223e43c9c6990e411e1e3c987210d32111c3c34793860215b23c3c07300ea0cbc7d447518d120b9417193268adb00fc03a856d13b6274c3c3875112ce40bc4dc85d10d161e4c4ee87210d32241c75e8f5105ca0b8c81e91328f2715b43f289da8ea315b40208751120e1a643c9911913511e4e3a8856d13a6276c4ee86890f0e559c40d87970f261f96351892c8f27241c34c80410d721aec27f831509961a0ca85478780e601c401f804100ea16b42dc940f13751d462b689d313b62774344803f008214c4a83881b0f2e1d44a0785ad23e624b23a8c9db13a610ac0388075137217442dc84a509223fb2390c07300821d44390476580e6010426390330a1d1d5627f84c68e1b158c882456d8e1a15b49cc886d0082131c386856d273201cc27f850f272a213442393d710e515b603980410ad91c3603980410e1a1d4625786b68e1b1c34390c04109991c363a8872100e6010434386990d2a1c34436885910a6210442f852d0c224d3c3328837064653ca3a8c7210082131c03984ff0a1e52b48f3886d071e211c9eb884c8e4301cc02088730e1b52b435bc50f098d19b625493168c2b182c36b45ff8bda23f418b89228bfb0dcc0c845ed863e0c8c47145cd8cd219d4266456d8cd219d4359850f09950886110951c8a17184430c889489331a249a54477922225e418c88ea888f24a4481831913ad0fd630c94f087d7020406c958d2a690d5e2b187e50eaa4502147c3f509f907fe028804d0c0617e415141fd82f20b64a2740cf8b721894308869d21fa20ac9f79019222e4caa05dc75102510176933805d019e02ec24c844708ed02ee02e80bb07d6051406785670ada0a3c0ff821f0a1617fc3888727024a0b740fe83571ad24db4451450b843e08c41168614851f02ec1f592672b1e5664215805d051e1c8467c88ff19e90a3e02e92670176142c39885ed2b3217f422883eb085615a414785cd020a4ab43948d170e2613449ec900b19e91736ac785cd1b86481469e45cd91fe34dc9d28d4683ff0174933958f0176142cacc83eb028a00dc215804b07b61c0420085cd0e4217fc3888727255a0d5c6a68dd7274a07fa2ffc05d24ce566421583eb0bda17f422885cd0e424f641ab8d4d1a2650246eb45cd8ace15a42e48cfa817701741f580cf24ce563c22385cd240a5644918866d00964e9c39485ff0aaa02ec6c645ffa4ce563c1f5805d088e1734ac8866d274e1ca4285871b240a48c40258155009e051401b80411b920ff49e690671a1e087c8b845cda4ce111c02e83eb028a00dc067958f0bfe1ca42e68dc91b2234ec0238dd111fe48c41fe9067046208bc6e993371b45173693384470bfe1ca402e80cf2b1e15546c68d391b96011c47f9231017702ec02e83eb028a00dc99b8dcd0b9a1f4a2ffc3eb00ba17fc2aa92ad1a7117fe1f592ad1a75142e93383eb00ba1c949d395990856142c95685ff088e19b4ac88d390aaa))) (q (q (ReplayFast.packedGroup 6 0x252a13ec07304960a9c00b836d0c32033c9cb91331361033e00a88151042406c3c7833907620b1418a954c80e7033c1bc8072819f00fc02080150d3216242d6832f04960a9c00b836d0c3201c43608945125e18a42f6934d0fe2194c87b875715064c7436b4073802e01cc0678995123d033e00b868907a501ce01f8041002a1a642c485ad054e005c1b686290bda4d343f886571b7501c61e480148037016c65c86511135005e00a8699007e44a44a7801706be229a00bc9d7129e24a400b805b11ba0954802901b0f120e0c3c3401780b6237415388a6802b016c00c8075019e01c413e85ad002a27344b18587136a16bc35b89c2802b01c400a807312aa257402d88bf0c16005c2b6401584fa16b402d80730ada161c2858015113621e44458017a57e20743d09340802b15b4348805b00e6005446988c30c4e12349fc40158d8209f42d685870a1615b41b780150c521a4403993f9287212344b64015849609f42d6858700b6033c00a80730ada005c00c801b0fc626b431a8cb906ae104c4cf94c110d109f6038856d007e09f415e895d11361d6481789ac857b09f4038856d007e0af44b188a70eb240bc4da42bda0124afa13ec05b00e615b446e88d31186182caa592be842f11647ef40d39cd63f3c1428f7080e301cc02d8071118625cc314897b0c2e15b495f82af103a1e84248864e80e301c402d88d30c4e15b446e8691090e4fe443c4071842e1214038805b00ea0af4039842b09420054069856d007a0b9c154827d04d210dc6f142e78c36092c038805b00ea0af431a840f00e610ac250856d007e363c7468f371b160b9c172832d28e61fc440e864f0da6273210bc89b042e229a21bc05b007a006401f8deb1c0a3834171827f139109f64e686170ada1a44360863500e201cc21584a1019e005402d80d3007a00fc0208d731e923914702843710d2459440e8815285253f4141894507223d1210bc4870c1a01c4039842b094215b401f80410d821a4410b86d30da209f421b8f4905ca3aa213ec03d007e37ac1728e04842f121c3068635081e01c4039842b0942033c00a805b01a6006403a881d102a1ea43d0864f0c9616b413e845d1a160f6ca7794b904f6085c724427d890e183402d801900ea09f413f94ef042a3602039c073019f033c4e989dd00b623842b692bf103a1e8432c85ad007e01042ff940f137117fe067805b11c2277495f881d0eb65104456407380b601cc379883c80e701cc15785fe8de717fc039805b0de60abc46e46f38a8a1bcc2ff863d0ada182c390805b11ae248c386894a8e4315b434886c100b600fc0208075219e0e44a61844b0cd21a6c358898f1346173c4e088d7124612a42c48565058e082c3fd89b10fb6429a386c38324391bce2b6868d0bfe01cc02d801900ea0abc19188dd257e206c3cb9487119e085445b917b28f517fe039805b1972226a039c07500e60ccc02d8071058217fc7bd456d80b6240c45988f911c60df42b685ff262221f235bc21528f51a4e067805b11c216b42d8947b119d09b67be8e1304da3cea328c05b19720abc43c46138d26485a2c5c05b04aa093c43c40cf819e27342c582af019e275c453869d019e27342c5863325ea202492689b5120620ac34c87a10bdb00fc02094b10b12181ca25458b80b6033c46e4587807e01042c3444786c20e1c2c540cf888e01c4067842b094a175e29884911fd1033e2eb84470e42258434386990d2a239c067895a8baf01c4020803d089e128c22b803f205e131c03980750a1e174426887e51ff63f4c826874d1fbd111e1e986890d3a016c4698633088e46ec8b3458b84aa1942223c89b00b600fc2c5869911a6257481789ad0d1e205c4a28b1305a20d6caa682a70702111a2c5c05b007e234c4ae88f9049640bc1b5902d054e50dc4d6456d8d121a4447e4563858e1c3226cd0fd08ef421ca834447862a44aa217c37f056242bc80b432f807e010430e858a84cb189432640bf808e02fa09dc6252152425480b405b8d6e016c21782650ada01cc0388041121e0bbc49783c911ce258c09d852d098e255c28794cb02ee427a09dc2c706321a2ca79888880b7016c09d85ad04ca10bc2d8832f00e6010426387650a1e488c4cd432f84ca10bc09d86b700e2127c3c9856d00e600fc03a84d908ee229c4bd81e9090a0cbc2238f3e88ef15b48fa881d1036205488b8767201a324c445836f1942244423b82c70b41136647589031926421c8fa413b8ada10bc34e826502761364649888b12f614c442094470d3207a447544d980b610bc132856d0eca224448b82ef12760f24477922125fe47ca1e4c2d109b104ee345804110521e5c3aa405b88220994309842f0ac615b43618279006614ac2eb813b0bda141c284897b0c621214649882b104e20b43d187a90f8a42c437d843d27f6116c22f808521d6145c66a80e10792012c9c184ad0e3a1c6c37987050e1e093402d45ed827615b421785d70a5625ec265d021206e324a09dc5d70ada0994217868b0d3a01cc020875102760dd437087ef105620a4413838d222e1d9c3cb90b121d6129c42985ad0b6217b4265850f244621922f6c84d246e24a209dc7510bae14ac2088265085e1a2c2b6869d008217b43f7813b0b5a211c40186b90d7613fc40684cb0d32111a406c56d095e20da401c56d085e) (ReplayFast.packedGroup 6 0x27c22b6c9f10ada11dc57f456d93e2228458688a715ee12a4587856d1581229ea568a9b05762c2c1578f8891471a2498448a1961a228444cc9f10f8f150c29e854515ee2bfc5748501293643b43e388990ab122864f8853d113b2bfc44dc52d161d22662468b0a912340a487b88910da91d9656082ef161911de4458b11161e225c44a841d15be14c423b8ad102fa53943f28af706b61d9223bc477158122560b693c2911714f496e476593e2222c41390f70dae1a9c2e985d90c2e1d948ca8adf15a24bc457f48918a6214b456f8aff18164acc0ae922915a1223e164835d0671222ea8a8ac0911314c423b47a58aba1e9436b468580ba1a12442d2b315bd05e616c817906a5220658e849115cd146618c86a30d7911de1bf86a906c20b2c28c941d102a329202ac241048e0bf2002c617262a45ba001c4772139000600380050006000402a92a290ff04149bb487d81de4e1a216c60d0f4210b43e2487986fe403ca8a43e986ca0fa2379c6f320611eb607486bd0d7210dc3d648778216059205dc2b1054e2d2a05bd1b310e5002e43986e121d21f04919400984464b9438e80b70012002c05d4873905a4d2491d83d28677199419d45e586f2179238dd4910e35104620895670a5e4d4a2f2c3610bc921b663793bc90d3024c05848658552519a431c61d0d9a1814130802f0061217e01a8039056209c23b2c36106f6423c413902921ee1b5432b8818897b12f4331403b8c2200ec3b247dd85b21f7242cc37f2189214ea9392a08af302dc72f403ba22600e401d868f0af121463bb88210a5a1b5a426c10b02c5211e184948a802b005485f4663802a198a420c015284520f600a904a906f00548ec4833802a42b2412c01526c5205e00a8da4897f005425f480d802a5002337c0150cdd147600a851c901300548e14803802a45223b4c0150ed1200600a8f348fe3005487a47ef802a400a28fc0150a3d1f9600a90068fbb0054865441b802a106a3edc01521a11f4600a905280630054018407d802a01f23cecb49054e2b6a3c9c2690e591e1e70f82691e851d96347903a8eb31b24a71475782d60e44a844755a5da129217cc37105f11d46a3b95608e9b05040944055806e01523a5c61718711176025845c8de31a0c378472d80723682390c6a32a511c3634894f2865b012c196412f8a8204ba03ac52b00e91c0e36691d28de714cc66846b782f653522cac6890b290e0e1c194f888ab04f422a4033884a00ca349c36d1fb11a2e06d938288970e4422546598a7224d2328c0d92a69186e34c91cc85f31a6417c46078a6a2eda2ffc68d2631178e36285e287370dc41cd45778d1a15da2f6c6b5245916d636094288b171b0ca4145878d164c922bac6c5292d15b634488248ad71a3490f451986fe5122033c03b00cd132e00a824521e91176074887e889b28e41b0836d13cd0fee78f83a51f250fa687b902905924bcc2ed83388793013402983c908f221dc1fd854b10ae014c026842308f621ac31c8867213a20ac88b92a1107e1e841f48851079e11341e388750c16117443185af0d1e15d21fdc877079240cc1fd886f10b6214434e88752126420436e88670c4212de35a949287f70f2420c917700a6013423d8639079e11341e3887710c621ac433886f0fa24c021e7c5eb0be211ea1e4c877096e0f3c01188550a3221441ec856b0792153c1fd84ff099621ba2b5c8510a6221d228cc4b710c621541e7887510d631c443385190a9e470228cc05300a201bc2e8940a8a17254427cc9d905de24aa25cc105027a1cb225bc855096e12e41e744b7896e21d4421869122ce20548068c9310dd12de25b884f10960bbc43744b988ba214225bc4b910a2215443a8531079e0f242a784b7267d12e61e7841d02ee4fd222ec41d22ed10de0a6814b0d790fee25b8053009e46bc33484f8879f15341e743e780da01ac0e743cf90aa0f2442d852d10e90f26029804d12a50d5e8b7915b10010bf634c82fc867b138c8f8432f84d65612196c40100b50bfe01a856a801b1c7c3ce80b9001a0f9a17dc3bb07f60f3a173c03501b21bd2167c6cd05a24d72166c3e524d50af603c85ce855b00547fe87dc85570334320838d232504be00a86410d6a0fc42d593e128c2084c86584b9025e13f213ec0e1279107ae01b80351bcd04ae350850118b9033e31387a10f52121c8da4075892245bc87687c72a5901ce0a384ea80e301c479083a31e3901c61d7953080b700e492340418d320b5417f403f82264f2a01ec143025500ce12e80cb013d00b63bf87770f82208428c801b8bb21b5a00cc4e7254e00b41fb4017802a1a6417d92f90d061da200ac05b0066005c465801511ad005e019805b11ae005c347805b006622dc03a8019042a01c445d86931e8e2014a134015802e00f4038805b006622ec1b08015007e01042da86070036162c0679396807b01c402d803311760ddc45b4033806601c40398884806701cc450803d00e620cc019403d802e005401f80410c0e16d42854033802e1a241bc836104aa01cc00a82dd007a00cc01f9397067a206c40a8821019e1e5c80d878f055a0aac19c82c50cbe0b34167954d062a0ecc35d86bd0816053483387030e021ca43a5870f024207ac94d8de880e701c4039837906fa242a039c073054e005c1b6807104fa24fc895890b063e)) (q (ReplayFast.packedGroup 6 0xa948f5868320b2061c0c18e270eea22421b1c72b0a0a051c16e81250e521c4c391871901fa005c0c3836302b2129425181cf0856115c15882af056a0e8c05480bd1c4606846f243638e5603f40c986430c9247ac96b84c70d060f1c25282fd094641dc82d93a9056211dc2d7836316291dd607182b121b51cae1d78193208e14140a382dd024a1c8c3cc83af03261cac15a814705ba049439487131c060ac405180a9010210ac72180f309491cae34c92b701f213343418675096612bc25284a305fa41dc22b905b1e2e046c791939d1e49164e08981348a0b0ad40c986491d6214142c98183030e064c11880fd1be239dc01a80830e561a0c25782fd239e3ad4252814f081610ac83b80a520b61c3cabc8e8a8e5700d407e91eb02b2129425181cf0856115c05292890e2238cc234819b1d5e39d40a092c08b2714140c98649002e0ea474d4017a0b21a0c8f581590d32133433b80fd256e073c252818f033205a400b89c70a1d14161d78e7e87db0b5434c84cd00ba111404e8768873f4164341828085330a6498643278d3243fc26442818d32064495b84cc83273ea40c99150835306a486c409b8dd206c40bf8395012a026c14e419385ba064c1408e97064e061c0c18e171dfa3e8c071810702461ca438993c9085610d4a018f9c864f3a5c028905905ee3e4433b868320d208d481f832707be168c76c8e1704d6038c47f807f0102020c4068e511dfa0fb49f9428185020e7c0c18ebd255a1ca438982b10a0a56147884505830e38b21cfc2810326014482c93d305ee19dc34182d320d208d481f930d0b460f7c1cf82990a0a4ab4394871305620ad41d48e1d2b02395a282c3a91d3d0e7e15285050b264ab4394871305620e8c1cf459387463a92282c699116e13341df8030873f3884ac28f048503064ca5a82a50d320b74140839f028e049439487130a0a061c0c182b1123e1eac6fb95851d7d141619383a91db90f7e93991ea873f34c469989171ce50a060c982dd0502051c09287230e320abc15a83a307523b847d689290306396c9c18f04850301446998e731d4a05444948e3105020c9c0c38def07d609a47418235207e0bc49ae8841026d0c9e0a8805127a60bdc0988235039a01f20c9cfa903260a9411282dd02823af495681050e461cac397870b0eea0ac415782b5075202fc1cf8309025a0c9c10886ab07be141431185930fbe1bfc3da880b0d72195426b439f9ebe061c0c18e0b1df2020c47f41939d7a52d416e8193073e246a0c9c2b505620b741d181470752049439187290e321c4c49181931dba061c0c18df721b63afa0c9c2a50f56064a494c15101de55ea0c9c1510d923d8c6dc89290336064c72d80651e0924a609b81310d660b5491247ab8d921a640a8819d026e04c43599393215644ec3d58fec924752d47e7891f87320674779491b8d32369c6d48f951db2245e0a8819d073204dc09886b322750e7e158839f056a3e440c381831c2e3bf486d810707971c443938122800f05149d384eb0e52001c3ca83ca9227243c3884227a532143a112c225044e08c41118f5a844f08947a982271ef108961128233045e3d5a488d2bd0161243e119949e921747fc01846f185b21bc2483c3d30922123462f400984fe0022481c5f9013d23fe61e80a291fb051c38348f98dd2069437548f79c9e11647c148f59bca116471248ef9c6611647574787845608bc79d426d84da45543c348eda5be3e12150ce991c6639dc73a8e8b02820a82475ce37033e39a2473c31f085d238e8df805891c30f4401848dd8c32092c36084130c6a23743e287bf103a434c32a920a91bb1984329934e8df3123431384130a5a116c37c950691af17248328c8a902718b440948d387aa16222c5c6310c2e0d9c1278bb30dae196c2c5881c919f12a48c1949a8d970d9c12786190d960ce2466c5b32685232e8df87b903620e52461c699294122fe026801483e3115439487130e9207cc0f8805f2aed22ee0ec81f8916f025404d829e801f051c171800e916b055411c883d043241aca0a85a2916700dc72e40118e161e6400848ad81f24f3a3d6c7ad0ab5229e0ef82188183030425248a181e201f2150c3090541227631295189137014411d807c87132a941c48a8e912f12442468c1e91233bec78586491e21209673086511c4d1f962f985eb2ac51d96184917c8d9f43b48b7456d8bb21954367851288ef11dc587889115fe12c43b28ad1104a0dd42b68b11112e05dc95985270fca2b7c211835b0c2e2ba499486d691232c3c2b68b11104a0dd443987c10eca2b4444d90a502ba2244558889985a222648c34891913620941ba856d1622002c413869106d622423b2c56d0eca2c421b2c69106ca438a442c427085200c20f6c1ed25264ab2412cb0b161a2b042b68b1105de2b44412831f0d520dfc848882721ee2c3c95f938d1f2e2ac41ad92e305a246047e18a9a904b1a2458747c78ed254323b1d1530c9254b22b6c56d15a2209454d888516162c3444e8ab113e20e443e384cf16121d8c560489d8ada2b44a5789f091330dc412f9280910b15b4568889b15fe2c3c2988884904b15b4568889711322bfc41289f09133226c44e889916192276362856d15a2096c1c78b0d2426133c56086b316122bdc2b28501095217fc82f8ab08adb15b423bc89d08ee) (ReplayFast.packedGroup 6 0x2a411f883d017a3f52054cfb51d62059c7a5404185ba040c32480a71d6201841528891020e048c39487490002061c07a8193009e02a4020823f022e0f7a020cfb51d625434020811b1e95040e00080f5030e029c03082a51122064c0ab82dd1d7a041c09187290e92040c7f680eb1de607cc11f883d1fbe0ff405f822302a507ce7de8ebd1ea2059e133937302a71f448a7410382060b740538ebd00c20a94448810702461ca43a4800101ea061c0c9804f02a608fc93941539f7a3af4a8680411ea2046e169826726e622d48a74103814e3fb47fc85511fe902f615a85048153055c9b791ea80c3064c0008157014e060c0c080a90c9208c47588e271f6a038c135803f1dce02fc47f84010b7602047ea80611cc2014c05e8f4a81530b747168ebd01c63fb47fc8fbd086a09ac05487110e4e11540918ef302064f2a05ec0ef047e01f2000c0a7054a0004448904901ce02f40c982dd02a619241188eb1023655cc7ea87230e521c643a4816705e63d2c14b8ee7017e16ec15881f2852f139c15783a70d163f1473081b32675059e053816682a70c9c8244001814e41240738193054a0b741b182970c9208c47588e27028a0494394874903220bcc7a58e1503e600040a94297a0920b740b382f3052d0d8e053818502cd0c9e7f685551ff10a5e0738e2d1d7a051415882b3000222cc38a8f5082cf059c82441f1847e543205ec0a70179059e1cf8649075a3ed205ed049017a19247f185531fd1046e01b823101ce05148ed40bd817a15542ab8fee817b3f9c2a98fe0814f064c152869905ba120c0b382f305da02f40e2815701fa061c0c1805d023613fc3e89041094612942158419014e07c433a869b239e1d6427284db27c2157c5b440a79a9e35ec88a8cfd1b12020c05341f1817a046c0c9816702ae017417692250a1d046e0b380bd0306061c07e819302ae0bcc16e91eb25ae131c25a84af026a1f449d584a50856046c14b83c30e521c4c15a8231064e07c49e48ef6852f08c41b18e751d6a3a146f880470286511208dc0fd02ae1f4416e811b052e1c8c397839c8787049422a81491dd50c9e6fc87df1c490a5e092845502923ba20f8c2690151046e7398eb31bde3a0c7448ead0286038c13483ff0e5902f60c9816705e60a9416e80bd1cfe0c9c08d829704623b2c78a8e031fca011c09e80e303e2054e2dd88b282370c9c0c98167023602f473f82f3054a0b740a98f330462390c78a8e031fca037404080a30e221c9c3a39375024502f60c981670f26046c0ad82f305ba039c19383c3006e05140928729017a03cc45f846d08d2119c10f85051fb902f61e182dd028a0494394803701ce064c3c98457017a08c402b90670b7651c4252907708df0ac423b40bd828a0494391871901ce02f2233c2dd028a04943948713094a10ac7168f5104d248621e1c3270326059c3c9811b02b6115c17682f306e21a641e1850f00ba12bc3ac927110150f0e0738e851c6637c4040826912350c9e0c9811b02b6077634c92b72605054e08b8189034e044c19340bd855e02f4735411b823601dc03c83310325046e0c9879302ce248c0a992f705da0bcc1b8869905ba1294264805d25ae131c0c4844503ba046c3d581250e520a5c7948ecb1e2a380c071938a852f3804071887a8237129433d84af096641dc21582dd023611a43e9411b85ba0514092872901ce00dc252869908de1f1c82684670786046c6228297038111be7fd82dd028a0494391872f08ca0e7677987f71fea13547ef41dd895e12d496b84a5083210ac22b82dd1cfe039c2c9804d012a11a4237839d0fb605fc48b836303ba06b432145939be24a24719415382a61a642648189095e164a491d2b7098d247e06e80e31bbd0e7625a84b3009a0254a04846902fe1f6c2d1839d23da078248dd58d27791e4e0c99471094504b6082812c8c87190c48d85531bda3a043c98e8692370e9c75149179d6e154c759487b9e263b24700822904d21c5405f480b874e3a9a3efc401017d1f4e07381450fa6049415887291c5a1c4c90c47d3846200dc0a2812505621ca423b87130a0a16ec90c80bf1be91f1e11880570a0a419c2058fd68f6b020447f47ab829204f47624643827e0534738436388161004755416783260d8c0ab80fd0e56063c32184a5208205a40b391cf095e0cc4037823f0f8d1e6675e82271de5190e07e81570c8647aa3bac2b1055e21ea395c0fd02ae1a6439584a5256e41dc26686832a1a4a0411f802124e51cae8f584c70d06543411f82f527c50d8e0c9819101f20d8c0ad82810c87129434190772a1a4a0411f802100f90e7e79983ad1f790d8e0c8818b011e4f8c263419386c6064c324839f1f3d141602587d2873f0d8c16e839f01fa3a6400b81870306386477f80e3020e020c09187290e26029421584a4873f0d8c0c9823105ba0e7c78e8e9901ce051409287290e260ac42828e192432028c2158081094a03cc7294505a56e03e40c28f99094a3bfc202842b000d0e8e32482a51c4e3ed4197889086c71cac282814705ba049439487130e461c640c98649054a0d8c321815905620abc15a83a307521dd43cc81831122436c7134799831e3eac70d81970146073c04092548eeb061c0c080f51f563c040e781a127063952321c3630e5614140a382dd024a1ca438981930c92))))) (q (q (q (ReplayFast.packedGroup 6 0x4adc07c84cd094a1a0c215907705fa416c78c8e951f1e3e0477d8e4f044a101406d800681ef062c04780f685a739fc75c85551d61096648385b9170d07c6026832681ef1a6417b90590d060b4c26681fb20ee0f541d48800814f47ac341800101ee075c053409981323cea0ebc23d04860bf20a9c1f120b103de00080a700aa0bd40a9837123d612bc341867b25ae131c97b869900ba0aeca3182c301e201ac07b8189065a0f0c2a58547036205a43ed825903ae50ba1e1d2d91fee3364793432d8c7e4ffc37486eb188a152414693ab079d075e0eb833105f9054e8f58683098e06440c5950d04ce023c0a942f580023ff405342df824a0cb4394426b81c2036c6f04267804201ac94090771001054e259807d0fb602bc0fa83d882373a547698e1311fe0204727409b8aa63e2a04cd3891eb1015602a824723c2026c25780990576015400093d1014f3c647c585531f0d026e02a82472aa5015604c805d00020b7415d809b0cf61a0c25984b5095e015417e8581098e17442e7856f0afa07d48e78f7b1d2a3e040a381250e521e5417d8f8300a6166c21d80308137026405382bb00021a648f584cd0b02026c03d823b0a1e046c0c3818302a6500c96494352186172208dc07b23d6143ca5a800102364e4c96483a2842b182c344954281371a64266858105fa0b4c04c80a7057652d402e80010ba2173c10a857b07aa0f5c04d81870306500c0a9cf7b1d2a3d647098efb1f0a1e1c0a3804901ca041c24a870681370bf415d809b02370e5c081cf7b1e320e947bf409b8cfa232c31b83c28133040c04c868300aa17442e7809b25960bf204dc4af0afa07d48e7826a8133040c1338699099a1604081805d00020bdc08d82fd003a19f404d81590996061c0c183ff27ca00742658159004e09e42e885cf24ee0bd42bd863b01de0264976859f09a2393c7c18f8b1f0a384c3c893dc81371a64266858105fa046ca5a800105be01e403d823b048a0f7c04d864120a2054c25083a39e320e767c581178aaa3e1204dc6770cfa1a64266805d0132026c08b42df8b020bf433e811b00ba17442e7857b0c760e7416f4103a3d6131c341858100aa17442e782fd0af6478424340bd85620abc54c40299c0639fc47f8eca800311440008029048e4784263800100524aec2bd80bd26260d6c12385cf0b020f1c23384b1090e453408185310745121e341947904d5119e8f58451800200a4133c15b2615064e0368330813b14b43d24029805212bc0c991cf00521a0c17e800100aa17440fa857d0b9e19fc33d94b504d61dd43ed809d0312099c049409d813a099e31b826684d719fc33a867b0c7609ac3ed843b81260b7e04e818884d317bc3008450808344cc347926880531a6402084cd0326056400094b50b5a160417e86770052473c13482df039e0e543dc82bc85bf4e4c47c904f0a86504c2f588d7033a13f2134c2692299018615882af153d00a634c806100821334000858105fa0b4c16a8677058a060c0c98159030e13fca5a85ad054a09e408d8029003a097401991cf09a20b7ca0183ff039e04c406b82bd01de18ec04f829f081a198c1ba839906b610ec2338297063e5212233c2a50c1e38543228897049e0ce43be877b0eee40ac3cb85e90ca61ae221dc90705623fa4a908b1e87ff09740e680c71136240c14e42df84ba0074a1a841b0ba2027c03c82de873f0ac41578a9480830184020914d06b600040c994b50d3213341e3858105fa19dc133839f072a1ee437585c925de173c31e902f29ce4b2408185d7074702eca90439f8cee4534000901f02a612742eb836381760cbe1578a9282a70d8c19781690311040615889f681370b541d1839f0312007412e809507da0a74080889a8083054c00082a500820b5434086770cfa52d434c84cd023600a41ef839920a2026c08b809d07870f0c0c4409ba86a02b42e88189047605d404d43df8d32133434083df022e0ffc0c4839d011a54021ffc095116e167414d43dfa86a02b42e481890c7622da020c0010d32010417e415380021a642668153031205a408d439fa86a0e7c3b4411b8b02046c17e43c390d2024c1d4c06b10190e8ea1a80a9073f01bc13585ca82a71a6426692b700ba00042d6858105fa19f433b811b06c64ffc055811710d219041588167110212441cf830115c9046e08d85c902a6173a08dc63b02350cbe16a9435065e1da21cfcae3090e2bba1cec6770cfa17442e783d50c7609ac049880c86c750d4054832f80de1742193c0a925610a5e74c8edb1c321ed472941f3854a07ca135c63b29250186000806105ed09a65b482b1055e0c0454f4267872e01c20f9cf3d075a0ea478e4193800247ac34182fd0b02131a0b3cf9f075e3c9a0a9c06f07aa203208dc677292620341df83d5233a16aa08bc57b0c3d025e026809703b21f6a081d14d0c161b5c40e87a305620abc5498a99092210ea04cc25d01320a7205ed1eb098e1a0c2c0950c81530b5434180ad0ed1029e82c82f70d06018634c80418b021332000c2a505ba064c05380611122000402086491d62389c08380e302461ca438983a321b60bcc70a404185ba38b475e80e3020e048c394871321b60cbc1348f5105e63ef2000c0a700c20a9444881930002055c16e818701ea040c32482311d6200dc08381230e521d240208ee7027a) (q (ReplayFast.packedGroup 6 0x3c647be83ab1ef5000600a8007002e03bc00891eb098e1a0c33d805d00021294251844508da118c04b82fd27fa3e3200ac011000e005c077804d00aa00040ac8015039e128c0d180c903e23e32008c001007e00447c28f8b0aa23e1a008c007002e03bc026815900fa004410f800702b200fc00b80ef00aa00040e7819b1d2a384c7c28f8f1da60394140403f800e005c077805505763ff416181f1018e426a019c0331fda10047ea403388120ff47ef4017802e001c0198a33007e000407e84a5065a128a01fc007006628cc00b800100b6063c01f807302260b7400091eb095e04cc05380a880e7384470685511c1d00fe0038159002e016c0c7803f00e5049606c80e51c9901ce0008007002e00cc5198e131d2a01cc3888727255a3b4a091c409046602fa02dc007002e00cc519805a82273a3c74685511d2102a6956812502923b4202dc1830002384c02a800105ba02a2019c007002e016c019807900020ea204cce4f2512384a019c07900de0aec0eb81130d060b540c192c9094a00cc3b4405b80f6005c003869900b6063c0a98683007e47ac04c84cc822708f412182f681331a0c33b818f00f601e403781cf033205a440683bf0fe9016e00b80070306016c04c40a991223a540838123014f1ca43898072813347ac34181d7043e015400088911d2a384c02b8f871f0a041c9cf40739c9e3e149ee8f8a80b7001c0c1801700aa000416e805b11223a547c28e4f1c263e2c08383cb27b9016e03d8079000e073c00b805505ba0aec11e8243046e075c13c82d500e6049c953805b1cee38cc7588df101b2029a02dc0a900b6041c09187230e321944475405b9dee3bfc7838f1100b60262054ce271c5a381c70c8e25092e0262039c07b0a1e134402b821f0f3201cc73a8e771c663ac46f88e991d16042c06c8409006a05043b24073843e01ec1138ee71bf23b6c76080e5081201ca053d383252212449ec4099828e0b7a02dc0d901ca38e200bc007030e015402d872b002d016e0038011146603d40c0818700aa000416e88911d2a041c09187230e3202648f5868320b2055c02d409982b2016e41e8f851c9e4f347c14011800e03d40c0818700aa000434c82dd00de054c34180a9099a50642b781f705ee08e412188911d2a041c09187290e920262003c055000e00440c481dd012a07c402d821f00f2015400082dd094a4b2421584691f06384c78c8e950bea3e3a02dc055000e00440c881dd031202540f880a70226000402d41f180de1a6402e82bb047a075c33e868305aa1da440684cd11a60f0430f92a483bb001c008818903ba0b4c0f882f3014d0b4e00880a703ba0b4c0c482f380020bca169c01103ba0c9c05341dd8022001c00081dd05a601e41d4c4a525920cb62158e4f1c26115c94442d3800e00440ee818903e30aec0eb867d00f201bc25292c90c8207c2135c26b1c7603646fd41f18d060fb20eec011014e0004169408d811a07c40ee42d387460b4c16e83a907850bd6248848d147907c607280df1bbd07766ff80d91c7d023607080e901b6378a008c00700f61a64008808d03ba07c49f1936f099907c6003801103e2075c00083a283bb001c00881f1014e075c00081d99d2a01ec0d3c2271da504763ed84cd023a2382008c001000e00441d1807b03ba029a008c007034e061410f807b00f201bc05380550d320b7415d823d048608dc0eb82790d060b5405484cd01625064831807f012216142f582a303b204d487f92a7036e13449278ebb006e0bd40a281250e461ca438c832d1faa3fb47b4840100210cb6074845d0af10bd601b8057065a390c7998f271e3a1c7406f8147121d076600380a700f61a6403c806f03ae19dc11b80a90162024415d8055047a1a0c26694190b0a17ac15181a7030a0dc416e81d905e90a8647782a0865b3bd47218f27279a3c920ecc4a50a1e137c16981d9028a04943918719044e3b047738e37279a3b9217ac1bd0dd20e620ecc2271d95069e03c806f02a602a44004007814e015400080070322062417a832d0226515402dce9505ba3e1478c8ed301d2016c22a4113812a01341b8811327364e940d384e903b10cb6a3194091f190bd6003800105ea0cb41d182dd05760b4c1e182d304f20b740a281250e461c644128555091a38a49468e6687873c9c7018ecb1e5e390c22a923f27b90ea615d82791ffa0b740a281250e461c6411388250aaa3bba196c2f5000e0624053800105e60c9e15d827903124e9479893a505ba3aec0a281250e461c64966882485eb001ca31800105ea3c6400082dd028a049439187290e321c4c7278e1301b602049ec842b0172115c24e42f580023a52179d3a51f190a0620480be84cf011401b8df31d923b1c76193dd028e244a0fdd3dd0812011c0a082332215016e39481451f0a3e3c7098ed30812011c3a1805b04663cec1798f7a83b305fc25884bd0a4103b60a5813f1cdd001e05380010fb2001c076815b117e0e8a076c055000e4ac483b81f100021f6434c82fd03f6076407683a281ef15547c540ed81da017495b879b0946133433d8462800f000402a80a70fb20b74003815b01ee0bcc1d180f9107a3c6474a8f8f1c9e3cec7c1814501b60b7a07bc0a7000e056c00080550fb20e8c14080f90d06099c03e4007800201543ec80f7030a0e8c02a80010d32) (ReplayFast.packedGroup 6 0xc210cc599078507ee44293c283bf01440ef83de8147100405141eba5a2193a0eed18f202506be22882f51fd1064607a9296831f100c7fb40eb81be03ac727405580aa1482092c2b107d502fe05f88fd1db5032606486ec81c7038c092403380660742064c6ef0cee48aa047c60b27aa5582046c58104d5018e0a2814b1d3101567738f6906123e7a019c43b006602349748055048606bc943847308e214e4a0493a522ee018c0c087d9297206140008261100e41c40fd821903d6121c11282f108fd023621d808d011e017402a80010b3e18dc36492e900c6167430e902f012b22ec302408f83621ee4977408d811a00cc21d86c925da4ba402e80550b3a023c8e792eb256e1124287863d0b9a18140ad86eb069e061416185ba811f4ba49768033087606041618185000211bc838857a811b10ec0d881990a7a1edc97481dd031e16e202ac43b25da023c019c43b09d600cc02a859f0f72167ca0481af089e02342609385069a467c2bf904480ab10ec019940909d6113c8e7819100ba06bc36492ed098645cc29c80550dce0d1c04a4055887600cc0d792ed22e614e4275940925a6113c83b91cf03220d6c9c294b9078e1bac34d84ff019100ce275843b00aa00cc2cf91cf0f7218dc3588191068e023416980630b5600049b5902e811b167c35886370ad21b24031844f0c3a15fca558c448067015421d84ff011a00cc8e782d325da0644a5c8001094618f429c815706b61bac34d85cd078e032611c8266806710ec8e781910002055c04684eb089e143c0ad83d10876473c9d287b907ee00ca046d07709d50156275843b274a15140d881990f6e1ee497492ef07f241dc0009071006702342de8055006610cc2aa80c88b7b3f3c7798ebd02e63ea2275c5bd000213ac2fe45c5a2f208e22ded2ed079610ea2dbce031e5e10d479344eb887605dc27540339c523cbc7778eb900661d0a275c43b0eaa16dc2de8191068e1ee40ee92ef09d516f697683ca80530ac401440119efe3b4c7ac80111d2916ee2268f3c8b6f05ac21d40099e32390c2db8ecb00123c5a2dcc26108de100c08b45b79e3a3b2c1848f168b3f173c12093da842f085c7f6418f8f72063a2cec41d23dd164e09e81471db5161e20c92a08ae7075c7c544a18ae63e3a21dc43b0b0e02bc0008c0b0942152431e86c9252e164c95b818b0b9a167ca764593887612840008587015e4a5c2c983730b39164e21d84a10b0e07740579297248a164a2cfc37300ba0d14973459d889a3ed42cdcf1f0aaa3ee22c9c1d70745161e8e781888b03039c48f44a1800212840d283910afb0dcc0c544a1800212822bdc2610aaa23b2250d1cf0a1e062c0c481550376128412143c38ce60f0a2bccef31da6192477345739eb216447c1418d815e07340c6455f8bd64cb2290cf851ed23e7c77385211cc1155e06e80088a4303740a080088a0b0c2c1848f96860b3b8c76683051db513f618b942489d71144237443b8876473c0c544dba51238a2266c9650a56269a25ec52b160907ce14880d4800f07cc00344b3948e16cc52144a1a48a0dca24ace131c5a1924713448784723bca23fc4871d2910ee21d91cf25d21f640c4443b8eaa10ec8e786e70a1e056c23f44879d7a1924758443b890e4bb494b93d1087614e41d1816785ea059a21dc48725da4a5c0c492b10746114421d4487a03e473c24e800127a211fc1c8837288ff01c41d1446f9fd23e2c3248ff888cf15cc7c744639fd238245a3445183ee29242968a4088773fa4930849500ae3cbc7868eb905660b9a219cee71d620bc601980be823739fc1d78e98805300a408d4297855e237c29888c0805300a41d7829684c3412478c41db85e2076a12fc62300b104761a4826104be0472002c52d0009107e20c91768807453429680bc811f023c058409f883e027a1ffcf731d9e0c247aa43eda07e229c17e43df8836238419643d986a205e448543cf851a0b021e5c159277d03b611b88a680b703b402d43c5862e2f921e1c4430b990f063128c90808319248a6804108dd0efe5c9852d17150ea62468be6865b00c43ed83c4864f16e42d9848d19090bde305860f2a450bce6668cd719890b9e0a284ea85bf1a44ab041fb804e07ea16ac00106550b4e26f92ed2099016e02d8e6d028239e20bfc22f017d04662468aa080c71744031807b224103be2a1853502fd032606480ee812b046404a426784ce18242c3804115110a061578b46847308e453a85b314e1099e53b8a7514ce29c429687ce84874aa42a28d92847316e453e41fb805605fa0fbc52b0a6229b20f8c13f02963b520f5c0e701d23dd41d58f7c83bb3ff428741d7855e11fa0d6ca5914a6295c506930f14a1063e31f918481db0514076413385620abc1f540a3810200d438281330e220aa40514157868e0dca099c2e70e324a32091c74503dd044e028823700f903be0778e7b03d638bc7368de71cf207ec73e40ef81be03a471740c98906023406492ad0e521c4c07781231e3637f49ee8e3c81df3cb472093dd1c010326241808d04ce38d2054c2bb0fb20dcc31f823704b60e3c15140a7a55e1a2a04ac095035a05fa04bc28507d501ce201843280b7051c0a2813d1d8501562e285bd0b6e330a014ce431c060204014403f809a228200bc05100f900562468491251100461858d78800f))) (q (q (ReplayFast.packedGroup 6 0x130c1e89417043201340cd81a1044a19dc08e8372844b1694147421980c6086427282d28433018c2278269000212bc4e3822481ab0a5406a41df82b2426a0dec3a9173a323c64487d715e100562a68feb1cd2005471541a789221234631418f8c4a4e420bac293051a16aa0b8ce671fb63fa422c84da824b3c9c8cc83c28237182c84c861480c7018c00484f102361eec07f850d0226430c0924063801213c4031811b0a8205c40b9c0cd057505c6a6d81c282cf3bcc79983cf1e21018e0048ffd001213c43dd80ff046e430c08d8063024b409483b81a680c70024278939301fe08dc86183750f76120c152835b024a0714257826700c61e64179860b076a1e343c587a121ee193c9cb91330c4a333a092c00909e2150422b87bb0856561c0de8185068d046e00484f101fe139c27184e909ba1eec20c811b25fa0aec320902301960a2c092800106e61bc422187fe824b19ac48892c30311046e00487bb09e2106427184e727c20aea079c60b01a3444436b40af8e321942051ca7f151100363fb800d0e6902360858d168083443c23c4009801201042b385690472531a031c4af2806099c1d74055a5a64c142e885c9047616aa014c4df09c2143483b81a7244616a4a5c85a30a9a17dc2af817502e2077c95c4009808200240aa813100520024271805500c613a40128ddb22761a542e880790161018e0048155008243240048155000200a40208189252e01e42e88695026213a489d86cd06e500a601483490011015600484e302aa00a495580410f9601540c3834900c64a1c0008185015e15f498283a3113617240c782190535018e20f834e80ab0554274844f04d2130c898402980124aac0aa84e309d20104014849d094a03cc04c8055075e1a54898405580124aac2718029093a129407980d708ae4ad408d804125fa000492e805708a23e347978e291ff2399c7ed80630462028a014c00909c6055408d804125fa0004014818508824bac22493050afa0ebc381922304723fe42018f8e805300240aa804121924bf40c44009808200a4004808d030e056494b8183000201e492e8055057a174435a8695024a11440684125a06651fc1b982f506860bc2046c00900520104092850d00024ec404680d19dde089c75c408d88a20234819816680b70c8c08c400980520104004818702b24a5c0c1800100f2497498285d100ab05cc237400980520104092850d00024ec421980af015a4c1402d889b069e034402a94d10aaa0022219c4af089e130c1eb83730312172435a8442824b00a42bc850d044e11fa014c04125fa00a424e92b5094a03cc092903308a100a601483af07ef12bc1334029808212bc28682670052488c0d3c2390f3100a6000850d07ee061425193b924ba00a40d38e9487ef0104268818908824bac224845720660fdc38180010af90fde954857308063bec78c8ed324f2393a1a7c5d1069e17221e7d2791cd50ebe2e485d125920d3e11d90c28693138c1a4434d8c4a1d420d4c1a923f10d16072957c846f08dc1e7419380de064a181c60f10c90bfe30591a0825b04f409642db8d2a234a16ac53d08950a5e3328302850f18a414342818a820b6a0e6c0e105fd06ce34886d88267188c6254097812e3dfa020c2d5008104967148f8b0266399a08dd0330f961272020c041030e5344092850d039a0234038811b0366089c76583af1db50736275812520c21484046800105010496020818729a2010495a84eb25d610ac95b9061039a11a40668124839b010495a84eb256e4bac2a0842b088241840de84e727c204962018f1900c610ca071c3f71fed02662fb8601090101062bd850d09d601040e68099068a13ac286857b0082073404c940320c2038caba84e70afe049414b84030536226c1a4429789823e1421a8e1281c713ac286857b0082073404c940301c50a061b9838d080505ce23f834f044e3b9a04cd4030a82138c0d281a3024a05cc14b82f100fa0a04a80834e808315ec257835b04ce0264020834506b615ec2578267013213ac0208001089e09a402e834d26ca070c2748225844a0dca1a6c09906b615ec257826700820674071429f871a0dca020c44f078e4b4c39c842b09be138c0d281a309820a7c1788647008102662bd84eb2156150404c83458342066c1a64099a15600042318457085641841a284030131118e8458372824b399c7c58e2908c609e4092457f8a8211e427381c28af713ac0c445218376138c0df44eb82d600041b944db9c523ae47338eef10da1fda260cf8511ee026224ac1b10205122e7bf8ed3060e3dea081c0710205121e2a0847888871b3490740099e32390c06e80088877022443b43c38b6e0f0a0b9cf7b1d2a3dfc0b98ed288673bec74a8f8324b23e021fbcf310aaa3faa1e1ce432512380a046c1171e3100a60468028869f11fc44884950b264a7421a80e50cf10d367d38fcd1d7605cc77843499fd6437c7c6411d823a0d621a3ce69251238aa1a2c4db1ccd0bc67588fc51f3e05cc773426b8a96153c0bfc4232785038e1358ebb1c563e9c7788f8d1fd6122c071817e852f014414d82970021086602e86cd068a0d0c10c92b928d616aa169c7f304d738ac7fb8e690e2e3faa133c695234d099602e818908864ac2130d091212a0992121c2af05622a5a112c3d125720b5c16c8349013e) (ReplayFast.packedGroup 6 0x1d62270c05d21e5137602e861a89b7017495244d380ba44ea266c05d2579132e02e851e8987017430244c195c2405c55c44bd871a2daa24bc49707a50e161c28be48237189408d4119823232fa0bdc35102f512ce348868f171912661778c26892f32f45fc82ef187d121e4668058890b188ca7b43afa0ba2a2a1d0c3a1075d032e31980ca805b0d8401641f183e243e2241c3610ef1006e1b0801a852f197c14b44818a62162a007c22b001d11fe2688c5088fb03fc337447b899a14b4298895888eb13b409b4471836e4cea1e8caa715ae49d21c3c64110a5075e0eb948e860f1a241c34305860a0c1c1e8446f860e3bba235c54d24be153a234c50115c5086610c8a0b063e284a231ca290a02287a230c4610d461aa4545446194521a74516444f81fa4132225c59d08f5110e7b285051dc510ce7dc8fb70aa23ed220fc46b2155066e0cd8c7a8077217401d88708823002401943f593ce27ec4f282ef13ed0f661e98a27150e0bbc51a417b87b205ec01843db8d3a496c35e43d186163d721e7c1b70205080634e86a904010f161918bcc80c301841e943c3964a0c8c59842018d4a303206ac20101aa0f121e0c37f0d52441c6ec428b86f60a2a1d7cb75063e2e82100c0d51735025610082410c3a02521d4c53d25a90e8e2a2956e87430c5c1918bf085e3092c356862f05e10e1e2d99507212e0bfa1a7d153093220142ec9452869716b41ed94b900b1032e1c380cb162d0d2625485e2868f1a3428c43438d3a1a2426c433b8d124d1a196c0bb15c10c9e1538af885eb0c7c17a429385262ddc18f8ba685eb0df41d842f382ba1042178c20b06fa0b1c18b877085a71a243488ba0857b1abc2b142a18c32404214fc3e50f521bfc2308b650b2d0a561958f9705270c8c5d3831717f50a46127825515390a3e57182ef157109962098264851b4744a59426986ee09a2145c3812ad909a6344826884cb557caa48224805b54441bd802d102241bc132426b8efa0102134c2cb27ae52947a384d30eda1c82132c33b260d097630e825c84c70c5ca15425d87ae1a54a2840cf8c1a033a10ac5b30429021e1ea808684b314f49d9423984b60ae211bc6af05961ff2112c37b0f3e43a20f9c68303e508661918317145107ce4048358815f35e4956837d015e1c8a0f8c51d0a4d07864f3837713c9077e03b84a2804b0bd4012409f84ba027a0edc10727d652220e1c6fd1efa0e847bf41bd860e1d320d7cff11dde13547ed41a7a6d622eca1741a1aa4212f4ac5419d883a108c24e40878be65142042c087010a1f12049c6050126098a0cdcc2b18ee0bbc5ec41898d12489a0bac4a9016d055e0ab8f0882e718ac30c86de82e340a487b86ca82df12c4135852282cf3f1c2a98f2082af336c79485511e4d0496085871a823b0dfc5e2411997fe0c3c62140fb87a631541878c1681e73b9477985911d9903c62968c6c81ab0c7c1918b7281971ddc9fb40a9809a014c23c401b8a5a006a051c3912825018e61f8b5920da2fe202dc6170a6212143d240558dae15b436a403f8a5a00fa00dd51106f6002caaf88270a2643dc00d404186f22c5a01fd0b3216a1b52014c8270015009e1fa950f0c2211da012ca45090a2952004c05d0011005611e81da8013002401281df002a009c02084e109be14340008029009a03c423a8471007e044c11e82bb0516032c1b986cd00aa05bc1a581e125720cb202ac6cd051601343ff955b05b209941964029802a010429984df09c6009c004802508ae018c2688055030a00a422884da80ab000415d92a10c0607fc1b9955b0fba0d62020c009004a0472013c009004a077c00a845700c60d6c27f84d1004e138c27084df0a660aec14881750b0e0004812815702ce114425980a3092203ca013c009004a077c00a845700c6134400082bb0c820a44146847908fa430c27384e50be21804812837302ae0d0c0b392b90b89009600a800902e600542a08063090e139c01280410306070a012c0090002086200ac06300120464270805b002a01340f98baf22ea03543758027004a07ec2a640158012018c08c805b09c2138c2868001095e1344054818505760dcc0bb9085002900a60c284df09c2138c286806300aa00a2054c1df00021b8c05482f51e4e39847858ee703e202249458511035d02a60ef8b610a9a02a40c4405b89be0024000805b009a06e42b081a328fa06242be82bb015a07f4aad83de80b7150ca6584df09c6143400480010dc6134402d818503064d7c09281710aaa0bc202dc5432996137c27084e30a1a002400086e306b613440ce819b038a03ec0d2811305e2069c24b890700b60a8443c8d791db5066e00480010335067600086e3033603ec0c381a502264c1402a879902e20bc42d482f3064e12342968c80833708640dd41198232002408ec1df00c6038a08cc1d100c6047408c818301c50466286800900021b8c152835b09fe038c0e2819d0336068417881a70232241c02d869d28d2404a0cec0090002067427481bc833b0024000819d037b08640e1419d8012038c25789c70fe208f4265850d01f6044c00086e309ce06742d483c10fe60a941ad82bb06e6096ca2782a30ce217ac2c28feb04b2241c10a81bc84330a7c15d411d800204740b58372823b000428684af00c6002407180fb030e044ca82844f260a)) (q (ReplayFast.packedGroup 6 0x4c1ee83b907e63e0a02fc00d1e321a2c38e872700cd012e3938049801a019c78c4017827e4992006c02b1da63e340d181991df606947bf800d002e3d640248f8702b2134428740498616393c14284d1028613542358f830e6e1cd43a9871f2706017c07582111f0a1634a06401780a2005a00cce4f08ae119493180eb1f09005e0088840801b3e340158ed303323bec085800d1f0e00f406c8730801b00ac7698f8d034a3dfc0d18e4f0022056400680fd002d0036008800d00a62102006cf8d03463e14075802b1da6393c7c1809707fa003474a4017802e01f47ac829b050a5542008c011017e3bea008c01100323c6401581d88033006403c8f8b0092045a008c011062a03dc769802b009503de7c380d9002203dc78c810b008e053c10f8731037a1d347c68f7f061206e47ac8e4f047608d406d8f8f1e76102c01c870081ef042c06c873101ed036639292c51d29019e9d38e948033004405f8efb00ce3c640158ed302160654398873d0032384c7c681a3034a393c7bf8089030e0cdc7be40199f1a00447c180671e3202fc77d802b1da6042c0ca87350e3e00640d18e4f01b2498c9e68457275e3e120cac02b1da603de0de847480cf019c70980e1006a02fc008814b1df600647c1821f00f23e2c0ca8e4f01ee3e1424f84572512498c38e92c103b63e3a0cac011074a3e340dc8f7e80cf06547698011038a019a0cac011017e3bec7c1814b043e3a5401b93a71af21ca4184879508ba3d647c2823b046a4adc23382fb1f0102fe05f81951e3102fe7c681b1038a004418a810280330064015801100cf0c54025c3cf1f1900667c180191f1a004418a842b1f163b4c0a08f19039a3bec0258e4f0372040a025ced3043e036c025808d24f21cc422b81170e1e019c13e8f81115a384a025ced30216012c10f82e30e463a5438c80bf07ba498a0e6c011062a12547c640198032065477d40198032393c769842b0022042c0448f8d034a3dfc0de87310e1e1cf49ec83370a56384a0cac1991f19025e47b801983463e32008cf7b012e3c641ce801125d63dec11f824700224adc2338f8100323e3c03c807b0fa23d6422b84a5085606547c183bb079a4e720cac079009341347c640199f1e10242028f85256e3e02008cf7b012e3c6411f8f3b007201e403d87d11eb201241238f8f1c26004400c8f8d036e06c40dc8ed31df6393c0ca8409081610142008f851f0e3e047c184df03850656070821f00f21bd43c081cd0e323e1421593bd08ae127a00ccf19027e3b4c0db8f8c8023025c78c8e13047e3cec01c807900f61f447ac81d3048e087c7bf80191c9e00440ca8ed28023049c03c807b0fa200420cac1b51f1900660708f5900923e3c040828527461c743a7916b041e0c2c2c684a11da600647c3814d2a55025e03c807b0fa23d6411f82e5032a06040cb81831c9e384c136809685cb01e403d87d11eb23bec17281871d2a384c0418f8d00563b4c0d181a51c9e3dfc06c846885cb00ac769823f1e7601e403d87d11eb23df474a82e529160c2c23acf7f034a3e32203c02b1da6041474a402b8a6624a472780571d2a00dc0a88d9b219204c49f381cf25f6495c77d802b01ae3e140448f8d067a11d42778f871f06134c0a4840727421a6438e832903f21c143c38f7a8a67067c7c6452b830e3df228dd29f27b90b8e9568e94838711948d540afa81206c47278f7f038606140578e12848b051474a41db848a090479d82471ef6052c0448e9505c614ac0ed42a98aa23fca143c24b05520a1a260c00107a507ee0bb81fa866f0cdc426446b82160c2c09444698616171c9d1433b9c960c2471b43258a020f4a17bc4d321fd0a8621b8325076509ce36082a084d71864261875d04e508f619d86928273134c09c421588d6507a0dfc36104aa179432986570aea09aa066c62304290306060815d05620abc549823d15ce13041c982a505ee151406690f1280606fa17bc2b1054a0abc549823d15ce1304060815d05ee2b34234837715710bdea5682f505aa422ca368add15b20d6c2548ae505ee4c5a060c2b1055e2a4c11e8ae7098252b417a83930c7e0a940608acd05aa42248458add01662b6425486270826146c3df87a9091a117a060c2b1055e2a4c11e8ae709820e4c31f82a515720ddc234854521e252dc0604469856208f457382af15261304a56803305ea0e4c56c849d091a11a47e044c1856227a211ec2b115ca000455492bf102a403426041a7834e4dac11e94d88a471a2434e94d68a430c5c1b5869127220ec42e993330f150bd62908b8918d20dac2998c6b0a4628fc0b58adb205a20843c7924516921e7417a8c668a4731a46108bd10a46319a299cc6917122b6c8168815201a54545e842f585ea2f42293c36104aa401480d87890eee20841bc93d711460c7ca8145238d12265456d452180023192289c52d06c2458c289451f8c164d4228ec691205a0dbc92544c38c321b4a222c37f13c910fe222843f098514660a193c685230e044f0402785220b2c013450d87ca233a282d07f13d104761bd811c865f0dfc51042f386e20bca196c6a3245d0bce34c82d109ba200c25382f2817b02f4a4640bb81760cbc196428f851e2b3204ac689218d017602e80948127017404944f180ba455a276c05d118513ae02e886289cf017438144e580ba) (ReplayFast.packedGroup 6 0x2c6402889bf23ee23520c9c39110d601ac037838f05821dd40064141924205041c78013117105064908b1900de064445c85cf0281034e069819306fa24820c9c0d306ea2c6403785cf06fa050658c8051009a249c0d2891c81a70dd4069819111b20dd4069819111aa01d44628b190326234203ac0a90c7a14e429f85450282232446388c100ea23620c8c1ff0fca1382069cb1900a601340378191032a173c06988d511a216cc0088fdf1fda116441f80271189034e0378b19032a173c026819901a60044142815a83330de44a44195832206540cc41ab8152151443540d39632034c2d9896f0356219a069c37500a2013406941ab8a8a02a20d2c5b301a5066645e8013129106561bc88d8832701bc2e78053009a16cc10b801083230dd40358051009a01bc161829a830f01ac03782b8830b01340088053009e309477241819f8a11647df41658952135a0adc04d0022014c0288f6708b23da20a1cbc907910506029804d08961522096d2bf0d220b1c0564117931a16cc4c840f785de01fa062c54d2186152a009c06b00de09e41578012818705dc9d940af8c4e54ba04cc6951969011691190c304761ad431c9493095e0cfc0aa807d008a11e406180c50bd90116257833f02aa488c35a86392926430c11d807d093622fc2e8924f01321a542108425008a1a1426980af00620b5c14040f585762da400640f1966e2ce48b08b3281d70c7c18b807e81b3203c40d40bf864e2d5205cc377223902861f488052029024e8d886d4804f151496a80b90142009c6298c1516ce15141e9831f237e334c8a6944c804f222c01380a1017230fc0498c27017e30ec002836d15a902fe2a2912281271064050863d0d92024c2a280a10172009c5e58b3f0a5a311c1e9913511c5009e05c80a10c7a1b241b08027017e50fc83687771042222c06c841901d6490c1e940eb8a5a024c65640d981b214c407840d986c241b43bb8821246a1fa457040bf817202fc4118bf8817f151486a40278172208c5ac86c90c7a02841b08b2f06ee009c5a58545000a43ec5aa4027883214b401380938c3a0f5c817809308a5009e5af868f004d017620c800100b902e62a281d0816700045d840af8d322034342405da0ee0174817406180c2017a056c52d069102861c883a2813f0a343fc409b8d1201fa04bc6170c621b042989167103a20543d187a9201a10f489e90e50dba0fac141865b29dd01fe5de8079942601e45c18361012e2e9c0b6807f17922e4491a8815201a406c04d8259177d026e03c85e1170501fe04b8ba70a6201fa04bc097177e01e45c18a1301362e849c994ad17360f4c593860b037d026e04d852d095201e45c1836116f60ddc16590051032179c9a2409b8a5a01e45c183610eee208430a83d2812f01e400d8b8280f30afc4808079164e13ec5df9101248a201c84284cb09c205ac1ad86b3174e2ef45d0859d000a2e4203cc0790b062efa03fcbc9172101e65de8a1305aa0e440b58ba71566032429688dd0a8a2e6a033c2af00bf0aec0064057845e08cc326404b893231d2024d1dd24ae1acc269404585ee13a48f84035815a027a008c0110326394a015d14d00190046028804f1c6e0cec0158035002238ca01ac02100de0b749b881f91c8d00ae0278e3700a6397c26a847f1cc500660d283e680270b040064011a4a604b2006c0111e3200ac76980131f0e050c2038e951f1a012426a8f831f16003477d818110fa384c0228034801b004478c802b1da6004c7c38143080e3a5408f87230e761c6402484d51f0613447c6800d003215242888165087601fca748e4e803311cc00c40499d2a004478c80131f0e00ac28c8ed2808b004478c80fd00563b4c26a904d1f05004e7c580111e32056400692fb008a004478c800d00263e147c684350092137c0258e4f11ee4a22025c0111e3200349e0404980223c64022800d25da4102022cf7b008a3df40088f1902b200ac769800d1d2a0b8443f948b108e1ca42458f590e2601247c2804b0322384a025c0a1068a4f7413682991c9d01260088f19001a4bea022c0111e3200ac7698f7b0282004478c8159001a061c97d93c11d2a384c20380359f0a146c72740139c2603d48204011873a026c7c380111c26038401a80171df609146cc8d951f163e349d293bb1da6015c72780811d2a041495692511af223fc39187290e321c4c05c865127b218d4009824b086210e41be90ba802301140088f8c808b005c77d81851efa00340bb844c8023005c77d8e9501363e1c9d28ed31f16003408b92b71f0200442a484651f0607dc25c40179d2a041c9d387230e321cec00b8f8a8023026c7c384d109c6004200bc00d022e3e349dd8e4f01121a2c0b1827906f20cd41ca8f7e80234944769400d80223e1c006809b1e3100460068f19073a003400b8e4f002222fc0ad8103002e393c0dc8f8c802f005c77d804503623e32022c0171df6011476981ab1f19011600b8efb001a3c64059812703823a54057839c802f017c0448e95020e005c76980490e461cec7c68163036e50b200bce95020e003478c808901b6012c38e873f0172058c00b957f0e61005e02f82550c6a0574059800d024e06ec1ba81071e32051401b808901b6011404680170d5e0b2c27e95730e52004c83d87710ebe0eac479401389a2115c102820720ce)))) (q (q (q (ReplayFast.packedGroup 6 0x212431e86d1103a008c00b801d144a27f426786b106ea0a1c4f2402394521a2430586d1103e1bec40a90ed10361e5c3d886a108ae14e451091530a0202b43f589250b66170c2ad86bd021e105421b8296803b28a43608845109218f400b8a25099e0dd41c78a1901420072010c503038e156a00cc52d003214e4510401d8002282a00cc5310a5a286c8e08a20802f1a2430586d110361e5c40e87a10dfe159431185b30b2a1f3c34f946f290e005c02b864b029e1034a0887c50e1609ec0ea820c802f188c2d98485267a192a009c62503d5004600c8013120a005c00e806d00a60134027806f065224ac18b837f13b200840088eff1db63e6c34682ef10ea042c044895102c60e3439f88df0e6618cc13b83da803f0dfc2908317058e1aa41b586910c5643144cc94d3078220a43b3876f24f60bac893822903a607b2009c0170032007c009884310961a441b5837f271a21aa00fc37b06c2007c1b280f6803f2394493869105921a74a104013803a005c009804d009e008c1ba837f070206ec9b2890d1172096c00f4023803a0064011802d002e004c035852d00665384605849e80670134008806f00da0ccc028893d12320a4c14a85211eba0e3413f88c8805b14b429888f1181623a2011c019002e008c03f88e50d12471c47d4023802e1a441b586d5102a403491d894d124e0084866838d11b1007e028804d083e0a8a00cc019003e008c00b801300d60144026837505160a8c32084a2804701ac037802d0586004c03584a30c82008c006402d803e01ac037802d05864512016c019003a005c36d8397005a0084486402d805a1aa4165803311be006c44488c918162302019d28506c2142a016c92b1172111c3058920804301b4028804f00de0cc4221401f8032005c2858019002e007c010890d110605cc48e40218492006400b9515104e40a4010888706c241d200fc0190bf6005c0298051096e16ac2d3869b0b5a007c016888705de2292016c01706fe008441386e08043005c81490f726c200843f4401f91062454493850104790066035801d2406461c037823906e20cd400f801900a2013402780111e1e00347b78ef101120494032401f80da01bc00f402192a201a429692f712790076019801d004200b4009806b00de128c1618419001a008c27389490562221a019c01300a2013403785eb0be6518c006829d004500b623d817712a214c449840238eea227c15388d48043005c27c801702ba120a00fc331000d0076010816b02da007c0ae8017003a24f424189a6803b00744a887cd2a2a243200ec37b005a21cc0ba87c11326150400e4021803e057400b86db00a2008442d80c510ce42043e688748043057400b8177109e0dec0108777105e48ec4374021a3aa20ea00fc06d00d6007c0108fc9032e073a010c017004605ac1bf837b1219007e00b801f0042008e1bf884a8043007c00b86db0042216c0bb83991f91008600f815d002e02dc32e920110e9007e0ae801700a6013ca32816d02d60dd400f8069127a13d40ba8938803f05b40ae946506ea008400f401daaaa0072010c777105e005c0109349134100863bb882f0efe1f042ef401fa8ca0dd400f802100260144026804f00de3db47768e651e5604fc2ab94631f11008600b86a905960d0200fd1d511250076016897c802f005c58c86c9002601ac037801d004218f49c984a5138a27444c9803300ba007c4db4021802601ac251401f8b9616bc079401d802601ac00e93930945007600e801300d6128c58c898500a6013403786591302173c08b852d1ff1007603684d1003e143c00e401f89a201b4287852d002601b4029804f003e3b9477585530fc23b2c0108b19002601b4035849f0086530497d401f8a5a004c035801f09aa3fcc01184a2808726741f2896a80472c64364805300a201bc31e853908f626747b589a100ba172a00fc0531fae140400f8fdc8043151497d401f90de14f44d2401d80a6013c0d7401780862752009c017003e010c0098017003e0074010860b00d601bc1618023001a0ac485b88928043005c00f806b00de01d200ec0170286004e00b801f00260134008806b00a6014400e806f058602c4006877505620e1c44683eb004101d6161800d056222a2021c06b00de0b0c45882b10019008e0358053009a01bc161800d0eea0ac42c3888c8043014c02688f51c4d007e4e889d5003e0074010802300861f8c4358075134243745e4895e80eb00fc1b6889e808702a402185410791010e05489d5131a1a9c1e4853b134214b425491b7102a1fa444f4017802e034c02181ab12ed010e0e8808d00ea010a046c53f0a86215203ac06d00d6073c2a1803300da01ac0e78053009e00642a28ee31f7e25a47e340438066055a00bc07501a6014c02680110302014c02687f31632005c4df894910d6150c1c981411319005e02680530fe600648cd818502b62c64021801f003a12347ea80171062219c42783e507c6215c30380ef10b63c2c425816102be0824046401780a63f54026801100d601bc0d8854307263c2c01982c1002e44347f140f380a601440278fdf1ed61354079414191aa14944904075832606440a080d3032a061c0cc8075214223120c3c06d00a2013c03794a7030e0ca43ba83fe83332c6443381930282034c02891f6832b064c0c8814101a6) (ReplayFast.packedGroup 6 0x40e49cb4131895217fa097c69905da1a12096c0af2b064682062c76f062102de6018c07144604b405b8c090a862fb40138bdf0a7a2fd425480c500022de2096c0b703a2302205bcc07016e2f1c096812f17ea05dc0bf412f8a5a288c09783750016209c87b87e908ed04be05b8bc702d614b409694a72ab611dc5bc902d06de205408a900d17da4204600806b232d04b65ef812d17ea485485b412d97be02dc5e386db02ee04c40968bd317920852096c53122ce53fc40a8bed201a43941ba8057144502de0968bd3026202da096ca231792006c5fa40b79446459c40a900d21da04b45ef812f17ea02dc9ac84a717da42042a08045180104c63448c04825f04b45698bde825b120404b40dd84320cac7d2401f8c16104c31382ff091a02bca4d845f08b615642ae823101ba100400f4129903620a48dc412787ae18748bb92eb08a503fe9b580fe82431a2401193510b5a41dc90a41158d4e12a48db88150dae174c2ec91948217152c7fb4099a5ae132426380990b4500ae15d802a820b0dcc1e8800681ff0fcc2d540fd8d8e08da073c6a929bd02fe12180be802f009c00b40e186c2178206fc37f0a4101263648048808b011499a406d809e01b206dc6cd09e102c67e5846f1f49029e1828442811b3b8c1848f6480d304c409b84bb022a139201bc13f0215001e00384331f76001c7db8127006e113c7d94037800e3edc0468edf09aa00da003c0071f75011e05393a6800f001c750808d1dbe49446bc84d1063602c2003c069000e3ed40468edf1d42041409e80470e0e0ff47d984df239e166a034c0071f6a03a478f80071f6a035c06f929703463962003c007031605640468edf044e3a82003c00709a200de750808d24a23b7a003cfbb000e03f41e54007a7a23a840468edf1af23e4c0038069061203fc7de8f61006e044a034c069000d00de7c98f1f01b63a840468edf008e08cc07380371f62100407040e79f263a840468edf008e1014119803681c3070c7d940db81d2036c7da8e5908da36d407380e101b63df470f8e592562364c220844909b502c69e88f92811b3eec046819f067a0234219819f0161023678f8129011a06d419e408da74a3c0c0aa812d1e3e39649558fb31d420514083812f08e23ebc1d38f7d011a3ed49e6871d0e4e048416e86e2825f0fec7d781b70679049e0938f1e825b3c7c27181299f6e049e2a98fb88217042c02380e921ad00de78f8f93029600dc38087250dea1cbc0aa8edf020a115476f8f1f1f26052c18b8128824b187434a83d726d2173c83b4117882612a4289410f8c4a189c64d41098642071c1d940f78c464c82020c665008102860bc80a081e704e48f892d681e31a2428091a480f31a4434484c100f1034e316948104920a7a067c059166e034c5a28b410a022d0c34480ce81a7034c44589fe81df1a2499c91bc80ab14b402a40d380b22cdc59c84a916821a845a1868901e214b401193550b5a2d1483b8b3b0c224d3c59a802713fd016602c8b42819f47ec5954059967e182c5a08689095e016459c852d0da2207440d88150dfe1e843cb900d29ea2d140698b35004e14fc06785ed04bd034e29686890df20c1c1a582fe819f1acc013853f0bda121a02cc4af16822cfc3448059166653348198b45166a1a74a7a882b10521e843cb86bf098a2cea02ccb41167e47d42988491103a2054099900d00b21ad43798b3519262d1431b80ce80bf0ac402f40c58c160dac98b40b7a1d62fd2058c15125f502b61b8806480a70d9c127826a808b0fc402240438e82145a016c2b1015d008e2968689069d007e0a69238803b007418c868d0a0a0c6430b853123ea206c3b78797068e1404021401d8046007c40291f3202a16b400e8a3e803f43dc81689e8803b008c00e84510962280400f9517263e084c1f7805309be47a200fc01d08a2008c5008a43003e292c31f94c4803b008c1b58a01005a206c3cb91f3202a16b451f801d148616cc522401d8632545c101801c802300440fd40a980220bca050c01102f50236008847c80fb00440f94075802207c2037c01107bd01b600884ea80d70044097406980220ab2032c011106d015e008883280a7004425f405180221fba027c0110835013600887da80630044018403b802201f2011d1f510361e5c1a38501102a14c416e832b058e1a8c18c868d004600ec52f804d094e1c2201dd1f510361e5c1a385010a620b1c18c870d13d9008e8fa881b0f2e47cc2d68531058e0c64257804f0046488c01d870d231627ca01dd1f510361e5c8f985ad24460dac30b868d14e200ec359912d14f100ee8fa881b0f2e47cc2d6922314e20dac1a384ff06322054806876f0a6200742c78dd914f214fc9e284f706ea049c19640238a620b1c18c8617009e0dac0d991f510361d9c34682e900761e5c8f9881d0f461b0416e8051035a103c21e93ad0b4221845388565243618b4a40802302120ef4137808503aa088437b4051a3ea206c3cb91f30b5a0c6429880230406545c503943b1409013e257804d8d2a47d440d879709e60d1a021c2c706d60df40d98033a4a20cb2016c36b2485008e1b5801d8d1a0b1c26886a30daa206c3b3876f05d6494418840198d5e04b200bc845109218f43608a29003a287c359853f0032005c51283f1008a479200ec01914521a2430586c1108a)) (q (ReplayFast.packedGroup 6 0x32646ec8be481630e3c028403da7ae1a8c344836106ee0b2c7a38995026e1db43c58721061a0ecc1d8810d007a07242a982230e6e024c15b40a7a16243dc02a408d94ae296450e8a4d04d228c203dc5e7023d01c60008a0c80a71bac33486770cea1acc02487b90d92014c038807b27ce47848f582191f2d01ee0b38fca80e34ba49e891f11f2e3b8c10c8ea707da02346bc4053820a078407991eb25d24f448e783ed05fa01c405381e314522864515868900a501de05f914d017a001405d40498092005c03b814f0a02306430c86b306da01ec013846280f7053c2808c190d662f943368bfb05aa118a03bc017029e1ac434d807b05aa009ca5780771832303c5fe8be716fa0b34936901280ef01dc5fd8b7703ba1a4a03dc6b1145628a4512868928b2289a03bc6190a5a01dc5f28be1047a45842d685b1179e41dc05b4077895204049a7868918190126359804925ae4f4497492ed239e440415c917e80d30e440b580c880931acc33a866900924edc264404980d20dc419586e700921ac435980b1014e14c4296807704364ba496b407786e20cac37286770d92096c91e818302d605dc2e682932a7210fc52040698dce1ac435986750cee52ec1a883530352087405393d123d60caa024c04902d6012401381510dce1ac43598677247a01dca57832b07f201a203bd4af28b501a67cb8f9b06fa2d8a024c1510dce1acc33b866902b204c4024806921b201ec03b83590472040a098c15902ae0544373814f0d6219dc053903f05f2516c6d68dab151229b428081311429056633b832b06e252ec015415782a21b9c33b94cf02ee0caca2d923d14123e5a0a8d10100550316163902d0a3a206c92880c4829f1acc0a786b302a22e8c359815119561a345f986b119462bec8fe8ca682a31acc0a8812282ab0db41b58aac82a31acc33b94bb247a0dc41ad832b07420b4c0bb816b21b205540a88a1e82ab1b54261852d15e90546169881b0ece283c52e814b0a5a494476b414fa97a048a09dcbc3027630a20a6c52d09b104ee6158acd027630b41b688e7184d04ee517813b1116308a011c52d0952434c3de87b1004649ac166834a827730ac6148689184e009c60f813b0a3e0bd209dcc2b0d1252b409d80ce8233046404cc09917560dc46608b0706da001a04ccb0719820dac0a6881b0ece2ffc16383170c2632bc660836b197a0b7c40d8797160e0ac434882dd227e32fc19180cd00be003465b863b0fce36ac5ff814f2422509c2b5861d09fe16b42538098829f32fc660836b18662ffa0a6d02d1981052e163949482672cb41c08bda812f2c042968b1a80eb314c1658c1480e732ec6398ca7192a0d5c669405180a2556c03a8359084e10a4018c2d90061005e00b89e500e62af404b94cb157d025e4f28acb159214b40398abd095e2b1c344869d02521e5c04b8abb216e42e490a84c51571025e2578ac90a8201145619081104e424c87b8ab9238a049423b407395962b2404b89e500e62b2a04bcabf0a5a313c563401795922b1400b813280e705b403994e1157501ce564863122b220ac41687a30f521bec2588bc9157214c404b8617275a4cc489e843d0d0e0f840394133957604cc4f2413d80020412099c001159204cc298852d15722f2455f413395922a94348860b0da220743d080af055e04cc1b59485075219b455f413b8a5a541c40e87a10f52182c246934f1ffe19842ba4133958a019c548412d81d60f0a017c695005d020615a811e801300242644073810201ca091c2bb0279047e246845f08b604b49ef40ff820e44bc08f40e9800228d2072c00115a902ce00089f4810b0394158860f0c4a02dca2190170d520dfc4158829104e09843ad87a10ede43dc8468409092602cc1b6938d010a185442f842f0cae093421a831d06360c4c07f40e5816e02cc052c60f05621aa41bf82610c4a405c41587a1211a1024417878f10521dbc3ad944306da4e34042885f085e0ed432b8251049a0c7418d80e906261c043878745014a04ca059c0b7288602ca042c2b10c1e1894361813b085e405c354837f063a20ac41491ad0eb61e843b786530cae217ca2f908d062603942168085121e4b6a07fc701024609c205cc317017100be817802f01fd01ce1e38073189903de34f80f6828b075c00640c1818200320a1c2bb017a003207bc5b301ed004e35380128283545c98f8213102d04ce0f78270806b05a4063803482031aac28640dd811e1a2430580dd14de28b408086d1103a207c37d81411496050c51d849102662a040a286f32a5a29920a2ca4b0922296c24e86271b9e53ec4fd4143811e1a2430586d110361e5ca139211075e00742808a17059e29920a0c08f028228b2080ca2d011e04040a0c30f256628ea080c531149503763128461011e1a24305954101ba4df4a6989e681bb023c312868901ba0cbca6989ee81bb1894344860b00ca0d6c9ab408f9512023c54580dd0c1601e40a286d081bb14b42988a6b148e302c959815d090628da047c001151201fc1b580070822023c10c832b1f420374296855314d63c740c18c0a811f0404523814109220744544869106d64afc04788150c4e43b452b8143221214e45354145902a403480b8a288287295c9c98a628283000403f413faa76337209ec0bf001904e63188264826f0d8434486c70baa) (ReplayFast.packedGroup 6 0x13c8bb845301f2024401d910320aa077a007ca8501a6314c007835f1635003e079837501a6314c03984d102421b2435980270a8652b464a8b67182a01d4836877d0ef61dbc04c800f1d3a1fb439083d2813304840698c53182a01cca568b67062e0e0c8278cd2801f01cc257876116ce18d404c8cbb082603cc1ba86c51396273c5dc812f09da2c6c15d914d1e723a4c144953722363ddc007822b03a64a540a380b50e01048666e80d318a63054a8f8b1a81e72a141e980d300e6504c09f40d3950a01cc60a80d30a8633741bf802b28ea0e345dc83172ad1034e0398c15014633741bf8fcd071a00aa04cca85299601ce60a802b00e62a14069809919b9034e015807304b62a141c68ca701a61b6c357837f0dc23f3441485470ede0aac101912728ae2ee2069c073150a05f4079802a80e701cc09f83d280e72a146538325111601cc3dc8393005501ce5428027192a32ec2098ca70952314c36380750d5e334c03985650a4a0f944098b6702ca16b431f83930f661ebc83b80d30ff615c4664411f8db6002c038400f8e4a1d14007410d8016490a085c0d5001600fa081c5471f4d022e041808b04e904060b580f3871a556c0fe801081bb12442468c60815b02b400b407180e22a32028ccdf00a232fc296800b000e0dc41958c1b1f49014666f800b000e0dc4590807f205a207466f8177256601449e18c79081a108c2988c991516375413984bc811b002c003407180560404019c13d1509000e52c808d14aa0094526803314b603cc2a78003238214c451e403394aa040c038402594aa02340198a590216037429a91c1220228f40128a030a621d2a06eca5914aa042c28880dc821712bc01980f30092042c26e8a0c821703cc081ca550066296450e8263140604061c7863f00a503ce52a808d14b2293c2969507102a403452d90171439023652c868914ad00ce0468a3100660ddc50e403381e6296c518803302022832019c4d114b2002c34882c907d21db452b83230206293c02a876b143a00cc175410394b214d48e093b3147a057429886968203296450e8001007a295a079ca3114b2006c527848302ba302c51e88891439039600580a70036209c66340298016029c01440b38c6e014a058cbfb10b237648668cb30c622d6c0358c80815b0df41bf8aa281532084417902680ab1f0c4108054812f0124842405d82461404030404793ee1a2400589f52ac2206c3cb80ad13d2011c4f680a913f6025c3648121025627ac23b863d00b902b602389ed015227ec04b805b80160012023c05b13ea011c05489fb012e20e441a800b0a5a1b5c40e881b102a207c41087a90f421e5c87686fb0f1e02b44f58413262e189c24680af003e145c32a865d29660ad4150811e815b02a49c989fa808f0784023805b8c1627d2023c0a913f6025c1ba852d278a27ac359883900164c5c06484a70cba199425687c9100a13744f1804708ee016c2ad855d091e12244fb8b3d064614242e087070365016e05489fb06ea4f144f580970a5a002c98b86550cca032435984a709ba278c20986d7102a43b428b804708ee206c3b388050cba20e40e483a503660ba40f382e713ee16fc59e404786ea02a44fd8097278a27ac209852d00161b5c40a90ed0a2e0574aad86b3262e129c26e89e310361d9c06487a70caa097400b805313d2052c1be8621227a011c02d40a9801602a44f48617016227bc85c852f13d61b5c056881513e6403422290c4815302a44f580b3024a02b605692230b5a27d418089f68167002c23b9133102a4034a8a801681531b6c00580a9007e27ba056c0b113de27b400580ac81631b6c05440ad8a5a0452054c9fb002e111405489e306ca279c34886a9256627a430b8531241902a61fa81772395025e04b80a9015a02cc08240ad815a278c0bb80b1002e278413189f48153222c04bc9ef012e050c082809980924ffa04bc01700ca2b3c581852704d22a6457a94ad13dd01960058371000d002e04b806506da02a40058add15c62b9c344869d029a2b82005c36d00ca025c0d080e5001602a40799203294e49240ae810301320a440804103a12641e43e0881f22ca1a2459094dd153d040630b809903122c0a079c37500022c046248b1c8017025c032836b00fe04043449165102a40341b58065012e040405480e506da0d6c5578ab701e6002ca4e838881530194072836b06da0d6c08180a900fe2abc8fa881521da45bc0aa875713c502a607294af02060124032836d13ee27bc34491f50152205436789ec8207039404b836b06da2aa4a5789e8812f03940818097009252bca5e95570289025e081806506da042c00080968217040c03280e506b604c4086810a82630b441ad949d02d6477c0c692e1001a0eb4aac8f2e821b0b4434c94b502a612bc96584c882070dac1b68065155e14b403f801706560c7c7d241018a620efa079c36b06da278a032c0e506b60192072caa706da0d8407240c98a5a42c487b953d21a5024e1b0906d037e024c3bf87c10ad900f618f8269007902fe02494c8817740b403f402d902a40343d0802d2446009c03585ad06062cc480b8b6a805b00b43128627209e3262016c815201a1e8482780bb201a183c0168385193102ee30780bb015e468415285ad00c202fc62b9017179902fe31d81fd071a422406381408177))) (q (q (ReplayFast.packedGroup 6 0x17c41ea85a5004a044c05586b68067001409e401d800600cc01f8041000a010c50b869100164afc40d8767145a49ec0f18797151650ec53c902f0039010e019800b0c1618949f7808e8083041401fc041007e03a2020c371011a00ca01fc00300770cd409e4033806628ac03889f900060ac4a218a1505a22a24473800d06b64b8c82c4021807a516c018821911160a4c2968005004200ec36a881521da406c01f812d004e035402090d2807f516c01e821911160a4c296803100421b5440a90ed295a009c1d0949b01a900ee01d8b6f00fd00f610c8c1b007a0a4ca2d80310a5a4d641d08ff70a82042a01ed45b00622f2456994cb01aa0e848ac882721ee459c0758b7106462f5a01dc0eb078900c6348809a805f1a4c05d402380560014001800b00462a8c056852300c1008e02f8002800b0014011402585ae00c2011c097028a0b540118097072200941ad80a300ee0032011c097004500a6305848d0139008e0118003057600ac030800d0d12541c40d881f0f2e1bec3b1812301460512011c003012e008c15d84030019008e20e93f1017e025c01191d6804b001c08f816b2481008e001806102460014015800d0c161a241cf93510962050a010c00b28b5006e13c8066801f002c86340058092555a001c0050006006c06180270096003c01180a300422f2c0df8be280430014001801b004e028c01180c30096003c0108c35001621448364021800a000c00d80a30046030c025800f001606fc4a389430041008e2a194ad0096003c54e8b2f001601543bb87d500d20162010c00f0096104c29693170dae12b4255881d102a304c876825304ae010a00dc00500060f4c00d8025004203ec002800300360f4c01280211776003c025852d0046305c1a384ff06320b1c34484d101862c74368870d018a20740318ccb04061e8c34a913901ea0f1c15593ad192d008600784af009600a4010852d0219008640d88150f2e4034a75800f0d1214dc84085d30bba00bc5f1834709fe0082014c029102a403429b9081113a1774017c541008900a6025800f2a8a47d404c401b8096003c296801a8047003c344804b100a1e5c87b954523ea04a4031401b8046006a012c3d30d3a482460b4023800a134475c92511dde138c7fb401b80360dc4046800e8037001400180fb095e012c007800b01ca006c01f932318690086025800f0a5a42dc3688815201a42042ee93232a2a2f8a001c00f009614b4002807500420dd40148a87144e008c9c980028047003c0118a35007a0f4a011c005001e012c296807500420dd40148a87071e281c46e80468043003c02580a7104e01543b9852d095e0084012803f150e1acc5138053016618fc53d8a0704161ab4049837d146a449c26e8a1080434f140278a86800b012c007802114c214b40118a35000a2a1c08a836713e900160108a61004628d4007804b0952047c0028a45005e29cc34794a5144d008e0108a610186289c007804b0a5a12a4360800b000a1b5c522881b102a00bc8768a730a2a0af40ae889914210086007802300b60e44024833500961444013852d001601543b580c30dae207440a87a321da00ec0ae807d09ba00844c5898718fa2fbc57c804d173e0b1c18b8655095a12ac38682e9193e0794017874105ea020c21e4021801e002c025852d0dae205487680a70f9200843f5866d082e2f8c5768b9901fe0b1c18b851c8047016c1e9802700460174280804b001e458435084a90d1214b400581170a26029c4ba89710bb21f2440287ad01a10176007803d17dd008e025800f1876008c61a405b8096003c296805b195200a41bf8bee80b7012c007805b0096003c296805d0d1e018c005811480c731d40178cca80bb012c288800f0a5a407463a800b005e001c7fb854700ba31541b880f521060e340d38f4c80bb003c025901d00161b5440d8dd5095203f460b404b817a012c25891d700ba012c05e8bc91469017600783d3007a02d2025c04b017a208c02e404b80c6012c1ec406380c602f40258073017a02fc02ec04b07a6018c0488a448097017400780bd09620f4c0698095009603c49c780d880970f4c02580b481b30f4c05a8c9705de30d2069c88b0179017605e82d5001e0f4c3448063016a040402e91fb01e9030e0079207001e00bc90a40bd80c632741e9800f0d1202d403a80d901a502561e98063016a30ec1778ca880e705dc0b7406380e629a405a8073017a32f41bf800f0016018c58086190186037c5d282cf196202541e940df80e602f465e8063016a003c34880df01ce0a948458c7e818701cc0a140bd80c601cc25780b50d6652b4a6184dd16b218dc5d28cb1160202f41784063801e002c03980c301a6205480d8063295a29a2061c49700e702d40398535018614a4039d4cb07b2003ca6581772062302c24e83d324120c7c1cd832b00e63e7c7d2855101dd02d605a8bf881a7003c89991a9195a00bc63640b5944e003c5698bc917c6127486e8bd481332e3c0178bac8123003c53080f1000501d6005800e80e7011c007404faa2a289a01dc517124a104c63e402fa0ee40bc881804f07ee00ec01785f9024d00be1eb85cd005d013e01d902f20ee09041eb861d083204948bb845304ce18e445d867b099901360078c7d262e327201dd02f03ea41dc12083d70c3a099c33d84b5009a) (ReplayFast.packedGroup 5 0x205480690170042003c012800b000e003400c8119023a51d400a8016801f002cab08815201a405c84886a7001e01ac5f54021801a009400c811900160084ab08815201a405c5ee40218d2200045ca400f8016182c9c6800f17ed0066010800b0c1614b436b8815201a0094003813d06e2549400a8017202e2adc579801921160aac0188afc8067008c0674025800200141b9808c801b2f240128491001900965e4816d004a4f0c0ce8fe8804b14c40064021827a14b4019401186563e7a006c011001a00bc63d401180060044017800b001a001c00a8ae680230044032813a802300bc0068c79061e2f6a006c003001a007401b80110042182c3128039293a0d6c9f793570d522f5a006c2bb0019008600084b28023007401b802106ea00e4a53800b02d6556c01f804103fa004406082a5004a16b408d8015034100960b5955b294e40d4a27825b2a8e0b6c2f585f1004a1adc063951b0fb10106010856f006e1b6c09980a5015900fe34a816b2ab6529c050808706a900361b1800c804300042b7803700421a4455480a516e100860108036807300dc046828f02760d6c01b837b02e202a4413877701c100de0018bd9003a1b6c0cd8ae5288600aca3a8b928067001401580f506860182018c06b01d900be0198002805b182c29680c9091a4a3a010c00b069900560208375056200347fe86e3020a001402f860f06b60cd40108dad1b5600740fe816b289e3bfcaad82c50cee00547a08039005a0dfc02886a3005e2f044ef81e50d1a004408c8e990062199c2ff875b0292022c07f4031820e12a425592510e823e9c76d8089036a394a017c6a3007200847fe82b10c1e00bc01880cd103a206c410875b0ece1e5c3fe878f0d7604441db85ad045a170c21b808b02c603fc39e814b12122ed4380863b0b4a035c089402d856200347fe86e30042041402f835b008200740b5944f002a3d041628eff03fa36ac002801b066a00b41c58b7f183a010c3c2851d026a1ccc8928eda805b00740108375005a30645be8577007e0212016c6250072041402f816b289e19dc3388021056200347fe86e31dfe00bc018934d27f22084204822d0f1e0edc01b8edb01b6015c40a900d103a183c022802d016208040a640458c4a4fba021c16b289e0b1433883752ab607f4010800505620d6c19a838b16fe014460e878303d200bc066851d0e7a02dc40e8c11020e18ec035816300da2fa41288bdb0c4e16d2020c2b1001a017c00e8ffd0dc604141c680211f2d00fe1b4800728860ac40068ffd020a017c3078625003a05aca2786710cee00540108c190d1a1a7499080f70b5a303c2c285890c76)) (q (ReplayFast.packedGroup 4 0x1c008400b801e001c00580058026326c5788007001e001461b8001173a0ac405c8be68027001c00780010025002e007800b081a22542098017002a046200bc007001e002c2068895082612340008ba90bb200143588c41013e4ffc5ae40158002001c2068895175200645824013973a004c5f3400f800e00ac0138001000e04f419a949d2116003c1ad8015054a2c8c0c780168033510c5fe400b801600bc00080070032037424e8011a8b6004200ccbc90a8e3fdc00d8feb003e006497482a8803f072c07140198002006200dc0012592077c00cc333007a040a009d44315e1002e005813d001312bca92949d0ce20022007cb85293a005455a400b800e00bc087801b00022db45a98b29004600cc46d835d059231640058b5729962d7487281391056209c41787a90f4240a43c783390bb602bc0848080801700cc46d800a801b09e4003802a80170b241ae848d0c4e1a9c8ac822501960dec4158827105e50743d487a120521e3c009888f02120ad403d40078002002c03c9561103e1bec40a900d21da206c3b3881d0f421ea40038025001a182c05782b505660ac400b9017023222bc55b88ab082614b40168029003e052c28b850705cd001e006800b0032001c007869100020054557400f801a00640a1800d004a006408c800b2ac2) (ReplayFast.packedGroup 1 0x1801d000e003c002803b000200340194001800204f401a800b001e05ac1c681fd2ab600241fc806e8003003c24e848d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27551 : (runProg 6 (evenMask 217) (s27551,get4 s27551 0) p27551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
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
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h48 h64 h74 h78 h86 h91 h96 h100 h106 h110 h112 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) u126 126)
  have good : Claims4 f s27551 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z916 u86 86),(R Z4925 u15 15),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1828 4),(R Z5494 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),Z6791,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4130 u86 86) u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1137,(R Z5050 u15 15),Z1137,Z1137⟩,⟨Z2029,(R Z5729 u124 124),Z2029,Z2029⟩,⟨(R u121 Z2943 121),(R Z7090 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z384,(R Z4304 u124 124),Z384,Z384⟩,⟨(R Z1340 u74 74),(R (R Z5168 u86 86) u120 120),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u48 Z2248 48),Z6034,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3351,Z7356,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z680 78),Z4592,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1562 32),Z5329,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2602,Z6425,Z2602,Z2602⟩,⟨Z3596,(R (R Z7666 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z973 4),(R (R Z4958 u15 15) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1909 117),Z5523,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2806,Z6854,Z2806,Z2806⟩⟩,⟨⟨Z228,(R (R Z4178 u86 86) u124 124),Z228,Z228⟩,⟨Z1180,(R (R Z5071 u86 86) u126 126),Z1180,Z1180⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5807 u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u57 Z3002 57),(R (R (R Z7136 u64 64) u74 74) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4356 u91 91) u120 120),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u32 Z1406 32),(R (R Z5191 u86 86) u124 124),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2342 u110 110),(R Z6118 u74 74),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3388,(R (R Z7460 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨Z739,(R Z4636 u120 120),Z739,Z739⟩,⟨(R u32 Z1609 32),(R Z5387 u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2659,(R Z6517 u110 110),Z2659,Z2659⟩,⟨Z3651,(R (R Z7726 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4058 u15 15),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4994 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1954,(R Z5564 u126 126),Z1954,Z1954⟩,⟨(R u117 Z2848 117),Z6944,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z315,Z4208,Z315,Z315⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5096 u86 86) u91 91),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u106 Z2164 106),(R Z5837 u126 126),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7187 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4400,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1473,(R Z5232 u124 124),Z1473,Z1473⟩,⟨Z2445,Z6234,Z2445,Z2445⟩,⟨Z3446,(R (R Z7521 u64 64) u128 128),Z3446,Z3446⟩⟩,⟨⟨Z756,(R Z4698 u124 124),Z756,Z756⟩,⟨(R u65 Z1692 65),(R Z5417 u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2681,(R Z6638 u110 110),Z2681,Z2681⟩,⟨Z3739,Z7782,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4099 u15 15),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R (R Z5025 u15 15) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2003 u47 47),(R Z5661 u126 126),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2926 57),(R (R Z7026 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4250,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1300,(R (R Z5134 u86 86) u120 120),Z1300,Z1300⟩,⟨Z2221,Z5954,Z2221,Z2221⟩,⟨(R (R Z3234 u47 47) u64 64),Z7263,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z619,(R Z4502 u124 124),Z619,Z619⟩,⟨(R u32 Z1504 32),(R Z5303 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2507,Z6330,Z2507,Z2507⟩,⟨Z3540,(R (R Z7596 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z859,(R (R Z4904 u15 15) u86 86),Z859,Z859⟩,⟨Z1776,(R Z5459 u91 91),Z1776,Z1776⟩,⟨(R u53 Z2729 53),Z6719,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3792,Z7835,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z932,(R (R Z4935 u15 15) u126 126),Z932,Z932⟩,⟨(R u4 Z1837 4),(R Z5498 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2754 53),Z6812,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4142 u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1153,(R (R (R Z5054 u15 15) u124 124) u126 126),Z1153,Z1153⟩,⟨(R u48 Z2035 48),(R Z5741 u126 126),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z2947 57),(R Z7105 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4311,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1349,(R Z5178 u86 86),Z1349,Z1349⟩,⟨(R u48 Z2261 48),Z6074,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3357,(R Z7385 u47 47),Z3357,Z3357⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R Z4606 u120 120),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1571,Z5354,Z1571,Z1571⟩,⟨Z2610,(R (R Z6448 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3614,(R (R Z7682 u47 47) u110 110),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4963 u15 15) u91 91) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1917 117),(R Z5529 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2810 53),(R (R (R Z6880 u64 64) u110 110) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4184 u86 86) u126 126),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1186,(R Z5076 u86 86),Z1186,Z1186⟩,⟨(R u57 Z2095 57),(R Z5813 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3012 57),(R Z7146 u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4362 u91 91) u126 126),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5206 u126 126),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2347,(R Z6142 u74 74),Z2347,Z2347⟩,⟨Z3417,(R (R Z7482 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z743,Z4646,Z743,Z743⟩,⟨(R u32 Z1617 32),(R Z5395 u126 126),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2663,Z6528,Z2663,Z2663⟩,⟨Z3684,(R (R Z7732 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4063 u15 15) u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,(R (R Z5000 u15 15) u126 126),Z1023,Z1023⟩,⟨Z1966,(R Z5577 u120 120),Z1966,Z1966⟩,⟨Z2878,Z6965,Z2878,Z2878⟩⟩,⟨⟨Z322,Z4224,Z322,Z322⟩,⟨(R u57 Z1242 57),(R (R (R Z5100 u86 86) u91 91) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R Z5858 u120 120) u126 126),(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7200,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4408 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1478,Z5249,Z1478,Z1478⟩,⟨(R Z2449 u112 112),Z6270,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3493,Z7540,Z3493,Z3493⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R (R Z4712 u120 120) u124 124),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1718,(R Z5426 u91 91),Z1718,Z1718⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z6658 u110 110),(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,⟨Z3759,(R (R Z7791 u47 47) u110 110),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4106 u15 15) u120 120),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1088,(R (R Z5032 u15 15) u120 120),Z1088,Z1088⟩,⟨Z2010,(R Z5678 u126 126),Z2010,Z2010⟩,⟨(R u121 Z2930 121),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4268,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1310,(R Z5142 u86 86),Z1310,Z1310⟩,⟨Z2225,Z5970,Z2225,Z2225⟩,⟨(R Z3258 u128 128),Z7285,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u78 Z627 78),Z4520,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1511 32),(R Z5309 u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6350,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3568,(R (R Z7622 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨Z882,(R (R Z4909 u15 15) u86 86),Z882,Z882⟩,⟨Z1788,(R Z5463 u91 91),Z1788,Z1788⟩,⟨(R u53 Z2736 53),(R Z6734 u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3806,(R (R (R Z7839 u64 64) u110 110) u128 128),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,(R (R Z4948 u15 15) u120 120),Z942,Z942⟩,⟨(R u53 Z1879 53),(R Z5502 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),(R Z6825 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4158 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1163,(R (R Z5058 u86 86) u91 91),Z1163,Z1163⟩,⟨(R u48 Z2044 48),Z5746,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2953 57),(R (R Z7114 u74 74) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4326 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1365,(R Z5182 u86 86),Z1365,Z1365⟩,⟨Z2295,(R Z6090 u47 47),Z2295,Z2295⟩,⟨Z3375,(R (R Z7397 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R Z4612 u124 124),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1595,(R Z5360 u124 124),Z1595,Z1595⟩,⟨Z2623,(R Z6478 u110 110),Z2623,Z2623⟩,⟨Z3620,Z7695,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3898 u15 15),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z4968 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1933,Z5536,Z1933,Z1933⟩,⟨(R u53 Z2820 53),(R Z6899 u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4188 u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u32 Z1197 32),(R Z5082 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5828 u120 120),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z3036 121),(R (R (R Z7162 u64 64) u74 74) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4376,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5219 u91 91) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u48 Z2362 48),(R Z6162 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3424,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨Z747,(R Z4682 u124 124),Z747,Z747⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5406 u126 126),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2668,Z6546,Z2668,Z2668⟩,⟨Z3719,(R (R Z7747 u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4076 u15 15),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1033 53),(R Z5006 u15 15),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1974 u110 110),(R (R Z5581 u120 120) u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2914 57),Z6990,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z329,Z4236,Z329,Z329⟩,⟨(R u121 Z1268 121),(R Z5109 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,(R (R Z5863 u120 120) u124 124),Z2189,Z2189⟩,⟨(R Z3179 u64 64),Z7233,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4416 u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1495,(R Z5264 u120 120),Z1495,Z1495⟩,⟨(R u48 Z2465 48),Z6294,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3503,(R (R Z7566 u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨Z811,(R (R Z4716 u120 120) u126 126),Z811,Z811⟩,⟨(R u106 Z1743 106),(R Z5445 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R Z6690 u47 47) u110 110),(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,⟨Z3775,(R (R Z7807 u64 64) u128 128),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4113 u15 15) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1097,(R Z5042 u15 15),Z1097,Z1097⟩,⟨Z2018,(R (R Z5702 u120 120) u124 124),Z2018,Z2018⟩,⟨(R u121 Z2934 121),(R Z7048 u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4284,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1319,(R (R Z5146 u86 86) u126 126),Z1319,Z1319⟩,⟨Z2235,Z5986,Z2235,Z2235⟩,⟨Z3263,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z632 78),(R Z4537 u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1532 78),(R Z5315 u91 91),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2571,Z6374,Z2571,Z2571⟩,⟨Z3577,(R (R Z7632 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨Z889,(R (R Z4915 u15 15) u86 86),Z889,Z889⟩,⟨Z1808,(R (R Z5478 u91 91) u124 124),Z1808,Z1808⟩,⟨(R u117 Z2740 117),(R (R (R Z6747 u64 64) u74 74) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3827,(R (R (R Z7845 u64 64) u110 110) u128 128),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u91 91),(R (R Z4952 u15 15) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1900 117),(R (R (R Z5506 u91 91) u124 124) u126 126),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2762 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4170 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1172,(R Z5065 u86 86),Z1172,Z1172⟩,⟨Z2053,(R Z5751 u124 124),Z2053,Z2053⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R (R Z7127 u64 64) u74 74) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4340 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1398,(R (R (R Z5187 u86 86) u120 120) u124 124),Z1398,Z1398⟩,⟨Z2320,(R Z6102 u74 74),Z2320,Z2320⟩,⟨Z3382,(R (R Z7433 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z735,Z4628,Z735,Z735⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5369 u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2644,(R (R Z6491 u64 64) u128 128),Z2644,Z2644⟩,⟨Z3642,(R (R Z7711 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4051 u15 15) u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4977 u15 15) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1944,Z5554,Z1944,Z1944⟩,⟨(R u117 Z2844 117),Z6926,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4196 u91 91),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5090 u86 86) u91 91),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u121 Z2123 121),(R (R Z5832 u120 120) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3073 u64 64),(R (R (R (R Z7169 u64 64) u74 74) u110 110) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z545 u91 91),Z4388,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1469,Z5227,Z1469,Z1469⟩,⟨Z2441,Z6210,Z2441,Z2441⟩,⟨Z3430,(R Z7509 u47 47),Z3430,Z3430⟩⟩,⟨⟨Z751,Z4690,Z751,Z751⟩,⟨Z1659,(R (R Z5413 u120 120) u126 126),Z1659,Z1659⟩,⟨Z2677,Z6594,Z2677,Z2677⟩,⟨Z3733,(R (R (R Z7765 u64 64) u110 110) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4090 u15 15),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1062 117),(R (R Z5010 u15 15) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1984,(R Z5586 u126 126),Z1984,Z1984⟩,⟨(R u57 Z2919 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4244 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R Z5127 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2212 u47 47),(R (R (R Z5869 u120 120) u124 124) u126 126),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3183,Z7246,Z3183,Z3183⟩⟩,⟨⟨(R u68 Z590 68),Z4484,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1499,(R Z5288 u120 120),Z1499,Z1499⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),Z6310,(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3530,(R (R Z7577 u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4724 u124 124) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u100 100),(R (R Z5452 u91 91) u126 126),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u53 Z2724 53),(R (R (R Z6705 u47 47) u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3784,(R (R Z7827 u47 47) u110 110),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4122 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1129,(R Z5046 u15 15),Z1129,Z1129⟩,⟨Z2025,(R Z5706 u124 124),Z2025,Z2025⟩,⟨(R u121 Z2939 121),(R Z7071 u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4298 u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1336,(R (R Z5161 u86 86) u120 120),Z1336,Z1336⟩,⟨Z2239,(R Z6018 u47 47),Z2239,Z2239⟩,⟨Z3331,Z7330,Z3331,Z3331⟩⟩,⟨⟨Z637,(R Z4542 u124 124),Z637,Z637⟩,⟨(R u32 Z1555 32),(R Z5321 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2585,Z6394,Z2585,Z2585⟩,⟨Z3591,Z7641,Z3591,Z3591⟩⟩,⟨⟨(R Z911 u86 86),(R (R (R Z4919 u15 15) u86 86) u126 126),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z1816 u100 100),(R (R Z5484 u91 91) u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u117 Z2744 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3833,(R (R (R Z7851 u64 64) u110 110) u128 128),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R Z4926 u15 15),Z917,Z917⟩,⟨(R u4 Z1831 4),(R (R Z5495 u91 91) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2751 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4132 u86 86) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1143,(R (R (R Z5051 u15 15) u120 120) u124 124),Z1143,Z1143⟩,⟨Z2030,(R Z5730 u126 126),Z2030,Z2030⟩,⟨(R u121 Z2944 121),(R Z7093 u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z387,(R Z4306 u126 126),Z387,Z387⟩,⟨Z1344,(R (R Z5169 u86 86) u124 124),Z1344,Z1344⟩,⟨(R u48 Z2249 48),Z6042,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3352,(R (R Z7361 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z681 78),Z4598,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1564,(R Z5337 u124 124),Z1564,Z1564⟩,⟨Z2607,Z6426,Z2607,Z2607⟩,⟨Z3608,(R (R Z7672 u64 64) u128 128),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),(R (R Z4960 u15 15) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1911 117),Z5524,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2807 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4179 u86 86) u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1181,(R Z5072 u86 86),Z1181,Z1181⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z5809 u126 126),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z3003 57),(R (R Z7141 u74 74) u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z4358 u91 91) u124 124),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u32 Z1407 32),(R (R Z5192 u86 86) u126 126),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2344 u110 110),(R Z6122 u74 74),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3412,(R (R Z7467 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z740,(R Z4638 u124 124),Z740,Z740⟩,⟨(R u32 Z1611 32),(R Z5388 u126 126),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2660,(R Z6518 u110 110),Z2660,Z2660⟩,⟨Z3675,(R Z7728 u110 110),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z88,(R Z4060 u15 15),Z88,Z88⟩,⟨(R u68 Z1013 68),(R Z4997 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1957,Z5565,Z1957,Z1957⟩,⟨Z2866,(R (R Z6945 u64 64) u128 128),Z2866,Z2866⟩⟩,⟨⟨Z316,Z4210,Z316,Z316⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5097 u86 86) u91 91),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u106 Z2176 106),(R Z5854 u124 124),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7191,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4405 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1474,(R Z5233 u126 126),Z1474,Z1474⟩,⟨Z2446,Z6238,Z2446,Z2446⟩,⟨Z3488,(R (R Z7530 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z757,(R Z4702 u126 126),Z757,Z757⟩,⟨(R u65 Z1698 65),(R Z5419 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2683,(R Z6642 u47 47),Z2683,Z2683⟩,⟨Z3741,(R Z7783 u110 110),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4100 u15 15),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1070 u86 86),(R (R Z5026 u15 15) u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2007,Z5662,Z2007,Z2007⟩,⟨(R u57 Z2927 57),(R (R Z7030 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4254 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1302,(R (R Z5135 u86 86) u124 124),Z1302,Z1302⟩,⟨Z2222,(R Z5958 u74 74),Z2222,Z2222⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7264 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4506 u126 126),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1505,(R Z5305 u126 126),Z1505,Z1505⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6334 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3543,Z7603,Z3543,Z3543⟩⟩,⟨⟨Z864,(R (R Z4905 u15 15) u86 86),Z864,Z864⟩,⟨Z1777,(R (R Z5460 u91 91) u120 120),Z1777,Z1777⟩,⟨(R u53 Z2731 53),Z6725,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3797,(R (R Z7836 u64 64) u128 128),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R (R Z4937 u15 15) u91 91),Z935,Z935⟩,⟨(R u4 Z1838 4),(R (R Z5499 u91 91) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2755 53),Z6816,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4146 u86 86),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1158,(R (R Z5055 u15 15) u124 124),Z1158,Z1158⟩,⟨Z2036,(R Z5743 u120 120),Z2036,Z2036⟩,⟨(R u57 Z2948 57),(R (R (R Z7106 u64 64) u74 74) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4314 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R (R Z5179 u86 86) u120 120),Z1358,Z1358⟩,⟨(R Z2266 u42 42),Z6077,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3359,(R (R Z7387 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R Z4607 u120 120),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨(R Z1579 u15 15),Z5355,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2611,Z6469,Z2611,Z2611⟩,⟨Z3615,(R (R (R Z7684 u64 64) u110 110) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R (R (R Z4964 u15 15) u91 91) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,(R Z5530 u126 126),Z1924,Z1924⟩,⟨(R u53 Z2817 53),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4185 u86 86),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u32 Z1187 32),(R Z5077 u86 86),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2100 57),(R (R Z5814 u124 124) u126 126),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3013 57),(R Z7153 u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4364 u91 91) u126 126),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5208 u91 91),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u48 Z2350 48),(R Z6146 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3418,(R (R Z7483 u47 47) u110 110),Z3418,Z3418⟩⟩,⟨⟨Z744,Z4674,Z744,Z744⟩,⟨(R u32 Z1618 32),Z5396,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2665,(R (R Z6529 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3689,Z7735,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4064 u15 15) u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5001 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1969,(R Z5578 u124 124),Z1969,Z1969⟩,⟨(R Z2880 u64 64),(R (R Z6970 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z323,Z4230,Z323,Z323⟩,⟨(R u57 Z1248 57),(R (R Z5101 u86 86) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 (R Z2186 u74 74) 106),(R Z5859 u120 120),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7201 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4410 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1479,(R Z5254 u120 120),Z1479,Z1479⟩,⟨(R Z2450 u112 112),(R Z6278 u110 110),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3495,(R (R Z7556 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z785 78),(R (R Z4713 u120 120) u126 126),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1734 u42 42),(R (R Z5427 u91 91) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2715 u100 100) u120 120),(R Z6662 u47 47),(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,⟨Z3761,(R (R (R Z7793 u64 64) u110 110) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4108 u15 15) u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1090,(R (R Z5033 u15 15) u124 124),Z1090,Z1090⟩,⟨Z2011,Z5679,Z2011,Z2011⟩,⟨(R u121 Z2931 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4270,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1311,(R Z5143 u86 86),Z1311,Z1311⟩,⟨Z2230,Z5974,Z2230,Z2230⟩,⟨(R Z3259 u128 128),(R (R Z7286 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u78 Z628 78),Z4524,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1513 32),(R Z5311 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6354,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3570,(R (R Z7626 u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨Z885,(R (R Z4910 u15 15) u86 86),Z885,Z885⟩,⟨Z1789,(R Z5473 u91 91),Z1789,Z1789⟩,⟨(R u117 Z2737 117),(R Z6742 u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3809,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z956,(R (R Z4949 u15 15) u124 124),Z956,Z956⟩,⟨(R u53 Z1885 53),(R (R (R Z5503 u91 91) u120 120) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4160 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1164,(R Z5061 u86 86),Z1164,Z1164⟩,⟨Z2046,(R (R Z5747 u120 120) u124 124),Z2046,Z2046⟩,⟨(R u57 Z2955 57),(R (R Z7115 u47 47) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4334 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1367,(R (R Z5183 u86 86) u120 120),Z1367,Z1367⟩,⟨(R Z2316 u47 47),Z6094,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3376,Z7409,Z3376,Z3376⟩⟩,⟨⟨Z732,(R Z4616 u126 126),Z732,Z732⟩,⟨Z1599,(R Z5361 u126 126),Z1599,Z1599⟩,⟨Z2634,Z6486,Z2634,Z2634⟩,⟨Z3633,(R (R Z7696 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,(R Z3903 u86 86),Z35,Z35⟩,⟨(R u4 Z990 4),(R Z4974 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1937,Z5537,Z1937,Z1937⟩,⟨(R u53 Z2821 53),(R (R (R Z6900 u64 64) u74 74) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z281,Z4190,Z281,Z281⟩,⟨(R u32 Z1200 32),(R (R Z5085 u86 86) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5829 u124 124),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3037 121),(R Z7165 u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z541,Z4378,Z541,Z541⟩,⟨(R (R Z1446 u96 96) u124 124),Z5223,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2438,(R Z6164 u74 74),Z2438,Z2438⟩,⟨Z3425,(R (R Z7488 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z748,(R Z4683 u124 124),Z748,Z748⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5409 u124 124),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2671,(R Z6554 u110 110),Z2671,Z2671⟩,⟨Z3721,(R (R Z7753 u64 64) u128 128),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4078 u15 15),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1036 53),(R Z5007 u15 15),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1975 u110 110),(R (R Z5582 u120 120) u126 126),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2916 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z330,(R Z4238 u120 120),Z330,Z330⟩,⟨(R u121 Z1270 121),(R Z5110 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2193,(R (R Z5864 u120 120) u126 126),Z2193,Z2193⟩,⟨(R Z3180 u64 64),(R (R Z7237 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4420,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1496,(R Z5266 u126 126),Z1496,Z1496⟩,⟨(R u48 Z2467 48),Z6298,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3505,Z7567,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z814 1),(R Z4718 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R Z5448 u91 91),Z1744,Z1744⟩,⟨(R u53 Z2721 53),(R Z6694 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3776,(R (R Z7817 u64 64) u128 128),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4114 u15 15) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1098,(R (R Z5043 u15 15) u120 120),Z1098,Z1098⟩,⟨Z2021,(R (R Z5703 u120 120) u126 126),Z2021,Z2021⟩,⟨(R u121 Z2936 121),(R Z7051 u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4291,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1325,(R Z5147 u86 86),Z1325,Z1325⟩,⟨Z2236,Z5994,Z2236,Z2236⟩,⟨Z3321,(R (R Z7292 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z633 78),(R Z4538 u120 120),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R Z5316 u91 91),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨Z2576,Z6377,Z2576,Z2576⟩,⟨Z3579,Z7634,Z3579,Z3579⟩⟩,⟨⟨Z890,(R (R Z4916 u15 15) u86 86),Z890,Z890⟩,⟨(R Z1813 u100 100),(R (R Z5479 u91 91) u126 126),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u117 Z2741 117),Z6749,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3828,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u91 91),(R (R Z4954 u15 15) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1903 117),(R (R Z5507 u91 91) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2763 53),Z6842,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4174 u86 86) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1176,(R Z5067 u86 86),Z1176,Z1176⟩,⟨Z2060,(R Z5752 u126 126),Z2060,Z2060⟩,⟨Z2999,(R Z7131 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z431 65),(R Z4346 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1399 32),(R (R (R Z5188 u86 86) u120 120) u126 126),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2321 u47 47),(R Z6106 u74 74),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3384,(R Z7440 u110 110),Z3384,Z3384⟩⟩,⟨⟨Z736,Z4630,Z736,Z736⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5370 u124 124),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2645,(R (R Z6492 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3644,(R (R Z7717 u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4052 u15 15) u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4978 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1945,(R Z5555 u120 120),Z1945,Z1945⟩,⟨(R u117 Z2845 117),Z6934,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z304,Z4198,Z304,Z304⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z5091 u86 86) u91 91),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2125 121),(R (R Z5833 u120 120) u126 126),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3074 u64 64),(R (R (R (R Z7171 u47 47) u64 64) u74 74) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z546,Z4390,Z546,Z546⟩,⟨Z1470,Z5229,Z1470,Z1470⟩,⟨Z2442,(R Z6218 u110 110),Z2442,Z2442⟩,⟨Z3441,(R (R Z7511 u64 64) u128 128),Z3441,Z3441⟩⟩,⟨⟨Z752,Z4692,Z752,Z752⟩,⟨(R u1 Z1663 1),(R Z5414 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2678,(R (R Z6598 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3735,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4092 u15 15),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 Z1064 117),(R Z5011 u15 15),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1998 u47 47),Z5655,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2920 57),Z7007,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4245 u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1282 u91 91),(R Z5129 u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2216,(R (R Z5870 u120 120) u124 124),Z2216,Z2216⟩,⟨Z3211,(R (R Z7247 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z592 68),Z4490,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1500,(R Z5289 u124 124),Z1500,Z1500⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),Z6314,(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3531,Z7586,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z845 65),(R Z4726 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z5453 u91 91),Z1765,Z1765⟩,⟨(R u53 Z2725 53),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3786,(R (R (R Z7829 u64 64) u110 110) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4124 u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1130,(R (R Z5047 u15 15) u120 120),Z1130,Z1130⟩,⟨Z2026,(R Z5707 u126 126),Z2026,Z2026⟩,⟨(R u121 Z2940 121),(R (R Z7078 u74 74) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4300 u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1337 u74 74),(R (R Z5163 u86 86) u126 126),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2240,Z6022,Z2240,Z2240⟩,⟨Z3337,(R (R Z7342 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z639,(R Z4546 u126 126),Z639,Z639⟩,⟨(R u32 Z1557 32),(R (R Z5324 u91 91) u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2598,(R (R Z6400 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3593,(R (R Z7642 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z4920 u15 15) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1822 4),(R (R Z5485 u91 91) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),Z6781,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3835,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3859,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z922,(R Z4931 u15 15),Z922,Z922⟩,⟨(R u4 Z1834 4),(R (R Z5496 u91 91) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2752 117),Z6800,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4134 u86 86),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1146,(R (R (R Z5052 u15 15) u120 120) u126 126),Z1146,Z1146⟩,⟨(R u48 Z2032 48),Z5738,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2945 121),(R (R (R Z7094 u64 64) u74 74) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4308 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1346,(R (R Z5170 u86 86) u126 126),Z1346,Z1346⟩,⟨Z2250,Z6050,Z2250,Z2250⟩,⟨Z3353,Z7368,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z686 78),Z4604,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1566,(R Z5338 u126 126),Z1566,Z1566⟩,⟨Z2608,(R Z6434 u110 110),Z2608,Z2608⟩,⟨Z3609,(R (R Z7677 u64 64) u128 128),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R (R Z4961 u15 15) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1913 117),Z5527,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2808 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4180 u86 86) u124 124),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1182,(R (R Z5073 u86 86) u91 91),Z1182,Z1182⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R Z5811 u120 120) u124 124),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z3010 57),(R Z7143 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4359 u91 91) u124 124),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u32 Z1413 32),(R Z5193 u91 91),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2345 u110 110),(R Z6126 u74 74),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3413,(R (R Z7473 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z741,(R Z4640 u124 124),Z741,Z741⟩,⟨(R u32 Z1612 32),(R Z5393 u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2661,(R Z6519 u110 110),Z2661,Z2661⟩,⟨Z3680,(R (R (R Z7729 u64 64) u110 110) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4061 u15 15) u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4998 u15 15) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1962,Z5572,Z1962,Z1962⟩,⟨Z2869,Z6953,Z2869,Z2869⟩⟩,⟨⟨Z317,Z4212,Z317,Z317⟩,⟨Z1235,(R (R (R Z5098 u86 86) u91 91) u120 120),Z1235,Z1235⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z5855 u126 126),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7197,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4406 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1475,Z5234,Z1475,Z1475⟩,⟨Z2447,Z6254,Z2447,Z2447⟩,⟨Z3489,Z7533,Z3489,Z3489⟩⟩,⟨⟨Z758,(R Z4704 u126 126),Z758,Z758⟩,⟨Z1706,(R Z5423 u91 91),Z1706,Z1706⟩,⟨Z2684,Z6646,Z2684,Z2684⟩,⟨Z3756,(R (R Z7786 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4102 u15 15),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1082,(R Z5028 u15 15),Z1082,Z1082⟩,⟨Z2008,(R Z5676 u120 120),Z2008,Z2008⟩,⟨(R u57 Z2928 57),(R (R Z7031 u47 47) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4256 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1305,(R (R Z5136 u86 86) u126 126),Z1305,Z1305⟩,⟨Z2223,Z5962,Z2223,Z2223⟩,⟨Z3254,(R (R Z7277 u64 64) u128 128),Z3254,Z3254⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4508 u126 126),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1507,(R (R Z5307 u120 120) u124 124),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6338 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3550,(R (R Z7604 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨Z869,(R (R (R Z4906 u15 15) u86 86) u91 91),Z869,Z869⟩,⟨Z1782,(R (R Z5461 u91 91) u124 124),Z1782,Z1782⟩,⟨(R u53 Z2732 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3801,(R (R Z7837 u47 47) u110 110),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,(R Z4941 u15 15),Z938,Z938⟩,⟨Z1871,(R (R Z5500 u91 91) u124 124),Z1871,Z1871⟩,⟨(R u53 Z2756 53),Z6823,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4148 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1160,(R (R Z5056 u15 15) u126 126),Z1160,Z1160⟩,⟨(R u48 Z2038 48),(R Z5744 u124 124),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2950 57),(R Z7112 u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4316 u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1363,(R (R Z5180 u86 86) u124 124),Z1363,Z1363⟩,⟨(R u106 Z2272 106),Z6078,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3372,(R (R (R Z7394 u64 64) u110 110) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4608 u120 120),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1593,Z5357,Z1593,Z1593⟩,⟨Z2613,Z6470,Z2613,Z2613⟩,⟨Z3617,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R (R Z4965 u15 15) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1928,Z5531,Z1928,Z1928⟩,⟨(R u53 Z2818 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4186 u86 86),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u32 Z1190 32),(R Z5079 u86 86),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u57 Z2102 57),(R Z5824 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3014 57),(R Z7156 u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z517,(R Z4366 u91 91),Z517,Z517⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5210 u91 91),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u48 Z2351 48),(R (R Z6154 u74 74) u110 110),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3420,(R Z7484 u110 110),Z3420,Z3420⟩⟩,⟨⟨Z745,(R Z4678 u120 120),Z745,Z745⟩,⟨(R u32 Z1620 32),(R Z5404 u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2666,(R (R Z6531 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3691,Z7739,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4066 u15 15),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1030 53),(R Z5003 u15 15),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1971 u110 110),(R Z5579 u126 126),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2881 u64 64),Z6976,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z327,Z4232,Z327,Z327⟩,⟨(R u57 Z1253 57),(R Z5103 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R Z5860 u124 124) u126 126),(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7226 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4412 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1485,Z5262,Z1485,Z1485⟩,⟨(R Z2451 u112 112),Z6286,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3498,(R (R (R Z7563 u64 64) u110 110) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4714 u120 120) u126 126),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1735,(R (R Z5428 u91 91) u124 124),Z1735,Z1735⟩,⟨(R (R Z2716 u100 100) u124 124),Z6666,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,⟨Z3762,(R (R (R Z7795 u47 47) u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4110 u15 15) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1093,(R (R Z5034 u15 15) u126 126),Z1093,Z1093⟩,⟨Z2012,(R Z5683 u120 120),Z2012,Z2012⟩,⟨(R u121 Z2932 121),(R Z7038 u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4272,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1315,(R (R Z5144 u86 86) u120 120),Z1315,Z1315⟩,⟨Z2233,Z5978,Z2233,Z2233⟩,⟨(R Z3260 u128 128),(R (R Z7287 u47 47) u110 110),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u78 Z629 78),Z4530,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 Z1515 32),(R Z5312 u126 126),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6358,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3574,(R (R Z7627 u47 47) u110 110),Z3574,Z3574⟩⟩,⟨⟨Z887,(R (R Z4912 u15 15) u86 86),Z887,Z887⟩,⟨Z1803,(R Z5475 u91 91),Z1803,Z1803⟩,⟨(R u117 Z2738 117),(R Z6743 u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3823,(R (R Z7842 u64 64) u128 128),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u91 91),(R (R Z4950 u15 15) u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1888 53),(R (R (R Z5504 u91 91) u120 120) u126 126),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2760 53),Z6833,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4166 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1165,(R Z5062 u86 86),Z1165,Z1165⟩,⟨(R u48 Z2047 48),(R (R Z5748 u120 120) u126 126),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R (R Z7117 u64 64) u74 74) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4336 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,(R (R Z5184 u86 86) u124 124),Z1394,Z1394⟩,⟨(R Z2318 u47 47),(R (R Z6098 u64 64) u128 128),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3378,(R (R Z7410 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z733,Z4617,Z733,Z733⟩,⟨(R (R Z1600 u91 91) u96 96),Z5365,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2635,(R (R Z6489 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3637,Z7703,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4049 u15 15) u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4975 u15 15) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1939,(R Z5538 u120 120),Z1939,Z1939⟩,⟨(R u53 Z2822 53),Z6902,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z291,Z4192,Z291,Z291⟩,⟨(R u32 Z1202 32),(R (R Z5086 u86 86) u126 126),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5830 u126 126),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z3039 121),(R (R (R Z7166 u64 64) u74 74) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4380,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1447,Z5224,Z1447,Z1447⟩,⟨Z2439,Z6174,Z2439,Z2439⟩,⟨Z3427,Z7490,Z3427,Z3427⟩⟩,⟨⟨Z749,(R Z4686 u126 126),Z749,Z749⟩,⟨(R (R u32 Z1630 32) u64 64),Z5411,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2672,(R (R Z6568 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3722,(R (R Z7758 u64 64) u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4080 u15 15),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R (R Z5008 u15 15) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1976 u110 110),(R Z5583 u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2917 57),Z6995,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z332,(R Z4240 u120 120),Z332,Z332⟩,⟨(R u121 Z1271 121),(R (R Z5111 u86 86) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,(R Z5865 u120 120),Z2198,Z2198⟩,⟨(R Z3181 u64 64),Z7242,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4470,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1497,(R Z5281 u120 120),Z1497,Z1497⟩,⟨(R u48 Z2469 48),Z6302,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3527,Z7569,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z823 1),(R Z4720 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1746 106),(R (R Z5450 u91 91) u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2722 53),(R (R (R Z6697 u64 64) u110 110) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3778,(R (R Z7822 u64 64) u128 128),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4116 u15 15) u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1100,(R (R Z5044 u15 15) u124 124),Z1100,Z1100⟩,⟨Z2023,(R Z5704 u120 120),Z2023,Z2023⟩,⟨(R u121 Z2937 121),(R (R (R Z7052 u64 64) u74 74) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4292,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1329,(R Z5157 u86 86),Z1329,Z1329⟩,⟨Z2237,Z6002,Z2237,Z2237⟩,⟨Z3323,(R (R Z7306 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z634 78),(R Z4539 u120 120),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1553,(R Z5318 u91 91),Z1553,Z1553⟩,⟨Z2581,Z6378,Z2581,Z2581⟩,⟨Z3586,Z7637,Z3586,Z3586⟩⟩,⟨⟨Z899,(R (R (R Z4917 u15 15) u86 86) u120 120),Z899,Z899⟩,⟨(R Z1814 u100 100),(R Z5482 u91 91),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u117 Z2742 117),Z6757,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3829,(R (R Z7848 u64 64) u128 128),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z969 u91 91),(R (R Z4955 u15 15) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1905 117),(R (R Z5508 u91 91) u126 126),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2785 117),Z6846,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4175 u86 86) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1178,(R (R Z5069 u86 86) u120 120),Z1178,Z1178⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z5792 u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z3000 57),(R (R Z7134 u47 47) u74 74),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4352 u91 91),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u32 Z1400 32),(R (R Z5189 u86 86) u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2334,(R Z6110 u74 74),Z2334,Z2334⟩,⟨Z3385,(R (R Z7443 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z737,Z4632,Z737,Z737⟩,⟨(R u32 Z1607 32),(R Z5371 u126 126),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2646,Z6494,Z2646,Z2646⟩,⟨Z3645,Z7721,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4054 u15 15),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4991 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1948,Z5561,Z1948,Z1948⟩,⟨(R u117 Z2846 117),Z6935,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z306 u15 15),Z4200,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R Z5093 u86 86) u91 91),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u121 Z2126 121),(R Z5834 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3075 u64 64),(R (R (R Z7172 u64 64) u74 74) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4392,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1471,Z5230,Z1471,Z1471⟩,⟨Z2443,(R Z6222 u47 47),Z2443,Z2443⟩,⟨Z3443,Z7515,Z3443,Z3443⟩⟩,⟨⟨Z753,(R Z4695 u120 120),Z753,Z753⟩,⟨(R u1 Z1668 1),(R (R Z5415 u124 124) u126 126),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2679,(R (R Z6600 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3737,(R (R Z7768 u64 64) u128 128),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4097 u15 15),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),(R Z5021 u15 15),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2000,Z5657,Z2000,Z2000⟩,⟨(R u57 Z2921 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4246 u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1288,(R Z5130 u86 86),Z1288,Z1288⟩,⟨Z2219,(R (R Z5871 u120 120) u126 126),Z2219,Z2219⟩,⟨(R (R Z3232 u47 47) u64 64),Z7255,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z599,(R Z4498 u120 120),Z599,Z599⟩,⟨(R u32 Z1501 32),(R Z5290 u126 126),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),Z6322,(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,⟨Z3534,(R (R Z7587 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z849 65),(R Z4730 u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1770,(R Z5456 u91 91),Z1770,Z1770⟩,⟨(R u53 Z2727 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3789,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),(R Z4126 u86 86),(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z1132,(R (R Z5048 u15 15) u124 124),Z1132,Z1132⟩,⟨Z2027,(R Z5721 u120 120),Z2027,Z2027⟩,⟨(R u121 Z2941 121),(R Z7080 u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4302 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1338 u74 74),(R Z5164 u86 86),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2241,(R (R Z6028 u64 64) u128 128),Z2241,Z2241⟩,⟨Z3339,Z7351,Z3339,Z3339⟩⟩,⟨⟨Z641,(R Z4548 u126 126),Z641,Z641⟩,⟨(R u32 Z1558 32),(R (R Z5325 u91 91) u126 126),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2599,Z6402,Z2599,Z2599⟩,⟨Z3594,(R (R Z7651 u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨Z914,(R (R Z4922 u15 15) u91 91),Z914,Z914⟩,⟨(R u4 Z1825 4),(R (R Z5486 u91 91) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),Z6782,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3860,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z928,(R (R Z4933 u15 15) u120 120),Z928,Z928⟩,⟨(R u4 Z1836 4),(R (R Z5497 u91 91) u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,(R (R Z6805 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z182 1),(R Z4136 u86 86),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1151,(R (R Z5053 u15 15) u120 120),Z1151,Z1151⟩,⟨Z2033,(R Z5740 u124 124),Z2033,Z2033⟩,⟨Z2946,(R Z7102 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z392 1),Z4310,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1347,(R Z5171 u86 86),Z1347,Z1347⟩,⟨(R u48 Z2259 48),Z6058,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3355,(R (R Z7382 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z692 78),(R Z4605 u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1568,Z5352,Z1568,Z1568⟩,⟨Z2609,Z6442,Z2609,Z2609⟩,⟨Z3613,(R (R Z7681 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),(R (R (R Z4962 u15 15) u91 91) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1914 117),(R Z5528 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2809 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4182 u86 86) u126 126),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u32 Z1184 32),(R Z5074 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2083,(R (R Z5812 u120 120) u126 126),Z2083,Z2083⟩,⟨(R u57 Z3011 57),(R (R (R Z7144 u64 64) u74 74) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z493,(R (R Z4360 u91 91) u124 124),Z493,Z493⟩,⟨Z1418,(R Z5205 u124 124),Z1418,Z1418⟩,⟨(R Z2346 u110 110),(R Z6130 u74 74),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3415,(R (R Z7478 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z742,(R Z4644 u126 126),Z742,Z742⟩,⟨(R u32 Z1614 32),(R Z5394 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2662,Z6526,Z2662,Z2662⟩,⟨Z3682,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4062 u15 15) u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4999 u15 15) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1963,(R Z5573 u120 120),Z1963,Z1963⟩,⟨Z2875,(R (R Z6958 u64 64) u128 128),Z2875,Z2875⟩⟩,⟨⟨Z321,Z4220,Z321,Z321⟩,⟨(R u57 Z1239 57),(R (R (R Z5099 u86 86) u91 91) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R Z5857 u120 120) u124 124),(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7198 u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4407 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1476,Z5247,Z1476,Z1476⟩,⟨(R Z2448 u112 112),Z6266,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3491,(R (R Z7538 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R (R Z4710 u120 120) u124 124),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1712,(R Z5425 u91 91),Z1712,Z1712⟩,⟨Z2690,Z6654,Z2690,Z2690⟩,⟨Z3758,(R (R Z7790 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4104 u15 15),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1087,(R Z5030 u15 15),Z1087,Z1087⟩,⟨Z2009,(R Z5677 u124 124),Z2009,Z2009⟩,⟨(R u57 Z2929 57),(R (R (R Z7033 u64 64) u110 110) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4266,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1308,(R Z5137 u86 86),Z1308,Z1308⟩,⟨Z2224,Z5966,Z2224,Z2224⟩,⟨Z3256,(R (R Z7282 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R u78 Z626 78),Z4510,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1509,(R (R Z5308 u120 120) u126 126),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6342,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3566,(R (R Z7617 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨Z879,(R (R Z4907 u15 15) u86 86),Z879,Z879⟩,⟨Z1787,(R (R Z5462 u91 91) u126 126),Z1787,Z1787⟩,⟨(R u53 Z2735 53),(R Z6733 u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3803,(R Z7838 u110 110),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R Z4943 u15 15),Z940,Z940⟩,⟨(R u53 Z1874 53),(R (R Z5501 u91 91) u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),Z6824,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4154 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1161,(R Z5057 u86 86),Z1161,Z1161⟩,⟨(R u48 Z2039 48),(R Z5745 u126 126),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2951 57),(R Z7113 u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4322 u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1364,(R (R Z5181 u86 86) u126 126),Z1364,Z1364⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z6086 u110 110),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3373,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R Z4610 u124 124),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1594,(R Z5359 u120 120),Z1594,Z1594⟩,⟨Z2620,Z6471,Z2620,Z2620⟩,⟨Z3619,(R (R Z7687 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R Z4967 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1931,Z5534,Z1931,Z1931⟩,⟨(R u53 Z2819 53),(R Z6886 u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4187 u86 86),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u32 Z1191 32),(R Z5080 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5827,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3015 57),(R (R (R Z7157 u64 64) u74 74) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z532,Z4374,Z532,Z532⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5218 u91 91) u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2356,(R (R Z6158 u47 47) u74 74),Z2356,Z2356⟩,⟨Z3422,(R (R (R Z7485 u64 64) u110 110) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z746,(R Z4679 u120 120),Z746,Z746⟩,⟨(R u32 Z1623 32),(R Z5405 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2667,Z6542,Z2667,Z2667⟩,⟨Z3718,(R (R Z7740 u64 64) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4068 u15 15),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5004 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1972 u110 110),Z5580,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2883 u64 64),(R (R Z6981 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z328,Z4234,Z328,Z328⟩,⟨(R u57 Z1254 57),(R Z5107 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),(R Z5861 u124 124),(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨Z3175,Z7229,Z3175,Z3175⟩⟩,⟨⟨(R u4 Z566 4),(R Z4414 u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1487,Z5263,Z1487,Z1487⟩,⟨(R Z2452 u112 112),(R (R Z6292 u64 64) u128 128),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3501,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4715 u120 120) u126 126),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1736 u42 42),(R Z5443 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R Z6669 u64 64) u128 128),(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,⟨Z3763,(R (R Z7796 u64 64) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4112 u15 15) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1095,(R Z5035 u15 15),Z1095,Z1095⟩,⟨Z2013,(R Z5698 u120 120),Z2013,Z2013⟩,⟨(R u121 Z2933 121),(R Z7042 u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4282,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1316,(R (R Z5145 u86 86) u124 124),Z1316,Z1316⟩,⟨Z2234,Z5982,Z2234,Z2234⟩,⟨(R Z3261 u128 128),(R (R (R Z7289 u64 64) u110 110) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u78 Z631 78),Z4536,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1518,(R Z5313 u91 91),Z1518,Z1518⟩,⟨Z2560,Z6362,Z2560,Z2560⟩,⟨Z3575,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z888,(R (R Z4913 u15 15) u86 86),Z888,Z888⟩,⟨Z1805,(R (R Z5477 u91 91) u120 120),Z1805,Z1805⟩,⟨(R u117 Z2739 117),(R Z6746 u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3826,(R Z7844 u110 110),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z966,(R Z4951 u15 15),Z966,Z966⟩,⟨(R u53 Z1891 53),(R (R Z5505 u91 91) u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2761 53),Z6837,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4168 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1166,(R Z5064 u86 86),Z1166,Z1166⟩,⟨(R u48 Z2050 48),(R Z5749 u120 120),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2981 121),(R Z7126 u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4338 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1395 32),(R (R Z5185 u86 86) u126 126),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2319 u47 47),(R (R Z6100 u64 64) u128 128),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3380,(R (R Z7422 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨Z734,Z4626,Z734,Z734⟩,⟨(R (R Z1601 u91 91) u96 96),Z5368,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2639,(R (R Z6490 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3641,(R (R Z7704 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4050 u15 15) u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4976 u15 15) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1942,(R Z5540 u126 126),Z1942,Z1942⟩,⟨(R u117 Z2843 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4194 u91 91),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1205,(R Z5087 u86 86),Z1205,Z1205⟩,⟨(R u121 Z2121 121),Z5831,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3072,(R (R Z7168 u74 74) u110 110),Z3072,Z3072⟩⟩,⟨⟨(R Z544 u91 91),Z4386,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1450,Z5226,Z1450,Z1450⟩,⟨Z2440,Z6206,Z2440,Z2440⟩,⟨Z3428,Z7506,Z3428,Z3428⟩⟩,⟨⟨Z750,(R Z4688 u126 126),Z750,Z750⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5412 u120 120) u124 124),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2673,Z6578,Z2673,Z2673⟩,⟨Z3729,(R (R Z7762 u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4088 u15 15),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u53 Z1039 53),(R (R Z5009 u15 15) u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1977,(R Z5585 u124 124),Z1977,Z1977⟩,⟨(R u57 Z2918 57),Z6999,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z334,(R Z4242 u124 124),Z334,Z334⟩,⟨(R u121 Z1279 121),(R (R Z5113 u86 86) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2210 u47 47),(R (R Z5866 u124 124) u126 126),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3182 u64 64),(R Z7244 u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4482,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1498,(R Z5283 u126 126),Z1498,Z1498⟩,⟨(R u48 Z2472 48),Z6306,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3528,Z7576,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4722 u124 124) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1755 106),(R (R Z5451 u91 91) u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2723 53),(R Z6702 u47 47),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3780,(R (R Z7826 u64 64) u128 128),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4120 u15 15),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1102,(R (R Z5045 u15 15) u126 126),Z1102,Z1102⟩,⟨Z2024,(R (R Z5705 u124 124) u126 126),Z2024,Z2024⟩,⟨(R u121 Z2938 121),(R (R (R Z7067 u64 64) u74 74) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4296,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1335 u74 74),(R Z5159 u86 86),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2238,Z6006,Z2238,Z2238⟩,⟨Z3325,(R (R Z7319 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z635 78),(R Z4540 u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1554 32),(R Z5319 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2582,(R Z6386 u110 110),Z2582,Z2582⟩,⟨Z3589,(R Z7640 u47 47),Z3589,Z3589⟩⟩,⟨⟨Z905,(R (R (R Z4918 u15 15) u86 86) u124 124),Z905,Z905⟩,⟨(R Z1815 u100 100),(R Z5483 u91 91),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u117 Z2743 117),Z6762,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3830,(R (R (R (R Z7850 u47 47) u64 64) u110 110) u128 128),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R (R Z4957 u15 15) u91 91),Z970,Z970⟩,⟨(R u117 Z1907 117),Z5521,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R (R Z2805 u86 86) u120 120) u126 126),(R (R Z6847 u64 64) u128 128),(R (R (R Z2805 u86 86) u120 120) u126 126),(R (R (R Z2805 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z225,(R (R Z4176 u86 86) u120 120),Z225,Z225⟩,⟨Z1179,(R (R Z5070 u86 86) u124 124),Z1179,Z1179⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z5803 u120 120),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z3001 57),(R Z7135 u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4354 u91 91) u120 120),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u32 Z1401 32),(R (R (R Z5190 u86 86) u124 124) u126 126),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2336,(R Z6114 u74 74),Z2336,Z2336⟩,⟨Z3386,(R (R Z7452 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z738,(R Z4634 u120 120),Z738,Z738⟩,⟨(R u32 Z1608 32),(R Z5386 u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2649,Z6510,Z2649,Z2649⟩,⟨Z3647,(R (R Z7722 u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4056 u15 15),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4993 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1951,(R Z5562 u120 120),Z1951,Z1951⟩,⟨(R u117 Z2847 117),Z6940,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z307 u15 15),Z4206,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R Z5094 u86 86) u91 91),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2128 121),(R Z5836 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3077 u64 64),Z7186,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4398,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1472,(R Z5231 u120 120),Z1472,Z1472⟩,⟨Z2444,Z6226,Z2444,Z2444⟩,⟨Z3445,Z7516,Z3445,Z3445⟩⟩,⟨⟨Z755,(R Z4696 u120 120),Z755,Z755⟩,⟨(R u65 Z1689 65),(R Z5416 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2680,Z6630,Z2680,Z2680⟩,⟨Z3738,(R (R Z7781 u64 64) u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4098 u15 15),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R Z5023 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2001 u47 47),(R Z5660 u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2922 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4248 u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1299,(R Z5132 u86 86),Z1299,Z1299⟩,⟨Z2220,(R (R Z5872 u124 124) u126 126),Z2220,Z2220⟩,⟨(R Z3233 u64 64),(R (R Z7256 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z618,(R Z4500 u120 120),Z618,Z618⟩,⟨(R u32 Z1502 32),(R Z5299 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),Z6326,(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,⟨Z3538,Z7595,Z3538,Z3538⟩⟩,⟨⟨(R u65 Z851 65),(R Z4731 u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,(R Z5458 u91 91),Z1773,Z1773⟩,⟨(R u53 Z2728 53),Z6716,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3791,(R (R Z7832 u64 64) u128 128),Z3791,Z3791⟩⟩⟩,⟨⟨⟨Z175,(R Z4128 u86 86),Z175,Z175⟩,⟨Z1135,(R (R Z5049 u15 15) u126 126),Z1135,Z1135⟩,⟨Z2028,(R Z5728 u120 120),Z2028,Z2028⟩,⟨(R u121 Z2942 121),(R (R (R Z7081 u64 64) u74 74) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4303 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1339 u74 74),(R Z5166 u86 86),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2242,(R Z6030 u74 74),Z2242,Z2242⟩,⟨Z3341,(R (R Z7352 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z651,Z4590,Z651,Z651⟩,⟨(R u32 Z1560 32),(R Z5326 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2600,Z6422,Z2600,Z2600⟩,⟨Z3595,(R (R Z7659 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨(R Z915 u86 86),(R Z4923 u15 15),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1827 4),(R Z5487 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),Z6787,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27551 ok27551)
