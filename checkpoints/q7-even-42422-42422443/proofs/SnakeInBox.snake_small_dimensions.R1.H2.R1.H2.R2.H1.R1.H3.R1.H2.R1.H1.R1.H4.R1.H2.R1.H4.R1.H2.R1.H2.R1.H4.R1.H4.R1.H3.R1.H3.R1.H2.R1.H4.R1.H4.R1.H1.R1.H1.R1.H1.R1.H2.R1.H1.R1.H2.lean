import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s28223 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138547525812278) (lf 90117) (lf 90117)) (node (lf 33538124898317) (lf 1144046258828066928) (lf 33538124898317) (lf 33538124898317)) (node (lf 9076798002144061472918) (lf 999895883695128588) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17114783975)) (node (node (lf 1646745) (lf 1135030260326170720) (lf 1646745) (lf 1646745)) (node (lf 16174686353) (lf 9150611983537613340730) (lf 16174686353) (lf 16174686353)) (node (lf 1013431976714698912) (lf 1556500) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3244303)) (node (node (lf 1243006692703223812) (lf 1144008871808253996) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 15369543875) (lf 9150666049822886068324) (lf 15369543875) (lf 15369543875)) (node (lf 893003) (lf 8560036935707285307424) (lf 893003) (lf 893003)) (lf 3490139)) (node (node (lf 10773096719422698307588) (lf 1144009971320061998) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1071978771065159822) (lf 1022431475763118118) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13577312605488510795824) (lf 13153894460) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1116987274514333740))) (node (node (node (lf 1597573) (lf 1135009369605242938) (lf 1597573) (lf 1597573)) (node (lf 1062946280693907596) (lf 136347495530550) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 136903762043081) (lf 855766402102116366) (lf 136903762043081) (lf 136903762043081)) (lf 1121531563521933528)) (node (node (lf 1155085) (lf 1080990363332509798) (lf 1155085) (lf 1155085)) (node (lf 1396180759362191382) (lf 1117010363385823308) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 134705812644005) (lf 87970996813846) (lf 134705812644005) (lf 134705812644005)) (lf 3162407)) (node (node (lf 10805780631) (lf 8855401020266358947884) (lf 10805780631) (lf 10805780631)) (node (lf 4899528773) (lf 1022408384273760268) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 107762877497376) (lf 1958091) (lf 1958091)) (lf 3309929)) (node (node (lf 1368103) (lf 9372080992216517935150) (lf 1368103) (lf 1368103)) (node (lf 16174948497) (lf 15235317828) (lf 16174948497) (lf 16174948497)) (node (lf 811091) (lf 120959433146436) (lf 811091) (lf 811091)) (lf 1026916381478387758))) (node (node (node (lf 1155205) (lf 131950455947340) (lf 1155205) (lf 1155205)) (node (lf 131403519221903) (lf 1117018059967332406) (lf 131403519221903) (lf 131403519221903)) (node (lf 1810525) (lf 91268994875406) (lf 1810525) (lf 1810525)) (lf 210015244697710)) (node (node (lf 783705509597364358) (lf 1144046255808168048) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015911276715) (lf 1144046255204073548) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076843046387410583718) (lf 12751912982) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3440955)) (node (node (lf 10738679948) (lf 9298239971626505338924) (lf 10738679948) (lf 10738679948)) (node (lf 15638012101) (lf 124808529051668) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 11006345252) (lf 8389501005) (lf 8389501005)) (lf 3375481)) (node (node (lf 7046766631) (lf 1135009372759359546) (lf 7046766631) (lf 7046766631)) (node (lf 14832787653) (lf 14764761180) (lf 14832787653) (lf 14832787653)) (node (lf 1859795) (lf 120960775323736) (lf 1859795) (lf 1859795)) (lf 12080701516))) (node (node (node (lf 598041) (lf 1135024762768031830) (lf 598041) (lf 598041)) (node (lf 11215841098488869093392) (lf 1080966172667117626) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332555800609) (lf 120955809267726) (lf 53332555800609) (lf 53332555800609)) (lf 3416479)) (node (node (lf 10805715085) (lf 963869287847215148) (lf 10805715085) (lf 10805715085)) (node (lf 139650796044462) (lf 9372081014206750490710) (lf 139650796044462) (lf 139650796044462)) (node (lf 132506789404873) (lf 855780696558796826) (lf 132506789404873) (lf 132506789404873)) (lf 3457357)) (node (node (lf 1319065) (lf 1080959575597170734) (lf 1319065) (lf 1319065)) (node (lf 14966989003) (lf 15234973722) (lf 14966989003) (lf 14966989003)) (node (lf 8523735087) (lf 120957419880486) (lf 8523735087) (lf 8523735087)) (lf 3408255)) (node (node (lf 3959791659) (lf 1035951071677956192) (lf 3959791659) (lf 3959791659)) (node (lf 119311441748167) (lf 82472767504396) (lf 119311441748167) (lf 119311441748167)) (lf 16443547829) (lf 139650057429118)))) (node (node (node (node (lf 286727) (lf 102263641702458) (lf 286727) (lf 286727)) (node (lf 59927477755949) (lf 102259682132022) (lf 59927477755949) (lf 59927477755949)) (node (lf 66526963769431) (lf 12751831052) (lf 66526963769431) (lf 66526963769431)) (lf 2039929)) (node (node (lf 1006739467) (lf 1144037459110920199) (lf 1006739467) (lf 1006739467)) (node (lf 3691405331) (lf 9298194943326812946490) (lf 3691405331) (lf 3691405331)) (node (lf 843875) (lf 14496235540) (lf 843875) (lf 843875)) (lf 3277077)) (node (node (lf 3691192343) (lf 8412553061706957799468) (lf 3691192343) (lf 3691192343)) (node (lf 12027664485213765386246) (lf 9150666050922397696102) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 909355) (lf 96767761055776) (lf 909355) (lf 909355)) (lf 3408225)) (node (node (lf 99517413499043) (lf 8855446057362144362542) (lf 99517413499043) (lf 99517413499043)) (node (lf 53331750395977) (lf 1022431476434206768) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506789224625) (lf 122060555386940) (lf 132506789224625) (lf 132506789224625)) (lf 1135001673158066220))) (node (node (node (lf 1597575) (lf 1144016568860000314) (lf 1597575) (lf 1597575)) (node (lf 26941189349391) (lf 1026938369496236086) (lf 26941189349391) (lf 26941189349391)) (node (lf 15101272217) (lf 6493947546356924235790) (lf 15101272217) (lf 15101272217)) (lf 2072701)) (node (node (lf 9887797121270329483268) (lf 1135033558861054054) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 2039989) (lf 1080987063388209228) (lf 2039989) (lf 2039989)) (node (lf 9003056068993060733092) (lf 91269531746326) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408175)) (node (node (lf 14563942553) (lf 8486511174787770613804) (lf 14563942553) (lf 14563942553)) (node (lf 5436416069) (lf 1044959917515800588) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 118757993938976) (lf 2056395) (lf 2056395)) (lf 3506539)) (node (node (lf 88859811084653856798556166) (lf 125356405981238) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 15235334214) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 114362497499206) (lf 2023669) (lf 2023669)) (lf 1080959577006932014))) (node (node (node (lf 188423) (lf 138547525812300) (lf 188423) (lf 188423)) (node (lf 131404458746023) (lf 1117019159478976566) (lf 131404458746023) (lf 131404458746023)) (node (lf 68725987057741) (lf 96766553096206) (lf 68725987057741) (lf 68725987057741)) (lf 210015244697710)) (node (node (lf 3288473615) (lf 1144050653854679160) (lf 3288473615) (lf 3288473615)) (node (lf 1126004372998078618) (lf 9150593984532266614870) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66527500755045) (lf 114359276273686) (lf 66527500755045) (lf 66527500755045)) (lf 3195197)) (node (node (lf 14765211788) (lf 9372080991117006307372) (lf 14765211788) (lf 14765211788)) (node (lf 1663051) (lf 2056212) (lf 1663051) (lf 1663051)) (node (lf 16980517101) (lf 999895885439959078) (lf 16980517101) (lf 16980517101)) (lf 3473785)) (node (node (lf 11342766245) (lf 125356405981260) (lf 11342766245) (lf 11342766245)) (node (lf 1098999269854691524) (lf 2056414) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007157) (lf 127558113624156) (lf 2007157) (lf 2007157)) (lf 125356406268004))) (node (node (node (lf 1187975) (lf 1026943867054456837) (lf 1187975) (lf 1187975)) (node (lf 11879702701) (lf 8265105217603160948794) (lf 11879702701) (lf 11879702701)) (node (lf 1585320401323098144) (lf 720658405899026452) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3383707)) (node (node (lf 14027071633) (lf 1116991675178090540) (lf 14027071633) (lf 14027071633)) (node (lf 1450145) (lf 9298185957018279116896) (lf 1450145) (lf 1450145)) (node (lf 132506789388489) (lf 882809990904578074) (lf 132506789388489) (lf 132506789388489)) (lf 3408215)) (node (node (lf 1843361) (lf 8264979110216524578862) (lf 1843361) (lf 1843361)) (node (lf 14027382927) (lf 1022424878290599968) (lf 14027382927) (lf 14027382927)) (node (lf 16175194287) (lf 122057602334768) (lf 16175194287) (lf 16175194287)) (lf 3539327)) (node (node (lf 11745468587) (lf 1144037462735044704) (lf 11745468587) (lf 11745468587)) (node (lf 135804250415303) (lf 7969714092754625363980) (lf 135804250415303) (lf 135804250415303)) (lf 8121147495) (lf 117656670355510)))) (node (node (node (node (lf 548875) (lf 963872583899070522) (lf 548875) (lf 548875)) (node (lf 97318390292621) (lf 1080966172666970166) (lf 97318390292621) (lf 97318390292621)) (node (lf 12691792317210438467608) (lf 114358605185036) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 13872496543863466164312)) (node (node (lf 11476770955) (lf 1080989263820882020) (lf 11476770955) (lf 11476770955)) (node (lf 12550824099) (lf 9372026955618059157562) (lf 12550824099) (lf 12550824099)) (node (lf 1859747) (lf 15570108436) (lf 1859747) (lf 1859747)) (lf 3490079)) (node (node (lf 117657945956486) (lf 1008900880974053420) (lf 117657945956486) (lf 117657945956486)) (node (lf 13490512067) (lf 9372081023002843512934) (lf 13490512067) (lf 13490512067)) (node (lf 13355938164704931299370) (lf 10737909792) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3375461)) (node (node (lf 125905692598437) (lf 8855464071760653877294) (lf 125905692598437) (lf 125905692598437)) (node (lf 62128917192777) (lf 15235153968) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919390896) (lf 13289111622) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 95666437537838))) (node (node (node (lf 1335443) (lf 117656804573260) (lf 1335443) (lf 1335443)) (node (lf 61026049777679) (lf 1135024762163740726) (lf 61026049777679) (lf 61026049777679)) (node (lf 136904298930329) (lf 855771899660337166) (lf 136904298930329) (lf 136904298930329)) (lf 1711436585126035516)) (node (node (lf 774698310208405636) (lf 1117024657909678192) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2039961) (lf 1080989262411497548) (lf 2039961) (lf 2039961)) (node (lf 108203214782563847118798918) (lf 96767089967126) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244337)) (node (node (lf 483355) (lf 9371954890327439704108) (lf 483355) (lf 483355)) (node (lf 7047094345) (lf 1022401787338113038) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 127554087092256) (lf 1941613) (lf 1941613)) (lf 3441009)) (node (node (lf 783718705347707014) (lf 139650057355318) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 679955) (lf 1044959922079203408) (lf 679955) (lf 679955)) (node (lf 2007219) (lf 127556637229126) (lf 2007219) (lf 2007219)) (lf 1135002772535476270))) (node (node (node (lf 1237127) (lf 1008923973335646294) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651726) (lf 1144046255204073526) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 2072797) (lf 122058542530574) (lf 2072797) (lf 2072797)) (lf 1148555360443678910)) (node (node (lf 5435957261) (lf 783720896786710572) (lf 5435957261) (lf 5435957261)) (node (lf 68723570860077) (lf 9150611998930776129622) (lf 68723570860077) (lf 68723570860077)) (node (lf 62129454227529) (lf 120956346138646) (lf 62129454227529) (lf 62129454227529)) (lf 3350935)) (node (node (lf 2214780943) (lf 963869287981432878) (lf 2214780943) (lf 2214780943)) (node (lf 1663115) (lf 138003608682518) (lf 1663115) (lf 1663115)) (node (lf 16980484269) (lf 882809991709884454) (lf 16980484269) (lf 16980484269)) (lf 3391869)) (node (node (lf 11879653541) (lf 138550545711180) (lf 11879653541) (lf 11879653541)) (node (lf 134155184259268) (lf 7674485122781442850828) (lf 134155184259268) (lf 134155184259268)) (lf 16980582645) (lf 136351522422789))) (node (node (node (lf 1187973) (lf 1035951068523839584) (lf 1187973) (lf 1187973)) (node (lf 16174686383) (lf 9150548933142830039098) (lf 16174686383) (lf 16174686383)) (node (lf 123710025179345) (lf 10066509844) (lf 123710025179345) (lf 123710025179345)) (lf 3260681)) (node (node (lf 1543675923) (lf 94563100704812) (lf 1543675923) (lf 1543675923)) (node (lf 14161600707) (lf 9298194964217533874272) (lf 14161600707) (lf 14161600707)) (node (lf 136905372803241) (lf 1044939577490210842) (lf 136905372803241) (lf 136905372803241)) (lf 3211609)) (node (node (lf 2617548835) (lf 9150422825756193669166) (lf 2617548835) (lf 2617548835)) (node (lf 14966939847) (lf 16845635616) (lf 14966939847) (lf 14966939847)) (node (lf 2089199) (lf 108863462883376) (lf 2089199) (lf 2089199)) (lf 837764097616855084)) (node (node (lf 11745452195) (lf 1135032462503542884) (lf 11745452195) (lf 11745452195)) (node (lf 118211661586583) (lf 6125057699778824273932) (lf 118211661586583) (lf 118211661586583)) (lf 8523800663) (lf 125353251864630)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080966174076698682) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 117653516156982) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564384969) (lf 127552744914956) (lf 14564384969) (lf 14564384969)) (lf 16712130777)) (node (node (lf 13624270987) (lf 1135032459349426276) (lf 13624270987) (lf 13624270987)) (node (lf 16443154597) (lf 1008923970718318668) (lf 16443154597) (lf 16443154597)) (node (lf 107598678076773038304280612) (lf 855771900197208086) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244321)) (node (node (lf 5972893719) (lf 1135001672419475500) (lf 5972893719) (lf 5972893719)) (node (lf 127008023044291) (lf 9372081032898448162936) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941707) (lf 122058542678048) (lf 1941707) (lf 1941707)) (lf 3359079)) (node (node (lf 8412490009117514285188) (lf 9150666020136072118318) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15101206729) (lf 15235530942) (lf 15101206729) (lf 15101206729)) (node (lf 958547) (lf 1818814) (lf 958547) (lf 958547)) (lf 963865986695086126))) (node (node (node (lf 106501) (lf 125353386082380) (lf 106501) (lf 106501)) (node (lf 11142328842320922066958) (lf 1135030259721961526) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 190221686292506) (lf 8560009904213916385294) (lf 190221686292506) (lf 190221686292506)) (lf 139105000128732)) (node (node (lf 9961448974183116652550) (lf 1135039056419192944) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1414163272303001626) (lf 1080990361923141708) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 135805189808295) (lf 936853186164686870) (lf 135805189808295) (lf 135805189808295)) (lf 3424567)) (node (node (lf 10805797005) (lf 9298185928430976794668) (lf 10805797005) (lf 10805797005)) (node (lf 14564270279) (lf 15234875406) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 91270471270436) (lf 7584194605) (lf 7584194605)) (lf 3391859)) (node (node (lf 1035923583015338118) (lf 1026922981702271034) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430134467) (lf 124809469689944) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 120960238452816) (lf 2023603) (lf 2023603)) (lf 12080685110))) (node (node (node (lf 204817) (lf 1080981567239487574) (lf 204817) (lf 204817)) (node (lf 62125695688749) (lf 963872580610654266) (lf 62125695688749) (lf 62125695688749)) (node (lf 17114587351) (lf 108861181181966) (lf 17114587351) (lf 17114587351)) (lf 3162371)) (node (node (lf 9731956877) (lf 8855220876281263800364) (lf 9731956877) (lf 9731956877)) (node (lf 12819325103) (lf 9298239994716249522262) (lf 12819325103) (lf 12819325103)) (node (lf 108807751456828358694338600) (lf 855771900465643546) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162439)) (node (node (lf 1318945) (lf 1135006073821823022) (lf 1318945) (lf 1318945)) (node (lf 51132727140365) (lf 1022405086678351898) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523751535) (lf 108862791794726) (lf 8523751535) (lf 8523751535)) (lf 3506557)) (node (node (lf 15637815465) (lf 1117010367412633686) (lf 15637815465) (lf 15637815465)) (node (lf 12618104419557713788998) (lf 6051207673089068548108) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 16980549861) (lf 138550545784956))) (node (node (node (lf 1253521) (lf 1117015860944044037) (lf 1253521) (lf 1253521)) (node (lf 11879686289) (lf 8855446063959214129210) (lf 11879686289) (lf 11879686289)) (node (lf 123709622460577) (lf 11140382740) (lf 123709622460577) (lf 123709622460577)) (lf 3244301)) (node (node (lf 14161207443) (lf 1035922479140749356) (lf 14161207443) (lf 14161207443)) (node (lf 97926681079912863791333380) (lf 9298276029010826690656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9150634525732254580904) (lf 120956614574106) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359067)) (node (node (lf 11476983971) (lf 1008901980485681198) (lf 11476983971) (lf 11476983971)) (node (lf 16040845455) (lf 15235055652) (lf 16040845455) (lf 16040845455)) (node (lf 62129856913457) (lf 1044957171152650288) (lf 62129856913457) (lf 62129856913457)) (lf 1008900883591462956)) (node (node (lf 1417261) (lf 1135033562015170662) (lf 1417261) (lf 1417261)) (node (lf 9076798002144061571270) (lf 999889286625263628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7986667575) (lf 131950455947318))))) (node (node (node (node (node (lf 155653) (lf 139646903238710) (lf 155653) (lf 155653)) (node (lf 33538393350181) (lf 1135043457619820664) (lf 33538393350181) (lf 33538393350181)) (node (lf 9076798001593970114710) (lf 96766418878476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114783959)) (node (node (lf 1646761) (lf 1135030260460388448) (lf 1646761) (lf 1646761)) (node (lf 8855234388183685070992) (lf 9371972912422530613306) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1013431976446263456) (lf 13153894420) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3178773)) (node (node (lf 151734014066692) (lf 837764093791649836) (lf 151734014066692) (lf 151734014066692)) (node (lf 15369576645) (lf 9372026978707803340900) (lf 15369576645) (lf 15369576645)) (node (lf 892971) (lf 91270202834976) (lf 892971) (lf 892971)) (lf 3539291)) (node (node (lf 88255274378863047984037892) (lf 8855401021365870575662) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1071978771065127054) (lf 1022435873809694758) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13577312604388730732592) (lf 13288128572) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 1135001672419213317))) (node (node (node (lf 1138823) (lf 1135009369000722439) (lf 1138823) (lf 1138823)) (node (lf 1062944631225090188) (lf 138546787221558) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136903762043033) (lf 7305586271203111387150) (lf 136903762043033) (lf 136903762043033)) (lf 2072827)) (node (node (lf 42334217707533) (lf 1080990363466727526) (lf 42334217707533) (lf 42334217707533)) (node (lf 11437512780695877238806) (lf 1135024762163740748) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 128108474179749) (lf 90170020102166) (lf 128108474179749) (lf 128108474179749)) (lf 3227943)) (node (node (lf 1253527) (lf 9150548925446248644652) (lf 1253527) (lf 1253527)) (node (lf 5436416071) (lf 1022431474018287628) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 8560181050895361425440) (lf 1958059) (lf 1958059)) (lf 3359083)) (node (node (lf 30239724216359) (lf 102266661453878) (lf 30239724216359) (lf 30239724216359)) (node (lf 132506252353737) (lf 16845930564) (lf 132506252353737) (lf 132506252353737)) (node (lf 811059) (lf 14899773508) (lf 811059) (lf 811059)) (lf 1026916381612605486))) (node (node (node (lf 1351813) (lf 136348368306252) (lf 1351813) (lf 1351813)) (node (lf 96218744414351) (lf 1135032458745249846) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510321741) (lf 855780695753490446) (lf 6510321741) (lf 6510321741)) (lf 210015244697710)) (node (node (lf 1187857) (lf 1135043454465704056) (lf 1187857) (lf 1187857)) (node (lf 105015911276699) (lf 1135043453861691468) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076870067985174806694) (lf 999906879482658838) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473723)) (node (node (lf 120957017735308) (lf 9372026947921477763116) (lf 120957017735308) (lf 120957017735308)) (node (lf 14564335817) (lf 124809065988116) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 12752027684) (lf 8389500973) (lf 8389500973)) (lf 3408249)) (node (node (lf 3288670245) (lf 1144016572014116922) (lf 3288670245) (lf 3288670245)) (node (lf 14832836805) (lf 15235514460) (lf 14832836805) (lf 14832836805)) (node (lf 1859763) (lf 14899937368) (lf 1859763) (lf 1859763)) (lf 117659824857174))) (node (node (node (lf 598057) (lf 1135024762902249558) (lf 598057) (lf 598057)) (node (lf 91882494582086001678942224) (lf 1116994970222952506) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332555735073) (lf 1044957168870948878) (lf 53332555735073) (lf 53332555735073)) (lf 3449251)) (node (node (lf 11879456909) (lf 1008905284121002028) (lf 11879456909) (lf 11879456909)) (node (lf 1564849) (lf 8486529217773582450784) (lf 1564849) (lf 1564849)) (node (lf 132506789404841) (lf 999895884634652698) (lf 132506789404841) (lf 132506789404841)) (lf 3490125)) (node (node (lf 15100813465) (lf 1135002771930923054) (lf 15100813465) (lf 15100813465)) (node (lf 14027415695) (lf 16845586458) (lf 14027415695) (lf 14027415695)) (node (lf 16175194343) (lf 14899527718) (lf 16175194343) (lf 16175194343)) (lf 3441023)) (node (node (lf 3959808043) (lf 1080987067951743072) (lf 3959808043) (lf 3959808043)) (node (lf 122610110881991) (lf 855768600991186956) (lf 122610110881991) (lf 122610110881991)) (lf 2007221) (lf 102263507337270)))) (node (node (node (node (lf 548871) (lf 963872580610506757) (lf 548871) (lf 548871)) (node (lf 33538124849165) (lf 1008908577555300406) (lf 33538124849165) (lf 33538124849165)) (node (lf 53332287348761) (lf 107761535320076) (lf 53332287348761) (lf 53332287348761)) (lf 13872496543863466164312)) (node (node (lf 1812045835) (lf 1144037459715145824) (lf 1812045835) (lf 1812045835)) (node (lf 12550840499) (lf 9371981919621785370682) (lf 12550840499) (lf 12550840499)) (node (lf 1876195) (lf 14764703764) (lf 1876195) (lf 1876195)) (lf 3293461)) (node (node (lf 5838921751) (lf 9150422824656682041388) (lf 5838921751) (lf 5838921751)) (node (lf 12027736542807803314182) (lf 9298240003512342544486) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 811083) (lf 104464342548512) (lf 811083) (lf 811083)) (lf 3473761)) (node (node (lf 125905692565667) (lf 9150593962542034059310) (lf 125905692565667) (lf 125905692565667)) (node (lf 62128917192781) (lf 122057602654256) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919587536) (lf 14764703804) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 1144008872278605868))) (node (node (node (lf 1204363) (lf 1144016568389681159) (lf 1204363) (lf 1204363)) (node (lf 26941189316623) (lf 1035945568885194806) (lf 26941189316623) (lf 26941189316623)) (node (lf 16711885001) (lf 855768601125404686) (lf 16711885001) (lf 16711885001)) (lf 68727329235005)) (node (node (lf 9731940491) (lf 1135033558995271782) (lf 9731940491) (lf 9731940491)) (node (lf 16711590057) (lf 1117015860944044108) (lf 16711590057) (lf 16711590057)) (node (lf 9003074083391570215076) (lf 855780696290361366) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440943)) (node (node (lf 1777817) (lf 8855446056262632734764) (lf 1777817) (lf 1777817)) (node (lf 5973286981) (lf 15234859020) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 120957017227296) (lf 2056363) (lf 2056363)) (lf 3285391)) (node (node (lf 96218610196643) (lf 131953475846198) (lf 96218610196643) (lf 96218610196643)) (node (lf 712787) (lf 16845946950) (lf 712787) (lf 712787)) (node (lf 2056437) (lf 118760544075846) (lf 2056437) (lf 2056437)) (lf 1080959577141149742))) (node (node (node (lf 319495) (lf 139646903238732) (lf 319495) (lf 319495)) (node (lf 7010555477762724118670) (lf 1135033558256894006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16980386013) (lf 9529950222) (lf 16980386013) (lf 16980386013)) (lf 140204310257855)) (node (node (lf 5435957263) (lf 1144052852743716988) (lf 5435957263) (lf 5435957263)) (node (lf 1126004372998013082) (lf 9298167937122211463254) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66528037642343) (lf 999917874599100438) (lf 66528037642343) (lf 66528037642343)) (lf 3244349)) (node (node (lf 14765260940) (lf 98967723884590) (lf 14765260940) (lf 14765260940)) (node (lf 630859) (lf 1022401787874983958) (lf 630859) (lf 630859)) (node (lf 16175177901) (lf 96768163708966) (lf 16175177901) (lf 16175177901)) (lf 3187075)) (node (node (lf 11879653543) (lf 126455917625420) (lf 11879653543) (lf 11879653543)) (node (lf 120960776290500) (lf 15571116136) (lf 120960776290500) (lf 120960776290500)) (node (lf 8389599349) (lf 15571075176) (lf 8389599349) (lf 8389599349)) (lf 126455917879398))) (node (node (node (lf 1253511) (lf 1026943869269082208) (lf 1253511) (lf 1253511)) (node (lf 132503030849709) (lf 8412679170193105797178) (lf 132503030849709) (lf 132503030849709)) (node (lf 1585320401323032608) (lf 104463671148564) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3178761)) (node (node (lf 14027202705) (lf 1135006073687605292) (lf 14027202705) (lf 14027202705)) (node (lf 12752126112) (lf 9371972933313251541088) (lf 12752126112) (lf 12752126112)) (node (lf 132506789388457) (lf 936853186433122330) (lf 132506789388457) (lf 132506789388457)) (lf 3424599)) (node (node (lf 15100813465) (lf 8412553062806469427246) (lf 15100813465) (lf 15100813465)) (node (lf 16040845521) (lf 1022431475360464928) (lf 16040845521) (lf 16040845521)) (node (lf 17114718439) (lf 11811651632) (lf 17114718439) (lf 17114718439)) (lf 783720902088310828)) (node (node (lf 11611234467) (lf 1035953270701211748) (lf 11611234467) (lf 11611234467)) (node (lf 119311441649815) (lf 999887087601975308) (lf 119311441649815) (lf 119311441649815)) (lf 8121147479) (lf 117656804573238)))) (node (node (node (node (lf 286739) (lf 1008908580038639674) (lf 286739) (lf 286739)) (node (lf 95119232770189) (lf 1116994970222805046) (lf 95119232770189) (lf 95119232770189)) (node (lf 12691900403601495359512) (lf 118756651761676) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1693419988264484952)) (node (node (lf 13624254603) (lf 1117018060839911524) (lf 13624254603) (lf 13624254603)) (node (lf 12550824083) (lf 9298276008120105762874) (lf 12550824083) (lf 12550824083)) (node (lf 1876069) (lf 5903651740395191353366) (lf 1876069) (lf 1876069)) (lf 3522847)) (node (node (lf 117657878806662) (lf 1026915279751970860) (lf 117657878806662) (lf 117657878806662)) (node (lf 14430052551) (lf 9298276037806919712880) (lf 14430052551) (lf 14430052551)) (node (lf 1958125) (lf 882809991307231264) (lf 1958125) (lf 1958125)) (lf 3391845)) (node (node (lf 125906229469349) (lf 9298185929530488422446) (lf 125906229469349) (lf 125906229469349)) (node (lf 12396644407632368042000) (lf 16845766704) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1085498367650955440) (lf 13960200272) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 837765197128482862))) (node (node (node (lf 1597587) (lf 123154228576332) (lf 1597587) (lf 1597587)) (node (lf 11142328842871013457958) (lf 1026943867054456886) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 9150593986187843141784) (lf 7674566188674247294990) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 14020088509751603462204)) (node (node (lf 1171471) (lf 1117024657037197319) (lf 1171471) (lf 1171471)) (node (lf 136351522816152) (lf 1117018059967332428) (lf 136351522816152) (lf 136351522816152)) (node (lf 108203214782563847118798886) (lf 936831191234347030) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260721)) (node (node (lf 12550627475) (lf 8486529189186280128556) (lf 12550627475) (lf 12550627475)) (node (lf 7047159881) (lf 1022405085873045518) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 747687702123823140) (lf 7584194661) (lf 7584194661)) (lf 3457393)) (node (node (lf 8486285992611741450374) (lf 102266661601338) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1761491) (lf 13959454800) (lf 1761491) (lf 1761491)) (node (lf 2056439) (lf 8560262142076933308496) (lf 2056439) (lf 2056439)) (lf 1135002772669693998))) (node (node (node (lf 1368199) (lf 1026938371710943318) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715618958) (lf 1135043453861691446) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101321431) (lf 1044939576684904462) (lf 15101321431) (lf 15101321431)) (lf 1148555360443547838)) (node (node (lf 3288604689) (lf 6862972516317008347180) (lf 3288604689) (lf 3288604689)) (node (lf 173726931304492) (lf 8855473100950141190230) (lf 173726931304492) (lf 173726931304492)) (node (lf 62129454227497) (lf 1044957169407819798) (lf 62129454227497) (lf 62129454227497)) (lf 3547567)) (node (node (lf 1812127759) (lf 1008905284255219758) (lf 1812127759) (lf 1812127759)) (node (lf 42336231399437) (lf 1044959918186889238) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063399366828) (lf 990896382766972966) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3416479)) (node (node (lf 1384613) (lf 139650057355340) (lf 1384613) (lf 1384613)) (node (lf 134155184308420) (lf 78074720927756) (lf 134155184308420) (lf 134155184308420)) (lf 16712114405) (lf 136351522529400))) (node (node (node (lf 1253509) (lf 1035951068658057312) (lf 1253509) (lf 1253509)) (node (lf 132503030849681) (lf 9298122885732774887482) (lf 132503030849681) (lf 132503030849681)) (node (lf 123710025179297) (lf 972865486348091412) (lf 123710025179297) (lf 123710025179297)) (lf 3293449)) (node (node (lf 1812111379) (lf 963864884029079596) (lf 1812111379) (lf 1812111379)) (node (lf 8338874188302428700867) (lf 9150666047623862812768) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9150666052579048063176) (lf 12751945754) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227993)) (node (node (lf 11208532131) (lf 9297996778346138517550) (lf 11208532131) (lf 11208532131)) (node (lf 14966939791) (lf 1022408385884373028) (lf 14966939791) (lf 14966939791)) (node (lf 17114718383) (lf 114361021104176) (lf 17114718383) (lf 17114718383)) (lf 94566926090284)) (node (node (lf 12550791339) (lf 1144039661758300260) (lf 12550791339) (lf 12550791339)) (node (lf 122609976533143) (lf 855774098549407756) (lf 122609976533143) (lf 122609976533143)) (lf 8523800631) (lf 126452763508790)))) (node (node (node (node (lf 1138821) (lf 1080966174210916410) (lf 1138821) (lf 1138821)) (node (lf 792728653582860428) (lf 123151745384502) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16711885015) (lf 104463134261262) (lf 16711885015) (lf 16711885015)) (lf 16712114409)) (node (node (lf 11476885643) (lf 1135032459483644004) (lf 11476885643) (lf 11476885643)) (node (lf 134152566751396) (lf 1026938369496236108) (lf 134152566751396) (lf 134152566751396)) (node (lf 107598678076771388835266596) (lf 7969714098252183502870) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277089)) (node (node (lf 2214797333) (lf 1144008871808434220) (lf 2214797333) (lf 2214797333)) (node (lf 15503909063) (lf 1022395190134030348) (lf 15503909063) (lf 15503909063)) (node (lf 1941675) (lf 12751994912) (lf 1941675) (lf 1941675)) (lf 3408231)) (node (node (lf 8412526037914533249156) (lf 9298239972726016966702) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16174948553) (lf 1556579) (lf 16174948553) (lf 16174948553)) (node (lf 958515) (lf 15570813032) (lf 958515) (lf 958515)) (lf 963865986829303854))) (node (node (node (lf 172037) (lf 126452763508812) (lf 172037) (lf 172037)) (node (lf 97318524510351) (lf 1144037459110920246) (lf 97318524510351) (lf 97318524510351)) (node (lf 190221686226970) (lf 87970459942926) (lf 190221686226970) (lf 190221686226970)) (lf 139105000063196)) (node (node (lf 96216999387275) (lf 1135039055815114759) (lf 96216999387275) (lf 96216999387275)) (node (lf 1414163272302936090) (lf 1144040757645852748) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 9076870068535266394310) (lf 990896381693231126) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473719)) (node (node (lf 14832378011) (lf 9371972904725949218860) (lf 14832378011) (lf 14832378011)) (node (lf 15638012103) (lf 16845488142) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 999895885305741348) (lf 8389501029) (lf 8389501029)) (lf 3424627)) (node (node (lf 1384489) (lf 1035930180957028410) (lf 1384489) (lf 1384489)) (node (lf 14430134419) (lf 1044959922616074328) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 14899871824) (lf 2056419) (lf 2056419)) (lf 12080701494))) (node (node (node (lf 335889) (lf 1080981567373705302) (lf 335889) (lf 335889)) (node (lf 62125695688721) (lf 1008908577555447866) (lf 62125695688721) (lf 62125695688721)) (node (lf 139653010940118) (lf 8117504219226196017166) (lf 139653010940118) (lf 139653010940118)) (lf 3227907)) (node (node (lf 10805715087) (lf 9297942734051098345516) (lf 10805715087) (lf 10805715087)) (node (lf 17114325179) (lf 9372026971011221946454) (lf 17114325179) (lf 17114325179)) (node (lf 132506789404901) (lf 999887088541499418) (lf 132506789404901) (lf 132506789404901)) (lf 3293511)) (node (node (lf 6509830169) (lf 1144013273076580398) (lf 6509830169) (lf 6509830169)) (node (lf 100344827939109294114947140) (lf 1022431474957811738) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584210991) (lf 8117504232420335550502) (lf 7584210991) (lf 7584210991)) (lf 3539325)) (node (node (lf 1908905) (lf 1135024765922148438) (lf 1908905) (lf 1908905)) (node (lf 12618104419557713788950) (lf 855766401967898636) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2072821) (lf 138550545711111))) (node (node (node (lf 1384593) (lf 1117015861816655968) (lf 1384593) (lf 1384593)) (node (lf 16174686381) (lf 9150593969139103825978) (lf 16174686381) (lf 16174686381)) (node (lf 1013431976714764496) (lf 11811553300) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3260685)) (node (node (lf 12013756563) (lf 1080958476085542956) (lf 12013756563) (lf 12013756563)) (node (lf 11953940559313576148996) (lf 9372063005305799114848) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9150666052579047833768) (lf 14899429402) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391835)) (node (node (lf 12013854883) (lf 1026916379263598638) (lf 12013854883) (lf 12013854883)) (node (lf 1071978771065159878) (lf 16845668388) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 62129454063665) (lf 14899609648) (lf 62129454063665) (lf 62129454063665)) (lf 1026915281966759980)) (node (node (lf 26941055131685) (lf 1144040761269928038) (lf 26941055131685) (lf 26941055131685)) (node (lf 8191327264458147414166) (lf 90169349013516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114800375) (lf 136348368306230))))) (node (node (node (node (node (lf 90119) (lf 139647037456438) (lf 90119) (lf 90119)) (node (lf 26941055082509) (lf 1144050656874578040) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777753) (lf 122055186415628) (lf 1777753) (lf 1777753)) (lf 16577781975)) (node (node (lf 7379454317793767374980) (lf 1144037459110920197) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1466419) (lf 8855473085556978401338) (lf 1466419) (lf 1466419)) (node (lf 1013430876934635680) (lf 972886377069330452) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3195157)) (node (node (lf 151734215417860) (lf 7896044227642150830124) (lf 151734215417860) (lf 151734215417860)) (node (lf 1026930679425286276) (lf 9372063007504822370404) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909411) (lf 7674638256163890004000) (lf 909411) (lf 909411)) (lf 3318163)) (node (node (lf 10773348921001831055364) (lf 9150548926545760272430) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1071978770662473870) (lf 1044959919260631078) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192074449) (lf 13959299132) (lf 132507192074449) (lf 132507192074449)) (lf 1135001673023848492))) (node (node (node (lf 1204359) (lf 1135009369739460666) (lf 1204359) (lf 1204359)) (node (lf 1062946280693858444) (lf 139646433067062) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101272265) (lf 999881590177972238) (lf 15101272265) (lf 15101272265)) (lf 2089211)) (node (node (lf 9887652990688889487364) (lf 1117019160351539302) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1482921) (lf 1144031961552699468) (lf 1482921) (lf 1482921)) (node (lf 9003074085041039229124) (lf 7305658333195195957270) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457325)) (node (node (lf 14563877015) (lf 9298122878036193493036) (lf 14563877015) (lf 14563877015)) (node (lf 5973286983) (lf 1022435872064864268) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 108862389141536) (lf 1859787) (lf 1859787)) (lf 3391851)) (node (node (lf 30239724199971) (lf 12080218166) (lf 30239724199971) (lf 30239724199971)) (node (lf 132506252353681) (lf 1022435875957178438) (lf 132506252353681) (lf 132506252353681)) (node (lf 679987) (lf 127556503011396) (lf 679987) (lf 679987)) (lf 1035923580733145134))) (node (node (node (lf 1613957) (lf 136348502523980) (lf 1613957) (lf 1613957)) (node (lf 105015105904783) (lf 1144039658134208566) (lf 105015105904783) (lf 105015105904783)) (node (lf 8389402717) (lf 7674638246268285353998) (lf 8389402717) (lf 8389402717)) (lf 25636626550)) (node (node (lf 1140973581) (lf 1135043454599921784) (lf 1140973581) (lf 1140973581)) (node (lf 105015911211163) (lf 1144050653250650188) (lf 105015911211163) (lf 105015911211163)) (node (lf 1908841) (lf 107762206408726) (lf 1908841) (lf 1908841)) (lf 3506491)) (node (node (lf 14765260954) (lf 9298276000423524368428) (lf 14765260954) (lf 14765260954)) (node (lf 15638077641) (lf 127558583386132) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 114360215797796) (lf 7315497005) (lf 7315497005)) (lf 3424633)) (node (node (lf 7046766629) (lf 117659824472140) (lf 7046766629) (lf 7046766629)) (node (lf 16443482329) (lf 1818723) (lf 16443482329) (lf 16443482329)) (node (lf 1728691) (lf 127557845188696) (lf 1728691) (lf 1728691)) (lf 123157382996064))) (node (node (node (lf 79791760605869320014184452) (lf 1144031962022789206) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11216124826914795094032) (lf 1135009369000869946) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332287299617) (lf 14899331086) (lf 53332287299617) (lf 53332287299617)) (lf 3482023)) (node (node (lf 14026940557) (lf 1026919682630516780) (lf 14026940557) (lf 14026940557)) (node (lf 1564833) (lf 8855464099248444571744) (lf 1564833) (lf 1564833)) (node (lf 136904835915977) (lf 96767358402586) (lf 136904835915977) (lf 136904835915977)) (lf 3244369)) (node (node (lf 1319057) (lf 837765193303277614) (lf 1319057) (lf 1319057)) (node (lf 14966988999) (lf 1022407286104293408) (lf 14966988999) (lf 14966988999)) (node (lf 17114734831) (lf 127554489745446) (lf 17114734831) (lf 17114734831)) (lf 3473791)) (node (node (lf 3959775267) (lf 1117015864970772576) (lf 3959775267) (lf 3959775267)) (node (lf 135804653084887) (lf 855771899526119436) (lf 135804653084887) (lf 135804653084887)) (lf 2023543) (lf 8926101558)))) (node (node (node (node (lf 155659) (lf 963872583764852794) (lf 155659) (lf 155659)) (node (lf 90673421184014633310388236) (lf 1026922976333217846) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 66526963769417) (lf 108861046964236) (lf 66526963769417) (lf 66526963769417)) (lf 1693419988264583272)) (node (node (lf 9597722763) (lf 1035953267547095140) (lf 9597722763) (lf 9597722763)) (node (lf 12148170915) (lf 9150666026733141884986) (lf 12148170915) (lf 12148170915)) (node (lf 1892579) (lf 127558247841812) (lf 1892579) (lf 1892579)) (lf 3326229)) (node (node (lf 83573018345606) (lf 9297996777246626889772) (lf 83573018345606) (lf 83573018345606)) (node (lf 98531217821732469624815622) (lf 9372026979807314968678) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811051) (lf 972865486348320800) (lf 811051) (lf 811051)) (lf 3490145)) (node (node (lf 125906229436579) (lf 9298167915131978907694) (lf 125906229436579) (lf 125906229436579)) (node (lf 53331750395921) (lf 124809469362224) (lf 53331750395921) (lf 53331750395921)) (node (lf 1085498367919587504) (lf 1818684) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1144008871808172039))) (node (node (node (lf 1335435) (lf 1144016568994218042) (lf 1335435) (lf 1335435)) (node (lf 61026184060967) (lf 1080981565829988406) (lf 61026184060967) (lf 61026184060967)) (node (lf 16711884953) (lf 84671925010446) (lf 16711884953) (lf 16711884953)) (lf 1711436585663037532)) (node (node (lf 11610988683) (lf 1144040758250029158) (lf 11610988683) (lf 11610988683)) (node (lf 16711590041) (lf 1135030259721961548) (lf 16711590041) (lf 16711590041)) (node (lf 1892455) (lf 8117360108436166410262) (lf 1892455) (lf 1892455)) (lf 3457327)) (node (node (lf 1269787) (lf 9150593961442522431532) (lf 1269787) (lf 1269787)) (node (lf 7047028805) (lf 16845471756) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 1044957170078908448) (lf 1663147) (lf 1663147)) (lf 3375473)) (node (node (lf 127004935774371) (lf 136351522422838) (lf 127004935774371) (lf 127004935774371)) (node (lf 5839151171) (lf 1022435876628267088) (lf 5839151171) (lf 5839151171)) (node (lf 2007267) (lf 120959567364166) (lf 2007267) (lf 2007267)) (lf 1116988374025961518))) (node (node (node (lf 581639) (lf 139647037456460) (lf 581639) (lf 581639)) (node (lf 8781505959783715651750) (lf 1117024657037197366) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1843421) (lf 936853185627815950) (lf 1843421) (lf 1843421)) (lf 140203773386943)) (node (node (lf 2214731789) (lf 1144052852877934716) (lf 2214731789) (lf 2214731789)) (node (lf 1126002723126591642) (lf 9371954913417183887446) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 62129454243881) (lf 8560262110191096102934) (lf 62129454243881) (lf 62129454243881)) (lf 3277117)) (node (node (lf 2214813719) (lf 837768498414829614) (lf 2214813719) (lf 2214813719)) (node (lf 614467) (lf 1022405086409916438) (lf 614467) (lf 614467)) (node (lf 16980484325) (lf 104464745201702) (lf 16980484325) (lf 16980484325)) (lf 3219847)) (node (node (lf 1384615) (lf 131953475846220) (lf 1384615) (lf 1384615)) (node (lf 134155184308434) (lf 16846225512) (lf 134155184308434) (lf 134155184308434)) (lf 8121131109) (lf 126455917895782))) (node (node (node (lf 1384583) (lf 1026943869403299936) (lf 1384583) (lf 1384583)) (node (lf 11879702697) (lf 8486466146488078221370) (lf 11879702697) (lf 11879702697)) (node (lf 1585320401054597152) (lf 972859988789870612) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211529)) (node (node (lf 7674638256168252850316) (lf 1144013272942362668) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4765294659) (lf 8855473106447699329120) (lf 4765294659) (lf 4765294659)) (node (lf 136904835899593) (lf 990896381961666586) (lf 136904835899593) (lf 136904835899593)) (lf 3490135)) (node (node (lf 15100813457) (lf 8486340039101441851438) (lf 15100813457) (lf 15100813457)) (node (lf 14966988943) (lf 1044959918857977888) (lf 14966988943) (lf 14966988943)) (node (lf 1958119) (lf 12752126000) (lf 1958119) (lf 1958119)) (lf 98967590314028)) (node (node (lf 12550774955) (lf 1080989266974998628) (lf 12550774955) (lf 12550774955)) (node (lf 135804250415255) (lf 8560009903114404757516) (lf 135804250415255) (lf 135804250415255)) (lf 8121147447) (lf 123154228576310)))) (node (node (node (node (lf 548883) (lf 1026922978548154426) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 1135009369000722486) (lf 97318390243469) (lf 97318390243469)) (node (lf 12691900407449987383320) (lf 120955675049996) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 136905775456473)) (node (node (lf 10403045515) (lf 1117018060974129252) (lf 10403045515) (lf 10403045515)) (node (lf 837768498751226002) (lf 9372062984415078187066) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 57731139018789) (lf 855768601662275606) (lf 57731139018789) (lf 57731139018789)) (lf 3178785)) (node (node (lf 1677910037) (lf 1080958476085723180) (lf 1677910037) (lf 1677910037)) (node (lf 14430036163) (lf 9372063014101892137072) (lf 14430036163) (lf 14430036163)) (node (lf 1941731) (lf 936853186835775520) (lf 1941731) (lf 1941731)) (lf 3424613)) (node (node (lf 125906229502117) (lf 8855473078959908634670) (lf 125906229502117) (lf 125906229502117)) (node (lf 12396716465226405969936) (lf 1859644) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1085497268139327664) (lf 14497071192) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 95666437718062))) (node (node (node (lf 1597603) (lf 123154362794060) (lf 1597603) (lf 1597603)) (node (lf 91277957880799342247591950) (lf 1080987063388209206) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6241804315) (lf 7969714093854136991758) (lf 6241804315) (lf 6241804315)) (lf 1139548161054703836)) (node (node (lf 3154255887) (lf 1117024658043895920) (lf 3154255887) (lf 3154255887)) (node (lf 1531963) (lf 1135032458745249868) (lf 1531963) (lf 1531963)) (node (lf 108203214782563297027211302) (lf 10066821142) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309873)) (node (node (lf 12550627467) (lf 8855464070661142249516) (lf 12550627467) (lf 12550627467)) (node (lf 13490512069) (lf 1022413881966198798) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 855775199671664676) (lf 8389533805) (lf 8389533805)) (lf 3482023)) (node (node (lf 1035920284480454790) (lf 963872586918969402) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1728707) (lf 15235416144) (lf 1728707) (lf 1728707)) (node (lf 2023651) (lf 118761215164496) (lf 2023651) (lf 2023651)) (lf 1144009971790233646))) (node (node (node (lf 1630343) (lf 1026938371845161046) (lf 1630343) (lf 1630343)) (node (lf 8781505959233624260750) (lf 1144050653250650166) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 140202833862871) (lf 12751847438) (lf 140202833862871) (lf 140202833862871)) (lf 1148555359906676926)) (node (node (lf 5436088337) (lf 7895990184446622285868) (lf 5436088337) (lf 5436088337)) (node (lf 1423205656064114732) (lf 9298194958719975735382) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 66528037642313) (lf 14899396630) (lf 66528037642313) (lf 66528037642313)) (lf 3260741)) (node (node (lf 157232310468630) (lf 1080962878293278766) (lf 157232310468630) (lf 157232310468630)) (node (lf 51132727140421) (lf 15234940950) (lf 51132727140421) (lf 51132727140421)) (node (lf 1957999) (lf 12752044070) (lf 1957999) (lf 1957999)) (lf 3441021)) (node (node (lf 15637749925) (lf 1008923976355545174) (lf 15637749925) (lf 15637749925)) (node (lf 1761367) (lf 720652908340871180) (lf 1761367) (lf 1761367)) (lf 2040053) (lf 136351522545784))) (node (node (node (lf 1384581) (lf 1080987064797626464) (lf 1384581) (lf 1384581)) (node (lf 11879686313) (lf 8412724206189379584058) (lf 11879686313) (lf 11879686313)) (node (lf 123709890961617) (lf 1044923081459761172) (lf 123709890961617) (lf 123709890961617)) (lf 3326217)) (node (node (lf 10403111059) (lf 1008900880973873196) (lf 10403111059) (lf 10403111059)) (node (lf 1613893) (lf 9298240000213807661152) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063144) (lf 114359544709146) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3277145)) (node (node (lf 11476967587) (lf 9371783754641110941742) (lf 11476967587) (lf 11476967587)) (node (lf 16040845511) (lf 1022431475628900388) (lf 16040845511) (lf 16040845511)) (node (lf 1958063) (lf 118759067680816) (lf 1958063) (lf 1958063)) (lf 963864887183458348)) (node (node (lf 12550758563) (lf 1080990366486626406) (lf 12550758563) (lf 12550758563)) (node (lf 135804653068439) (lf 7231862344203410636812) (lf 135804653068439) (lf 135804653068439)) (lf 7986798679) (lf 126452897726518)))) (node (node (node (node (lf 1204357) (lf 1116994971095728186) (lf 1204357) (lf 1204357)) (node (lf 1062946280693907620) (lf 125351037075510) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 136904298930391) (lf 9529622542) (lf 136904298930391) (lf 136904298930391)) (lf 16712114393)) (node (node (lf 13624369291) (lf 1144039658604183652) (lf 13624369291) (lf 13624369291)) (node (lf 1396180759362289702) (lf 1035945568885194828) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 130307766132933) (lf 999887088273063958) (lf 130307766132933) (lf 130307766132933)) (lf 3260709)) (node (node (lf 5972893717) (lf 8265105209906579554348) (lf 5972893717) (lf 5972893717)) (node (lf 8486466154191170060422) (lf 124803965157388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958115) (lf 7305793446681575456800) (lf 1958115) (lf 1958115)) (lf 3424615)) (node (node (lf 8412526040113556504708) (lf 9372026949020989390894) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16175079633) (lf 1859774) (lf 16175079633) (lf 16175079633)) (node (lf 974931) (lf 108864805060676) (lf 974931) (lf 974931)) (lf 1008901982968873006))) (node (node (node (lf 303109) (lf 126452897726540) (lf 303109) (lf 303109)) (node (lf 97318524477583) (lf 1035953265466703926) (lf 97318524477583) (lf 97318524477583)) (node (lf 1558296054108602394) (lf 90169483231246) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 1139548161054703836)) (node (node (lf 11745239183) (lf 1135039056553410672) (lf 11745239183) (lf 11745239183)) (node (lf 11584825526706189451290) (lf 1117024657037197388) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9076870068535266394278) (lf 122058542596118) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359035)) (node (node (lf 14832328845) (lf 8855473077860397006892) (lf 14832328845) (lf 14832328845)) (node (lf 14027399365) (lf 124805710135316) (lf 14027399365) (lf 14027399365)) (node (lf 7315693645) (lf 96768029491236) (lf 7315693645) (lf 7315693645)) (lf 3506547)) (node (node (lf 2751782949) (lf 1080966177230815290) (lf 2751782949) (lf 2751782949)) (node (lf 14832836819) (lf 15235481688) (lf 14832836819) (lf 14832836819)) (node (lf 2056403) (lf 127557308317776) (lf 2056403) (lf 2056403)) (lf 102266662068282))) (node (node (node (lf 598033) (lf 1117010364258517078) (lf 598033) (lf 598033)) (node (lf 62125695672361) (lf 1026922976333365306) (lf 62125695672361) (lf 62125695672361)) (node (lf 1843297) (lf 114358739402766) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 11879456911) (lf 98967589666860) (lf 11879456911) (lf 11879456911)) (node (lf 17114325167) (lf 9298276023513268551766) (lf 17114325167) (lf 17114325167)) (node (lf 136904835916005) (lf 87971265249306) (lf 136904835916005) (lf 136904835916005)) (lf 3342663)) (node (node (lf 6509830161) (lf 95662612332590) (lf 6509830161) (lf 6509830161)) (node (lf 100344827939109294114947084) (lf 1022435873004388378) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735143) (lf 114360350015526) (lf 8523735143) (lf 8523735143)) (lf 3359103)) (node (node (lf 1400875) (lf 1144031965176905814) (lf 1400875) (lf 1400875)) (node (lf 12618104419007622332438) (lf 7674521151578461880332) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980549813) (lf 138550545801340))) (node (node (node (lf 1646737) (lf 1117015860944044039) (lf 1646737) (lf 1646737)) (node (lf 132503030833297) (lf 9298167921729048674362) (lf 132503030833297) (lf 132503030833297)) (node (lf 8302034753247350751392) (lf 12751175700) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3293453)) (node (node (lf 14161240211) (lf 1116987273641377836) (lf 14161240211) (lf 14161240211)) (node (lf 11953940561512800755716) (lf 9372081019704308629600) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9150666052578913616040) (lf 127553684439066) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3440987)) (node (node (lf 8338730055520019054755) (lf 1080959575597350958) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 999913480043151502) (lf 1022413883576811558) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13577312605488510992464) (lf 127555160834096) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1035922481221517356)) (node (node (lf 26941055131661) (lf 1117024661063794800) (lf 26941055131661) (lf 26941055131661)) (node (lf 9076798002144061571222) (lf 855775198061051916) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712130791) (lf 136348502523958))))) (node (node (node (node (node (lf 155655) (lf 102263507484730) (lf 155655) (lf 155655)) (node (lf 33538393350157) (lf 1144052855897833596) (lf 33538393350157) (lf 33538393350157)) (node (lf 53332287348809) (lf 9395732492) (lf 53332287348809) (lf 53332287348809)) (lf 1144050661371723990)) (node (node (lf 1138699) (lf 1144037459580928096) (lf 1138699) (lf 1138699)) (node (lf 3959873587) (lf 9150620990736868098106) (lf 3959873587) (lf 3959873587)) (node (lf 827491) (lf 13959299092) (lf 827491) (lf 827491)) (lf 3227925)) (node (node (lf 1237015) (lf 8264979109117012951084) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 9372081021903331885156) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 999895885037305888) (lf 909387) (lf 909387)) (lf 3375457)) (node (node (lf 95119098552483) (lf 9298122879135705120814) (lf 95119098552483) (lf 95119098552483)) (node (lf 1712209) (lf 16845684774) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 14496235580) (lf 132507057856721) (lf 132507057856721)) (lf 1135001672419213319))) (node (node (node (lf 1335431) (lf 1144016568389681157) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 1008923970718318646) (lf 1433647) (lf 1433647)) (node (lf 16711950553) (lf 82472901722126) (lf 16711950553) (lf 16711950553)) (lf 2056379)) (node (node (lf 9887797105876965343236) (lf 1117019160485757030) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1482905) (lf 1026943867054456908) (lf 1482905) (lf 1482905)) (node (lf 9003074085041039229092) (lf 999890386807996438) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359023)) (node (node (lf 1319065) (lf 8412724198492798189612) (lf 1319065) (lf 1319065)) (node (lf 7047028807) (lf 124809469067276) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 114359947362336) (lf 1859755) (lf 1859755)) (lf 3457387)) (node (node (lf 56628540203047) (lf 123157382692918) (lf 56628540203047) (lf 56628540203047)) (node (lf 1080987069898621072) (lf 1044959921408114758) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13651122103079349665842) (lf 8117504250012521594950) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1035923580867362862))) (node (node (node (lf 122887) (lf 138547391594572) (lf 122887) (lf 122887)) (node (lf 105015105872015) (lf 1080990361923141686) (lf 105015105872015) (lf 105015105872015)) (node (lf 8389369933) (lf 999895883829346318) (lf 8389369933) (lf 8389369933)) (lf 25636626542)) (node (node (lf 2214731791) (lf 1144050653720461432) (lf 2214731791) (lf 2214731791)) (node (lf 1126004372998078634) (lf 1144052852273938508) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 62129454243941) (lf 108861718052886) (lf 62129454243941) (lf 62129454243941)) (lf 3522875)) (node (node (lf 120957017735308) (lf 9372062976718496792620) (lf 120957017735308) (lf 120957017735308)) (node (lf 15638143177) (lf 1859604) (lf 15638143177) (lf 15638143177)) (node (lf 16175177957) (lf 127554355527716) (lf 16175177957) (lf 16175177957)) (lf 3449251)) (node (node (lf 7046832169) (lf 123157382692940) (lf 7046832169) (lf 7046832169)) (node (lf 16443449541) (lf 1859806) (lf 16443449541) (lf 16443449541)) (node (lf 9224480056518695862450) (lf 14899970140) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 125356406251620))) (node (node (node (lf 1106053) (lf 1144031962157006934) (lf 1106053) (lf 1106053)) (node (lf 11216124826914660876304) (lf 1144016568389828666) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1585320401323098192) (lf 127552879132686) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3514795)) (node (node (lf 11879587985) (lf 1080962878159061036) (lf 11879587985) (lf 11879587985)) (node (lf 12819243169) (lf 9150612004428334268512) (lf 12819243169) (lf 12819243169)) (node (lf 136905372803301) (lf 10335256602) (lf 136905372803301) (lf 136905372803301)) (lf 3260753)) (node (node (lf 15100813457) (lf 7896044228741662457902) (lf 15100813457) (lf 15100813457)) (node (lf 16040730823) (lf 1022413883174158368) (lf 16040730823) (lf 16040730823)) (node (lf 1974511) (lf 104465416290352) (lf 1974511) (lf 1974511)) (lf 3506559)) (node (node (lf 3959775243) (lf 1135030263480287328) (lf 3959775243) (lf 3959775243)) (node (lf 122610110881943) (lf 7674566187574735667212) (lf 122610110881943) (lf 122610110881943)) (lf 8523817079) (lf 9060319286)))) (node (node (node (node (lf 286731) (lf 963872580610506759) (lf 286731) (lf 286731)) (node (lf 97318390292645) (lf 1035930175722176566) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526963769369) (lf 8560226075896518934540) (lf 66526963769369) (lf 66526963769369)) (lf 1693419988264583256)) (node (node (lf 10403029131) (lf 1035953267681312868) (lf 10403029131) (lf 10403029131)) (node (lf 12148170899) (lf 9298239979323086733370) (lf 12148170899) (lf 12148170899)) (node (lf 1859779) (lf 1818644) (lf 1859779) (lf 1859779)) (lf 3408159)) (node (node (lf 963853893275631750) (lf 963864884029259820) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12027736550504451858438) (lf 9298276032309361573990) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 614443) (lf 1044923081459990560) (lf 614443) (lf 614443)) (lf 3514795)) (node (node (lf 99517413531813) (lf 9371954891426951331886) (lf 99517413531813) (lf 99517413531813)) (node (lf 62127843418129) (lf 1044959919931719728) (lf 62127843418129) (lf 62127843418129)) (node (lf 8892402629997261095088) (lf 15570108476) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 98967724531758))) (node (node (node (lf 1597579) (lf 117656670355532) (lf 1597579) (lf 1597579)) (node (lf 25841409253391) (lf 1117010363385823286) (lf 25841409253391) (lf 25841409253391)) (node (lf 136904298930377) (lf 6493974567954688507918) (lf 136904298930377) (lf 136904298930377)) (lf 1711436585663037500)) (node (node (lf 11611021453) (lf 1117024657037197317) (lf 11611021453) (lf 11611021453)) (node (lf 2039977) (lf 1144037459110920268) (lf 2039977) (lf 2039977)) (node (lf 57731273252903) (lf 999895884366217238) (lf 57731273252903) (lf 57731273252903)) (lf 3211569)) (node (node (lf 221195) (lf 9298167914032467279916) (lf 221195) (lf 221195)) (node (lf 5973352521) (lf 1022399588314824718) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 14899478560) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408241)) (node (node (lf 127005338427555) (lf 138550545711158) (lf 127005338427555) (lf 127005338427555)) (node (lf 680003) (lf 124809469624400) (lf 680003) (lf 680003)) (node (lf 2007251) (lf 14899789894) (lf 2007251) (lf 2007251)) (lf 1116988374160179246))) (node (node (node (lf 1171591) (lf 1008923973201428566) (lf 1171591) (lf 1171591)) (node (lf 8781442908838841073806) (lf 1135039055815114806) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16980386013) (lf 990896381156360206) (lf 16980386013) (lf 16980386013)) (lf 1148555360443678942)) (node (node (lf 3288473613) (lf 810743601981407276) (lf 3288473613) (lf 3288473613)) (node (lf 9224227823600260169882) (lf 8855464093750886432854) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66528037642341) (lf 118757322850326) (lf 66528037642341) (lf 66528037642341)) (lf 3309885)) (node (node (lf 2214813711) (lf 98967724064814) (lf 2214813711) (lf 2214813711)) (node (lf 1663171) (lf 1022435872735952918) (lf 1663171) (lf 1663171)) (node (lf 15906676909) (lf 11140562982) (lf 15906676909) (lf 15906676909)) (lf 3375485)) (node (node (lf 15637749927) (lf 136351522422860) (lf 15637749927) (lf 15637749927)) (node (lf 134154915823812) (lf 5903597691702104670220) (lf 134154915823812) (lf 134154915823812)) (lf 8389566565) (lf 131953476018288))) (node (node (node (lf 1646727) (lf 1035951066443415557) (lf 1646727) (lf 1646727)) (node (lf 11879702673) (lf 8855401027962940342330) (lf 11879702673) (lf 11879702673)) (node (lf 123710025212121) (lf 122055857192980) (lf 123710025212121) (lf 123710025212121)) (lf 3227913)) (node (node (lf 1204243) (lf 837764092583657516) (lf 1204243) (lf 1204243)) (node (lf 13356277955) (lf 9150621011627589025888) (lf 13356277955) (lf 13356277955)) (node (lf 136905372803273) (lf 122058542628890) (lf 136905372803273) (lf 136905372803273)) (lf 3178841)) (node (node (lf 1335331) (lf 8855274920576303972398) (lf 1335331) (lf 1335331)) (node (lf 16040730767) (lf 15235022880) (lf 16040730767) (lf 16040730767)) (node (lf 16040911023) (lf 107763951239216) (lf 16040911023) (lf 16040911023)) (lf 94566925910060)) (node (node (lf 11611234443) (lf 1117018063994028132) (lf 11611234443) (lf 11611234443)) (node (lf 122609976631447) (lf 87970325725196) (lf 122609976631447) (lf 122609976631447)) (lf 8523800679) (lf 123154362794038)))) (node (node (node (node (lf 548899) (lf 1026922978682372154) (lf 548899) (lf 548899)) (node (lf 130304007577741) (lf 1144016568389681206) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101272279) (lf 14899314700) (lf 15101272279) (lf 15101272279)) (lf 16712130793)) (node (node (lf 11476787339) (lf 1135032458745249797) (lf 11476787339) (lf 11476787339)) (node (lf 12148170917) (lf 9372080998813587701818) (lf 12148170917) (lf 12148170917)) (node (lf 107598678076773038304280644) (lf 84672461881366) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211553)) (node (node (lf 2214797335) (lf 1116987273641558060) (lf 2214797335) (lf 2214797335)) (node (lf 15503777987) (lf 9372081028500401651824) (lf 15503777987) (lf 15503777987)) (node (lf 2056429) (lf 990896382364319776) (lf 2056429) (lf 2056429)) (lf 3457381)) (node (node (lf 6641602578041397330052) (lf 9298194936729743179822) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12396716473473078722576) (lf 2056252) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 974965) (lf 14765506652) (lf 974965) (lf 974965)) (lf 95666571935790))) (node (node (node (lf 7158066364012550996100) (lf 125353251864652) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328842871013457934) (lf 1117015860944044086) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 190221686292554) (lf 999887087736193038) (lf 190221686292554) (lf 190221686292554)) (lf 139105000128748)) (node (node (lf 3154239499) (lf 1135039055815114757) (lf 3154239499) (lf 3154239499)) (node (lf 1414163272303001642) (lf 1144039658134208588) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 128108608413863) (lf 882809990636142614) (lf 128108608413863) (lf 128108608413863)) (lf 3408183)) (node (node (lf 102264984453258) (lf 9150611975841031946284) (lf 102264984453258) (lf 102264984453258)) (node (lf 14027399367) (lf 1022431474152505358) (lf 14027399367) (lf 14027399367)) (node (lf 7584194637) (lf 8560036937906308562980) (lf 7584194637) (lf 7584194637)) (lf 3359091)) (node (node (lf 1035923583082487942) (lf 1008908583192756282) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1728659) (lf 16846028880) (lf 1728659) (lf 1728659)) (node (lf 2023635) (lf 8560280156475442823248) (lf 2023635) (lf 2023635)) (lf 1144009971924451374))) (node (node (node (lf 204807) (lf 1035945571099918422) (lf 204807) (lf 204807)) (node (lf 1450033) (lf 1144052852273938486) (lf 1450033) (lf 1450033)) (node (lf 17114603743) (lf 107761669537806) (lf 17114603743) (lf 17114603743)) (lf 9408965512754617893054)) (node (node (lf 5436219409) (lf 8412499018511429255212) (lf 5436219409) (lf 5436219409)) (node (lf 173731159187500) (lf 9150666042126304673878) (lf 173731159187500) (lf 173731159187500)) (node (lf 66528037642281) (lf 127553416003606) (lf 66528037642281) (lf 66528037642281)) (lf 3342661)) (node (node (lf 157231907782670) (lf 1116991675312308270) (lf 157231907782670) (lf 157231907782670)) (node (lf 44535388872717) (lf 16845553686) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 107763280150566) (lf 7584211047) (lf 7584211047)) (lf 3473789)) (node (node (lf 1450153) (lf 1080981570393604182) (lf 1450153) (lf 1450153)) (node (lf 48934106488855) (lf 738667307118788620) (lf 48934106488855) (lf 48934106488855)) (lf 16712114357) (lf 138550545711109))) (node (node (node (lf 1646725) (lf 1080987064931844192) (lf 1646725) (lf 1646725)) (node (lf 132503030833321) (lf 8486511182484352008250) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709890961569) (lf 10737680404) (lf 123709890961569) (lf 123709890961569)) (lf 3195149)) (node (node (lf 12013723795) (lf 1026915279751790636) (lf 12013723795) (lf 12013723795)) (node (lf 11953832472922519257092) (lf 9372026976508780085344) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8855486620552901755048) (lf 118757591285786) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342681)) (node (node (lf 12013838499) (lf 963865983540887598) (lf 12013838499) (lf 12013838499)) (node (lf 14966907023) (lf 1044959919126413348) (lf 14966907023) (lf 14966907023)) (node (lf 1974385) (lf 120958090969136) (lf 1974385) (lf 1974385)) (lf 1008900883457245228)) (node (node (lf 12550758539) (lf 1117019163505655910) (lf 12550758539) (lf 12550758539)) (node (lf 135804116066455) (lf 7305649320498383061004) (lf 135804116066455) (lf 135804116066455)) (lf 7986798647) (lf 131950321729590)))) (node (node (node (node (lf 1335429) (lf 1135009369000722437) (lf 1335429) (lf 1335429)) (node (lf 8707655931444491223180) (lf 131948912148534) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709622509721) (lf 5903633721598635327502) (lf 123709622509721) (lf 123709622509721)) (lf 16712016089)) (node (node (lf 7453250302387237781643) (lf 1144039658738401380) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1396180759362289686) (lf 1080981565829988428) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 130307766132901) (lf 8560009908611962896406) (lf 130307766132901) (lf 130307766132901)) (lf 3309861)) (node (node (lf 5972959257) (lf 8412679162496524402732) (lf 5972959257) (lf 5972959257)) (node (lf 1646665) (lf 1022405085738827788) (lf 1646665) (lf 1646665)) (node (lf 2056431) (lf 8560172043696106668064) (lf 2056431) (lf 2056431)) (lf 3457383)) (node (node (lf 8412526040113757855876) (lf 9298276001523035996206) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15101206673) (lf 2056382) (lf 15101206673) (lf 15101206673)) (node (lf 974899) (lf 114362363281476) (lf 974899) (lf 974899)) (lf 1008901983103090734))) (node (node (node (lf 565253) (lf 131950321729612) (lf 565253) (lf 565253)) (node (lf 105015240155279) (lf 1080989262411497526) (lf 105015240155279) (lf 105015240155279)) (node (lf 190221015138330) (lf 999890386271125518) (lf 190221015138330) (lf 190221015138330)) (lf 2089087)) (node (node (lf 11745222795) (lf 1144046255673950320) (lf 11745222795) (lf 11745222795)) (node (lf 1414162721943142426) (lf 1135039055815114828) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8781695141208057757862) (lf 1044939577221775382) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391803)) (node (node (lf 14832377997) (lf 9150666019036560490540) (lf 14832377997) (lf 14832377997)) (node (lf 14564270277) (lf 124807857881108) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 122056797028388) (lf 7315693613) (lf 7315693613)) (lf 3252619)) (node (node (lf 3288670247) (lf 1116994974249844794) (lf 3288670247) (lf 3288670247)) (node (lf 14564352197) (lf 16846094424) (lf 14564352197) (lf 14564352197)) (node (lf 2056371) (lf 8560280160873489334360) (lf 2056371) (lf 2056371)) (lf 12080685132))) (node (node (node (lf 335897) (lf 1117010364392734806) (lf 335897) (lf 335897)) (node (lf 62125695672337) (lf 1035930175722324026) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332555800657) (lf 118756785979406) (lf 53332555800657) (lf 53332555800657)) (lf 3293443)) (node (node (lf 14026940559) (lf 98967589847084) (lf 14026940559) (lf 14026940559)) (node (lf 140200551866543) (lf 9372062999808240975958) (lf 140200551866543) (lf 140200551866543)) (node (lf 136905372803303) (lf 91269800181786) (lf 136905372803303) (lf 136905372803303)) (lf 3375437)) (node (node (lf 1297089471455625232) (lf 1008901980485500974) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 100344827939107644646129676) (lf 1044959918455324698) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927727) (lf 118758396592166) (lf 7449927727) (lf 7449927727)) (lf 3383707)) (node (node (lf 3154485291) (lf 1026943872423198816) (lf 3154485291) (lf 3154485291)) (node (lf 122610110882003) (lf 999881590043754508) (lf 122610110882003) (lf 122610110882003)) (lf 2007269) (lf 139650057412734))) (node (node (node (lf 1384601) (lf 1117015861950873696) (lf 1384601) (lf 1384601)) (node (lf 16174686377) (lf 9371954898024021098554) (lf 16174686377) (lf 16174686377)) (node (lf 1013431976714764448) (lf 491540) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326221)) (node (node (lf 945853788618670227) (lf 1135001672419295276) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 13490495683) (lf 9150621013826612281444) (lf 13490495683) (lf 13490495683)) (node (lf 909421) (lf 90170691190816) (lf 909421) (lf 909421)) (lf 3473755)) (node (node (lf 1351717) (lf 1135002771931103278) (lf 1351717) (lf 1351717)) (node (lf 1071971074081079438) (lf 1022425978204897318) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 13577312605488510992432) (lf 1556540) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1080958477495304236)) (node (node (lf 24741897609229) (lf 1135039059573309552) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076770979996205891734) (lf 7231871351402665394188) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16712130775) (lf 138547391594550))))))
set_option maxRecDepth 524288 in
private def p28223 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x273a742c0f502253a0e2ed83cc88030ed41db803687f710042db83fa9d03158470e4e7f8ace14ba73ec7470ec539ee1a8834f006d39e60608e7780f201ec1594e758c5a0924739c5ef0aba190a25ac489096939c6246856d063618142614e55891a12440d947238cd21c8c28846a98a2208cc39287530d511c063338700835b10a404241ab8ea61bea05fc0bf1c8e05cc3e981c9032e06ac0d681ed0faa06c43138351069e00dc1498e0f85b20b1a388ce0f0df507ee3b086610e4a14e428881df12ae1bec3ae86690e5a1c44313857f03f6126416c85991ca9397673887628e3b167432046e1891e124401b46a78eae18f639a86e0846b399c32040bf846a02fc4fb848d03561a9c0f681f311d218f438e85e50be212ec18d89d88e3b068472e463d92ae09642ac81a1098a18f2353c5590c4e0b1c4d685f3050a068432187630cc61ae414e42359cce08d2332cdcf0e5918f629c8e690afe1a9c3af872c846b02fc4fb823513de1c744e78533090e189c73687650cca1ab43b086610e4a12342ac81ab03420d2c28881dd0a5e396c50185510c7a23a2737c3ab02160f7272dc34b1cad1c7611a89ef0a6639b41a48519139e1c7472b8a028e3b176c31386368c7b39a472d42358c4e39b43ae86690e5a02fc4fb8559046a0d2428c89cf0a6e1c74262857d071627942ef8e571406112c31e4e578ec2198437d875d0cd21d3c223862d0b3210da38ec48d1cad08d673687630cc61bac35c81a1046a0c1c18d89d9135a042c15185a507b902fe2ac81a1091217bc73687630cc61c7425980bf098e122c4f74e6d8ab2190a05fc0bf0bde12242ac81a1096612d426284c7060e27bc72b8235835606b447485390ab2190c3ae87650cd2199439686ad046a396e16c89569caf146472d40bf8bde12b42ac81ab03421f543e98e6d0b8617146e9817b0526395c0e581f304a202fc01b8e6f0cc61d8c3214e6f869e122438e84b3096a131c18389ef06020bca736c5ef0c4e06841638e5d8ab207740f681f311d2255c12c8e4c9caf05ec0dc4e55887e04b41674235835606840d688e903be09642c08235070e02cc1bf41ad8916153c72041ab8356280c0d68541139d0926728875c835b15c45028e670aaa068432187630cc61ae40d68285053a26b20d6c5130a3a147c2918e5d039e07240d58a03035a15542b88a051cce190c3ae86690e9e18bc0e5821d11d20b444df87650cca1ab40d082c70492255c7348e56835b17242e784a713dd06ae0d587d50ada15d40dc41ab9cae39740d58957135a06b44fb85f70392073c72a89ef090e15540d08e6d1cde12cc355c6ab1ce31d1c38e4e6f9cba15542918513034239a468f88e89cd3077c12c82329cbb39a472e4e6d898a131c72a89ee9cd7148c28f82c69baf375c2884e69844e1f542b681b69ccf17cc4d64e4d8c9239341194e658a221bfc39a87269cc70a1c15b4e6183c6397e14382be9cbb15d44ab4e5b8bbe129a72cc5711409395628e85131ca9395e2b389fc89eb112c27a4e558bb2129a36fc43706ba1be43af86de9ca71be4728c75f0e9d393e39a86ac9c9b1ab439a87649c9706c42b781b49c931cac3384e47808607240b9819a9c8b1a143a686969c870a2c16343df87be0f942e34d2382e6066268fc1cb0392087268ecd1d1a460c8468f4d1d864e0cb468e4e418c4e07b42974e3f82560d1c71e40018022000417b4d01837e071c6804e3980a638e271ec053039a021271dc74d0d5d38e60da8035063938de02a833b010938d6698857b1a4d38ce24686250c02171a718c2e505d235b2715c0531c5538b60e48e2c9c5f0b946aa4e2d80a605cc0da4e2b836a007c04246d98e961b6235fc6250bf63892347c2bf02ae1afc3a9868e9c53389c21d82b90df2166c334874f0c65389e35e86c50cd2199c3a78701087210ec2cc85010c6538962b982dd0ca1388e311854d0bb218da710c623089e174431c4e1f855e0ac40424e1d8be6192270dc73b0e8e1b0270cc42708fd385e3af86bc9c2b0a1c2f982bf1c2737bc3214e119c0a119a707c6610ec1379e3138de69c1b0a2c14d4e0b891612926e6c12d028924f649e8dcc9c13114431c4e07867e1882700c4511c0138166e787069c07042c0aa4e018ba237fe31186389bfb1914323859f0a1237ee09882be9bf31d8433086fb087537de32286470b2e13fc3174def8ec22a163a986be932b114431e493d927a2a146f78b0b0c4627d414585dd1bee146c4ca82c69bef37bc5858b0d8c4618da49ec131161a179c322893d0ec2198437d8de3157124f658685e70c8a1d8433086bf1bde2c2c31184410bb618f42a8893d03c20afc1438a469bdf37bc2248ab89bdf2c342f38def1beb1d3c6f9c6690eba19126f8c627058d37be2e5862d0a822ae26f6c34109f537ae37c86fb0cd219843a787611bd318b427f86409bcf07b41654995932a2ae26f2c13103c610e42d282be932b2c342f386450ec2198437d8443069610ec0988a8505b22c342f386450ec2198437d834b087604c45428627025a26546f0893d03da0b3414589f49bc70d2c21d4de18c8a1d8433086fb069615146ef85a1086d377e2b08ddd83be376e3218dd98a221d846ebc7530e4937562e585410c5d374e14881b49ba304c415d4dcf8ebe1d726e6c9f505522c2227ac5db0c7913ce279808309e9) (ReplayFast.packedGroup 6 0x1f2c2b081a71a662ffc39a87570c5d2ffe0ef848700820114356871f046612cc102849517fd3c062e7853b0c5d1d763af875d0c913bde2468ef69dff09ec0f6821e9dfb17ec7704efb898a095c2c646a58e6a1a9277cc4270795175e02185d71c193bde26f85fd177d3bd62b3839d0b213bce2b1858c9ca30eac21c46bd8c5e394435e4ef18082007400d813702810f861f085c69ddf078c15b4eed84f60892775c0431c193ba6020804304d607a410f4ee785521f62764c4b31d920ada772c5230b211cee3a383a90e75386e70d85a69dc706f45c24ed99db20192770c5650ca13b7e2b3839d0b153b1e2b3858c977f158c25e4b878bfe107431048e58ad209c42c647c98916174c27384a48e2f110c33345ab8e6a1c5a073c0e7008a1f242de85ab0c3e0f3a38ac427079d19be2ae84b08a571cfc337806481cf23943e484f10a3e14ac2c88ec70aee187c07346f38e2a1d1c3aa40e7976e039c5b880d50c122efc197811f08ca0e5c372873f0de610525abc123010910c6218808481cf049c073452b8f9223941d0861f0b1214ac70f46718ce20192295cbbf172616f42d9852b0a3e0144027805300aa2d5c59d8b87049e2eac1ff822b07ae1e6a76ec6f10d0b1d343424e3b888e2aba33bc6771c76099a76dc065014a3b665bd866c9daf1a640af4ed5888e111441a4ed3824a0432768c31d07093b3e1d280848d731d1c35c4ecd8e8e1cee39d85a69d9717bc2ae83ff060e192472e84b09d9327bc3614ec78a52147c3e64b7b8e9a19da073c0e701091f36027805506fd1f263e488e50a3e16342c587cd008601145e68b7b092a2e8a761c2d10ed91f3607585b303ae3b0c2dd851f010a38f402a84bd05521f345e68b87095e2eaa3e4c8e50b76147c2d582b10f92139c2c6858b094a129c0eb80eb008a021401381d7055209ec0cb47c991ca147c3e481d709e21632472c5b30a3e16ac277858b068618823e4c2b10a56189c5cb82a913721f244f887c705a2021475888e51d8b02bc1104ec38b6616ac09586209d830e842c84ebf90d621b40424e49950a1ada338c67102021cac34446f580ca392437a4ebd913a227c0424eb781be021275ac12b01093ac6140827f01093a8e1358e9b8ad209421e9c2bb0d8e10fa1e5c3cb0b5e0f4a74cc287026237ec21c86c78d8e1b4c38149958c4a18042b58650889f17e422744f58c4613d237cc6230bb62652043c6f9137e021c502851b0a2e144c16d8e959d621942375c7470dd51be637c8a030a2e3822745c12b03ae399e07580848e3b1b4c36346f9939e111c38e874f0ebe1be43924e5984d20932707c26904a12f1635d89ef8e6a1c7a474c31b09751af63ae86bd0c861f562cf82b68e73385c3a747258696199a38ec5310c5a18c42e782d113de153c4744669875610da333c1310875198e383846a8cc31d4c3844087810e1bec33087610cb9021e3318087140604b40fd80871d36280a227c10b054507ee744871c817f15d42974087889e255c31381f31c1e021c31385b11329021e227895703e6021c31385130a2a14c42a485510a9a273c4fe88e913de156405f834b0cc607ec1638255049a16e412b89ad1c3a0ddc3ae84c30cd227dc39684c70afd07ee0968487017e1564227895703e60b0c4d68e1d0ec207ec33084c5098e1bec74a4663889e3a7c4ab46378a9218da31cc3410109113e2b086471d46113c2b086470ec2198439286270c7614c42a8854d139e23a44f7834b03be121c288444f889e1144501444f8ac23a8432342359c920192043c6631cb2198c2aa82350c72371c0438cfb086a2f143318523089e280c31387610cc21ce46c682cd0c560a1473385a682ab075427d40878cc615c45028639026604b43318555010e08d43b386670d2226b43ea8d9902aa042c4ec841705ca11fa0aaccd502aa04340ac842908fd198e33182d91b31198e6cc8eb5140a3adc31c80871d1626b43b185f30cc61bac74c816908fe101475d841713b13aee1d583da9d33041c08589d9082e3a6275bc639010e3adc4ec81691d73105c23f4eb7940a255c2b085e50c921d8c33186eb0c72021c1d589ad02160f6c202816908fd3ad6313864f1d4e3ad44ec89570faa18044fb89ad0216069c66a8d63022600c40dc4eb58c4e0b7c32a4eb38ab23a4a758c5b9058d18e62268086889f021c22786389d5f15a42c847278e4e1442756c5650c9d18e631385db0c713aae2b4824c9d53042c66a4ea78c06193a745c2db1d162812752c6610ea13a8e5018ea1939e395e1a585411cad3a7e31381f305b20b2a74ec1f30a5d3a4e7448e930e393a6e22389ce9cfb39f43754e9987660ff274bc5b10b8a0f3274ac43f13ee0eac25e860513b13a4e37c86410cd2165c3a7862c9d231d7c37c471d887610e4283871c9d170b644ab8e8113593a1e384846a810f021c73cc6271c13176c704465d9d1a26b2043c9e514063a1c6cc8e8b010e19746cc47d18aca195232ec2e51a5d021e4f282b50faa1f440ae8e9305b60b6450289571d2233ec6c688e9029e0b4c63286cd1cf2197404380ad0cf6029460b4e938c4e33bc165814f03e607dc73c8c509d2326b42f98de1139d3a3e0858cbc9d1b17cc322470d8cce1c32745c12d14060b6c50282d912ae15843238e898eba1d8433486610e9e1bec21d84390a0216643164e878892)) (q (ReplayFast.packedGroup 6 0x13ea4d5c2a913553d96128825303e206d27b1c6eb0df93d8635a866c9ebf3d4c21d4f5d883613dc3104f5b8cda1ad41324f599e4e39ca7abca511e1e39ca7aaccc107ae36527a9ce530c653d460f98df09e9f28b45268f351e9b38245274f4b8bbe382a7a4ce731e4a3c9e7938f0f149d3cae7928f2b143d3d1e79a8a4c9e8b38847394f438bf6193a7a0c26f04da021279fca1f1e7b110c1a586689e77110c7684f3985ba3cde2b986549e6b3c8c50f4f3388923cc62a0862c9e5f180c7124f2d9c46293a795ca4d145a3c8c794ca4f1e4f153427a4f25949a291c51f84f30992372a791c5cb1e2715042238f129e43394c3164f1f8ae23a9a78eca35149a28b421984091b853c6e0a7846a9e330f8c2194e21943e395c7108a4e9e2f112c6ff4eed8756111c768c34b086d3a562fd8e698ae2115c32742798c06116439f427584f209d40424e5b81ea0432726c66d0d6a099a1ddc3fb07f20eec086475f8812182a3a9c1e3057d1d360ec84fa8e9717ec39f437d8a420df23a3cd5f095e36aa3a2c2ef06391cfe2b8864e8e7b08bc390473786961c8239ac1e11e2d025e02780968e67122c768472b80463932252c48b09491ca63128e948e4f14d472d466f891219ba38cc54b1dd91c4e2ad8e68892f121c24b44b1891212c20c1c03d0305061601e8184830300f40c042f9807e0be217bc03f05ed0bee01f82fa814b00e405240a78072029a054c039015102e602380b88353012c0d441058076041217ec03f05f9040e01d8102820300ec080430b809a0c2a186c04d06190c260268308861f013418744b3891212ca387c7530e2519ce3af86728dcf1d7c38c46d58e561b5234ec72b0d3919ee395867a8d671cac35946d38e561b9a32dc73f0cb51a8e39f86a28d0f1cfc34346938da61a4a376c70f0dd91b8e38786e28d231c3c34847218e6a1c9a382c7350e651b5e3a387448da31b4436b46f78da21bda36ec6d10db91b3e38287208d931c1436746b58e0a1ad234fc7050d3d1a863a686c88cb31d2c32c46758e961a822d3c73d0b4d19ce39b85a68a231ca428840658cea0192336c67300c919ae33680648cbf19ac03240198cbe006232dc65b00311bee09882b90b4a0aec287859f0a1219043b087530df610fa24cc4870931126e243849a9d93152c7644d51891e3542769c0511da53bf63128efc9dc318947704bbf891a2efa073c62301cd3a8e0f48ea28fa318943e846378c4618da756c6251d593a9e3128ea69c97014c7254e098c463822742c0511d09390e3138e429a4707246914e258c4a38920d8c053036106ce02981b2836b014c0da41b980a606e218ec0550639194e31286528ca3189432846558c4a1952327c6250c9d195e3128656836f014c0db419980860662167c627059d05f6248817c85e7123c17944c3891a130a087c051021d044e02881128223014408840c1809e0302058c04101610436028810c894f122c25344a9891612a2260c48d098112fe24684be897b123425e44bb891a12ea0cbc043032d067e021819e8337010c0cd419d80860672182c04506090b2631382c88597189c16542cd8c4e0b32255c48b095518ee311863a8c6b188c31a4d35808634d23e4c5470f913ba62a58ee89cab014c72a4f1588ae28d42228f1511f6077c78b82db14213c5e1688f109e2b1114298854f147e287c2e78f13869618b472986689e2304c47138dd097f7081c1018bfa9e1f395c50f46598cb2006204cc14f1891025e0608097013214ba66fccdf1a06053c6204f0d9aca15ec6ae4f0b98ce053c67e4f09834e132c6b2409f8b8e03fc04f4f078a4e07dc0fa85c71e0b0ee41dd80369e0734446c284651b0d027e2938525013e1b8277fc14b028a023c0584efb8b5a16d43104ef9809e014c12745d38ba6139c31048e98bfe159c24684df11d13b9e02a83fa8c93157c2f786489da31244293819b043d3b2613e82c69c0f31541158d54894b174c70384a49d8315842ae89969c9b00bc1a88ed08e2b175438a4dd3886212126a8c339067e0bca218c42f086134d603680270335175e2ea842b0c410b1e2b38ec080cf039c03a80671dce175c47284df058e35441548d349aa30aa407385d71dce01143e48d510f8e01d447284df00ce0b1c2e7854311ca137c35f87bd03c21f7c3e5855d0d7935462eb8ee90ed90b1e138856903e60b641268dd3058d175e15485d68ea312242af85f71aa11c7e3be876f0ed61dc4244855f0bee069c0f18ec88d5b173c0f18bfe8cc319843a845d79dce039c2eb8d35008a1f24033801f00ea1ee40d88ef70f1e1f1c3de87cb090e078c14382b7034e17dc2af86c30e6a1ab438f856704663bec2594d51834e12ca69ac04100863bb476187bc97ff158435e4bf1808a3be22ebc5d700ce01d400f81b11dee010c0208eff008a1f245f88efd0f722ffc3b6878f0f96069c69a820b17f92ffe0338075003e06c40208043008a2ffc3ef85f30f1e1f1c3e5856103be121c0d38d511a6a2ff424a820509663536355823297ff1dac3be81a71a992fc60338075003e06c477b804300823bfc16d87df0f7217cc5ff876d0f1e1f2c2b081df034e3c0c5f882071c993c0e0ef8561040639325ffc0450f922ffc3e34d338ac217cc3aec75d0e9d2ffe03a801f00ce010c0208eff03623bdc16d87df0be614ec2e7876d0f1e) (ReplayFast.packedGroup 6 0x1a947e5caf715523f2672b8e8c9f8f192472e87508d4b090c7e3820d0be63a347df87611cae04b40988ea5157a2984116c5cb0c5a150c48a81ed059a0a2c4e6420d962a2b042f685cb0a820d2c79987570eaa1d3c35c8e910876199c21b812d152216842d28a010bc60b644ce86a505160a6c166817f05ca07740f6829d02821c844a180a1045a08327e3c2430baa106c2ff8621098a3f142f98fbf1d1a04c43b28e5714c227bc31382d91ef625f43a88ab89f8b0aa45004fc38bee069c3a88bc5978a0a727e0c28b05913efe74486449f7b178c1e74fbb8bda042c1d5840907b70f6c79e4f6383ee0b2a1edcf6307b53ee61438fb782620afc28786669f6b1404281828702620afc36386669f6707cc7214fb183c20b447314f9f82620a1c7cf4faf83d209a41104fa582263a1407b82c88ce719cc3a74fa38b421c827c6c287089d26267d189950882090c7d58f8d1f4a262455f8af516162c4c4cd834b0bee389433386030dfa2b64375810b08123aea4c4c13108821cd44c48e250c06090c679813b1d0a0bac6608269021624824c4c989133225f42e5834b1e66394c3334f998696157c3904f8d9f323e345478f8b13353e367c68a61151a25bc7128f230c0629ba7c6cf8b1f193e661138f991f1a2a3a7cccfaf14c23e645464faf844e3e367c684590ae2194439485b90b6e14b40f681f503ee0b2409d813305d6075c141807d00e201a403c80eb01ba10cc01b837f05de0f3a7d6c1a71aa93eae2fd8fa98ae219427d1c2db05ba11041218fa314f22624554813106963984363843a9f470b7416d82431f46266c7d28a8e9f470b741218fa31f4a25f41a586670e021d644aa82a913323e9e2e58f329f4b04c40f18e611d321b141d587010cce0d2c22c8a9e9f470b6c5308f991f462a327cccf231f313e8e16d82a913793e860858eba9f3f3a6421c850d0b4d3e7629682209f37042c2fc8eba9f3311645374f97850e0ae27cac12502213e4e1d58f9183c63a627c7c1cd036d3e362d485b11cd619427c5c57303e61ca27c4c07d06093e1e2f183cc9f0b0cd41824f8387660f327c0ce5308753dfe0fa8df09ef305a40a24f4780f20e9a79fc12102193c9616e86569e3b1a143354f17832a3c562a784aa9e1f1b5c3604e2383da37c2710c28b0b8d2d8e38087670c8929462f385cb0c4528b63b08ea50c59258629d85cf0c5910be0f68e4286e307d4189c1f70801090e2178e210626090c21785af0b520dc47118a2d06362582508c189043910be1b88a110626090c21783711e8e28b451ac60506360ecc4b0c41707f110be18985fd06e210bc12187f90fee109c78e437184860c4c3278a5112c20dc250fc31b06f525862ea8a4d12c238821b8ca350626090c3278a5106e229344b08a4f143e110c2288dc686e30c4c1218a350c9e29441b88a2d0be23cfc322464f8c0215ac327424384862d8c2298a2d1c42388e2e48f13143d2d8e1218b631c43176c5274b63946a0c4c12185d5149a2d8c4b08a5096c717242d4856d08b228b41d585eb0812111479286e90e863de2160c2d91ea1090e1218453145a0b047a38a119e2e293a311cdeb086e1404283875d0c590b06121845714a2114c51685f11c421912121ca35062615b424687f90fee0b04528845b063618141d984bb0986073c1b88a4d12c2293c31185c704860ffc20c8e2309f9090e0e7817b0362188c07b8e7b021a020403c84fd074e15341bf82430a5d25862f38f0f0c890dc61d983130c0a0c6c7bd841b0c4e0ffc50881230262043407a8b6285833d3422c8a2d0756265422282c11e8e116451689950c0218942b6848d0d7e258478a852f06e212ec50f84dd1e26173c51f42c18ff21fdc0ee82c1142204c439a843911f61c0c0f781eb0e3a10046fd82851c650b0616081f503ee10047194e7d9cfa0f6a6f4c7090e0e3a946e78de89efb373c21b85070c813de67bc860a9ef717f4246831b0766106c2e84f7987b2131418384ba9eef09243174f698ade12ea7a4c14d07b513960e784fc885f10bc27286209e8b0ecc1e44f35829a3302796c1c31eb53ca608683fe9e4b3a94316853b0bbe28fa523c1cf036126ae3ac862c8ba3171c1ff80f71edd0c4e79689ab148e0c4c51685d1149a3c9479a8f288ba31d2c7a243139e5a26ac2e88a471e3e0c4c7a48a509e9f06ac21b4f2d9356291c7b48f2d1ce6294478f8f4e9e5b3cb47924f69946a26ac2e88a470e960c4c5288f6914590c4e04085ff08420c4c1dd4f5785ee1b4403246358a9a176431a49ab9e9a3d5c4d58f4e9eaf291c22c8f5689db3a9437444a589da12927bac5ff084217541d985d71eb30d041e745a78e02169a795c09501813c9e75287428ba3291c4d585d11e4e3c947958f1f1eb229427b9c0f51edf048c0864f1d9c3e3dcc1cf84828ba33c9c51a85d1149a3dbc5288f1f145a3c74204812b1b85174651a8f27148e1744516874b14a23da67398f3f8ec206ac79f45d19e4e1d2c2e88a509e4f291c7b48f75149a17a422b8a511ce61d8c36b8f6d1e4e28fa7bacf69148e115c7a2cf4514a13dce0b68e1e9ee3076c27b4f699ed229447b785d108b53dbe5238e730ec61b5c2f78a4d1eda28fc796cf0f1e593db62e68f6b899218327aec1ed059917462ff8a471ce60abc7878a4f0ba2388c7ae4f69935611647a74f6783b6))) (q (q (ReplayFast.packedGroup 6 0xfdc2e3407f810201fc71c50b5839a06d2839c173032d40261d590089eff0a447bf4a478986291c25d4d698b9a41ca69fc5fb216930166028d3f040a35a2862c0db1e55430e16d87d0a1830ba42c950bf84f6163285ec48d0c0a3f761d98fdca17717c41d585949ea73bb42238f52a1733ddc3204595888a188a2c9c5950a26164a85bc121021d394e729843ca16b0b6c32850b38bd611142048f278c5a3c9c30550a986363f6c854840309863b4c0e78031036142c60918110a15f1b9c3a750ad8eae1c142be50ab80f20432854c31b0c0a0fe2853c5f10c813b5e2958ed6a14b153c11050a3870e4286262857ca13f133c305509d8ec6426e36b860aa02f07ac0f79016a133033c13080a516f61aba84bc28f053542563218509056d1cc630686d70e61424e30284baa123136c2b1858a883f107c241508f88ae193a846c3410609422e35c8107053d422638087590c61421e098810b192d42162cd85970d720a7a841c5590a6e0e2c2be508183c20ada83fc4c504ae15fa83ec173036141ee2ac85e7099e41a432143138b8a418c18982cca0df41bc3b2507989460f3a83bc1950a9e0872805d00b0ec541d61d98432a0e7133c24b470f8e1e1d0a838c5590e4e1902837c7050afd41b63328640a0d712bc6e446a58a9e1a92834c6650af9419e49e8aeca0cb0e9c06f838481f3048c30e8619021e03de07c80f70b8d418e14881f50599418619082ed020240f417b505f895e06a282ec18b20b7153c2535059824607341595057819a00e402480f10ce1415609380db0c7116162c385850a5d414e1a0902ea0a3187c81b904f8a8e13e2826c5e109550e0e17682f686fb0df41c1504b8ad6195a336c66d0d6a098a368c4651b8519fe368867ea09313ec823c07f086541161de85c6a08703ac1d3504180f210ca3a3c7471b8940fe2d485b7079940f6368868ca07704a421950398af6372a81bc61f09f540d6193852aa0671464296821ca063076c1a3861f09f90f1e1df83c70b8d40be24e8304a01b0364806502d89460c12815c0fb0b8d40a60788100a047185427e84f90c0a10cc1d28305005218e234fc17703351286250819a8d17128c27e467d8d3e1a2c33e801382020034052400f80c2017400780132045409e30f82b2a04b19e40525023814a40867fa8100a03f03cc080501d81f2044a80cd019074d406e3428100a033136c1825017851e00da80ac6431bdf37bc15b50138bc60a6c808c1d30331403e2228fbe8c73011431c500d811a02c2805c6d70c1940262f5840907b1401e2f18401079d341606480c71a0930be06a80cb185d40161978bb0a0072e945c184af17751d1619a8744a0031b5c3b1418182e206027ffc21503313ff62e78e749ff717cc1164ff98c8e38142354ff782420442618c15318613fd633d86889fe7179c3224ff18ece3a327c5c2df1f153fbe2f886449fdb03d40874feb8b3a141c21b4fe98ece1d647f3c6470c8a13fc7f2c5970c593f8e085829e9fc30bd42028fbc9ba3078c6e84fdf8bce08b27eec5e30b8d0836228820c8b3f1c0c380871d0ece167a7edc56d0c0a0c6c25d4fd9868e13f27ebc50f057d167e32386450a12167c15f4fd58ac2191a364c2d70d920062586c5dd16193f460f18dfa9f9b078c381871d1bf53f2e28186329f6b07a41104f7b819a02a2792c13105793a3e21386209cd7065414d45d18ad6130a106c441048608347358a8f050e04c42e88b170e4a10ec28785071bf637bc70e4725850e3dea2e8c20d1cd62a3c09882430ba21c9416e8f2519de180c7428e8f15b11c9654781310882266c73086c5157e1c043924e6b848608342e88e6b162e17cc22086451b321d8416c81ab13362afc1a58de1087625040968fca8cab15c432a444f834e113a6face7b0a5d08b66fa862c841b090c106822d0be611047df86450262395c530422d848608342f984411f6a3efc322812d0ec2395c752822d15793ed612185f30552191472b89cc9e0f3c1c166420d889a083250fc56d143d29e62f08e0a841b29e47da85d10882090c57b820d1b313ed653c8fc49e3f142c21b4a798ba2090c7da8fd10e96193c79c8fcd1e3e275c1d5844d14f13f462e88e6b85b6194c32a85b91cd53ed62e88fd71f693c962b98f249f9f150c3164fb5889a3ed27e6c5f70bda2c227dacf391f9e193c22082431e3e3f347da8a799faa11047ec87030e3a3f4453c81311cc23e7c2e5899894f329e42048a8c9fab11047ea8fd91f6b16641d58a6f1fa23ed438e875b0c593f66220843708720d2c0988a609f9f0b6c7e786549faf17443a54fd58dfa1c0c375871d1f423f427e9c5fd0985174622685d09f670b647d94fd194de260c0988e609ea715047a94fcf8a46390a7e6c5f70bf22b4a6f5cdeb03f5262614582cc8ba3262422082430ba22c5c2f98e8d0ec206ac5428fb9151e2afc1a5843b025a3a7c4cd8de112823f2e0f682cd051627fa7bdc7030e021c743b38dfb0a123872352c195094d17464c482431f961a944c48441048617447bd85f31d1a3efc3b08e57025a04c47528abd14c2172c6f3862d0a8624527bdc441162a172c560834b1e661d3c748843b0cce04b454882c9051628022e8c6a51312116c12185ff0766175420d8621098a3f145cf8b9b173a3a347bd85d11cae2ae41f98eca8d4b262422d84410486) (ReplayFast.packedGroup 6 0x467e0a580e31dfd2e2e29c855b03be2e2c390431980aa0c6401b46e78dce1cb28ced0a707563d3c3b047238e461cb28cdc27b2333152c2c846bb83c60a1c0d3829d0466393c35d51979a86082c6044a1183d628428cac4c50afd464e8588c26a3230a1c09883ab1c363e5a8c7c56904d6152c2c6821d098a05fc8c6c53b0b9e12627c0c34b088e3e044b0518b831205f28c4c28b1eb90d5629984cf0b561c146b483550af9461e09884471f7d461631791838e72398a8c0c54b22ff07b410e517d899e45ee80586f49a9b069c6a684c6a2f3076c27e506f8ab214cc37a84cf20dd2f160d38bc522ef13243a8517583d2152c29751738262191c32285090a0e16741e951718c5e09247464f5f8696111c7af47318e6215fa767c3a31d9d45be2fb81a7178a131e26387508943076c25050ff823643fa783c6271e0d3b2e2448eca813b14a404e4a2d8a6a28b27bbc5351eed406e08e901a83070c840c14d1f8a2a347a80cc33d2031408e19f90228dbf0d2c36f4e138be6384a53cc32914f1415e08b9056a0930d1c82447338a2a1cca8b6c2872101459e2b59166a2d7156470e514f867a453a89ec1d7227943e619690f8a1a3152c86851698236040282ac1db20a90e0e1928382a0530464814505f8382417a828c34720a140de0ed90369edb17a47b6515b824a456a894c1d52251454e0ea9152a05f0d14817474d868a1d32887c129221d442e0e9910a8d170754345502783b6409a892c1cf224906060de81809ad314cc6b450918a8e42427ffc1d11ffd34160658d04985f035c617466f8bde19ba870c0d921c141f60e4907c80ff011c03f504b8c02412a78bc5e11e2d039e28b80e69a47010c6914e139c26398a8b3c601148d37662448dd91ce5027607e809d026d28b65168e1ca28b0a3c8a24f779eee38728b2c26b1f69458e2fd8eac8e530b6c394501589fe140c80a4eb583ae3ad28b0c56f097d457e182802f016145760e88196a2b70fb408751598bbe12a2894c341225129e6068835705fa19fc05444c1810601f410a8fff005a02c217cc605098102e60cb8a790331018e031805b015219fc17c4011802202e28abc519070145562ba837ea2a7128c0cd515181e60474080406181ba3caa02ec5130a460872007c06100ba003a8a7c04501ca02148a6c0290609452e343901ea2930394058409b813a026c297514781d20e9a3a6c5890e9945161468036a28700d40cc51418a820d2c223835aa27f180c7704e218c4e388211dc23b01ba025a89ec1d3043541062a484f484a701f4820424b84a6148c125513b8ab608da89cc4890aae1c8a89bce030d261da470e4e9b84e23a6a89ac1e31c2944ce2db85af0c4140ae08a902881fb03f4815513186b2029e04480c5014d44be109852e844b0ce4042421b8436146c112512d827e0f2a803c02b004a00740189006a05b0d04816512b8db20c2283cc12921e11286813819b094241e280dd01b082544a625184f8a04f04ac8135127836a392c25d5125896e06d2891c2ed061144860cb83f10335447e0688357014d447604580a68ca7180c22c8652a2370c8c184511983b6021288bc35720c1445627385470b19444e34b815e85ef0d5417b511183aa38da887c34308f210ca81ac04d2069443600e802501093d5e0bb82948cfb006c011808485330a6414b85c680272dec0094183809a0bb47ab400f80c60814007867d0305442e14b819aa213076c27c4aa7954e111c57451078e8a15b425e51058236407a881c091012614ba880c3e721e943fe01d815f0d2e1a64342852b000e0402839c1c920e543f601d8670a1f700ec08e832f0ce143e617684af061543de22585db1bfd43d60928feca1e70ecc20150f18082038404250ef86c60dbc29750e18aea4382876c5cb0c5d08ee11d82410a5d1a2e1a0868a9dbb04740808edd082138e61f78e38a1d703d476950e9805a0302873c1bd02e206125aec3b3083617541e74b3f967a12bc59f4b5387ae2d4a5adcb5d08ca2d6a59bc0c7166d3b8e1ab80d101512dde1a1904296e72dcc7718b76a1cb047c08d8b429a3f149c24684911a3e06d2871c0d921c3023406050df8086010411150dd811602925b9c1c503822dca591c0cd01aa2c8a86bc52b0cd619e4009c68500252e3e3428104970b2ec42328bba96fb2df45c781bf17092df60e381c116f92ee619c90d6975f2ebc2328bb8a1b72d0c2328b40a0f714cc83d49f593da13244fa4aed891612448654ae3a1b62b8c2678aeca1b713242658ae496d312545b450d9868e13e286bc48d091e0f8c18e50d5977a2ed42328b6ea1a70cf418250d184ee076c2c650cf867a433607283a6a197074c0cd50c984d6163282cc7030e3a0ae237ac5590d4b179c32144b98bc21a9203fc04900fe309a1fbc6f5082103e6289851b04a101fe59d8b39009a012c62c8c4100fe12dc25c90cb07ee18841f580f887ef0fdc025905918810fc62a78e0a80ff012c620804d18b22cec59c90c9036a00c40bd90cb07e201fc08750cb809631041fb85d520b1432602581cd18810fde0258c41009a316459d8b390bc60fdc1f8817b216a013462c831b07ef048c1fb501ba0361bc21fbd0c90bc6012c620804d18b22cec59c83f6a193013462c8339066a02042f183cf218f0ecc71cc3b7021d0fde087803301ee12e418e43f187e2)) (q (ReplayFast.packedGroup 6 0x4884516844712210ae670481e50572279c14385050dea1d8454286ab15d248147e8898c857304c414385ed0b9649042828a2d088214d40f286f50ec22a143b287050b561d8c2ac8e09057e07744e388d5154e178c39d41e58262141437a8761150a06ac14382bf0a1e1e0c7eb86c9050e141437a8761150a0afc0f081e503ce143428182b90bda1d8c35c87871c123b341d883af0dea1d942d582d70d96196c6e6803f098a225a7ebc2870a0a1bd43b18761150a0afc28685ed0b963b341d592410a061b240ee86f50eca1c142ac86ab1b9a13142658fd7139248a454d4fd791aa272c7ed89c48d930a1c28286f50ec22a1415f81e10a1a1d8c2f686c90b96490476683ab11be48a44874dcd8bda45ea364c2870dea1d8454282bf0a1e06ac36487838b3210fa364c2870dea1d8454282bf03c238240f281e70a1a0ae42f687631d9a0ec41d787830d911e1e025804905451b263c386c89ad31b7418541ad8bbe0f441e683030359235625c907f20ed1aae2f685cd22f914162f686ab0b96235428292411551141646a86ab0b9617b41438169089a49044e69229028a141454f4033a3ce00cc1db88e48a0b04b428248e5879a0f44212830491ab1aac2e585ed056a490446a88e504f6152c8d48d6903d2271c41a821d044241dc0c78189015e02b420088b7026211047df4d698d5623542f685cb248204c489a897891cb1aac46a85ed0b964904910891091ab17b42e5924124420ad40b4844d11aa09ec2a591f31ad207a490a88e5043a10a415391e7079600c48a94d698c7e0ad417048d58c7e0ad4892844d02d217b414388df24520514096913511aa14161d58505235a22ee7eb843e916f178c7c383d1067e021418281610066479a355ce09050e1aac45b88bb15ea05a42268e8d0ec206ac5428dcd157e0d2c37d81311bf610fc0f381e507620ebc36446ab9c1217b414392451ad209ec2a59247131a3a340f487650ec608742d5817f23be2ba435589e6a3bf2ab424385cd09323b3426284c90756477c5784d699c1249141438d69125d491e0989134a48b18fc15a9245224b09c48925245a48a05a4704863f056a3a343b08a85248e0b848f95247850e3f4446d5245850e35a2921c44d028949062a084470459120e1ce8482a4430b44910471786961c5a91ec761150a48f239dc6d70e7548fe143923d83c237ea6ffc4431f7135a60f08dfb0e3a1da474645dd8bba37fa39dc4870b9a1cec6b4523b83c214e439052398696377a6b4cd69213e0bd420283c8a13f173484f5237867e0f42762c2751d8948d604282b3015e065410d4dcd83c2373415f512582d20e742268ef1090a1094095856705d63bd42c982e10a32146c0ed8ef9010a479c05e803122aa4494127505183b6414275cc44d1d7112662e6853d093148ce392843aa4630a9c767447b882e114c23d4b0d8aa22c32917c5db0c6d48b60f4821ca45710242335173866614aa37dd1730df548a62269228a2e71c743b49172a4530ecc20b8f86a44f1c743b486c50e020eac32085078a0e10fa282c71d0ed21b041d585051d9948962b4824ea44714b412752218bda172c85c4897807a1f5c24d84b9112d100e18d8402a43f1524472520fa33616342718ecea1730a1c80a862f241e42e290ec1e9049d486e1b9852ea4331464290858ca42f05a4175521583d246a42a585691d5e239410e8ef903aa3b3a908c27b2421484e2b184bea423152c77a51358ac244d2852c1ed214942e680a90b8a41f1d3c2848e171cc5424e2b79092a3b318148ec47398a96163215bc739056d48361688fb10e731ce431951f58ac647d27bbc5591eed383e2b98e0ea41714d43164e658912157c73252099c1a0a940cc4673890e19cc4b05207862a0bca8e5c6052395481613486aa9c27078470950d183a601748684f1f8eaa1d3c7668e911e3d3f2e5428ea51f960ada901c56911ca092c0e78f64a3eb151c8fa4a2d8ab228b2900ce2d04991aae0f490768a0b141432042398d5608e20dbc1cf036d386e0d384b28a17143c2858e1b1bf547fe1438131235947f672887118e22429a8fdc559214d3abe1388eaea3f309642bf506f84b241ba1c9c6d3072547de2a4863a971709645c551f589b616328f9c27b05d547c62a78e46a3df148c11051ed8a8e382a8f5c54b044112d62ae84b497ff0b440f0854317fd47a62998720a3cf05140a5808f026d479604d8140a3c7072c141518f83d2463a8f0c0df1e55477e7ed8acaa3bb010c14d51db863618142b68a46a3b30c6c52346578b72195a8ebc7591e613c1e3028f068d5312242af81a70d51475626d8fda8b3f04c42cf8438a3a7158432151d19b9e1bd28e7cd29199e053467b51758ad245d28e6c33b07f5427684e86449d3b18942b98e9ca3930a2c8e451cb8632291a8e4c2df1ea1471e2b584baa38b011402184aaa38718f41ad51c1a01a05028dfc5f91fc546f62fe84baa377014c02a84c2a3730d2c1ae51b782e606ca259c557099617a425951b5899617a4306496d92ce3f6c4b65139a2721cb28d9c57506f546c60e6824aa3170a348c551af8ad6180425e51ad8dfa1c0c766871d0a1a0afa1e9c13107a5051e0568146a31707ac8c551ab8a3214b411151a98086010410d51a7806604da735c0fd026d17862f08e6aa34b038c05851a38ab615fa8d0c5fd0979) (ReplayFast.packedGroup 6 0x63c8319208816f169414f4019892612b40518a370be63a7c4c58561031e24b40ef906310fe21ec43e887905361d943b18e4f0e0a1bac4f285e305163c1c1668ac92162148c0fb810b01fe2bcc29c82590e2616042bf8237034206940d18331098a136405b84bf062e1b3c183803707ba03bc1d6801881ff028c14582cd03ee148c28d887b10fe178c8318e9f09b6129c705907d177e12fc2db82ef01fe00da167c29103ea0b3a14dce1d146d080665a81511895028e555829b15f639e457c82db031e111c099813501462ff409c813d0162403468b8079189e05440868cba81470a6c57d82db1efe21ec43f8133026a063c05189e5051649b2051c18f125a028c14d8afb05b639e457c8f7f10f621fc09a834b0276100463e82010bc6279263ecd0b18fa2e3e08d815f171e1a5a100c18f125a150c100820713ca0a2c8e48e33131628dc3548aee97fb0b6c7bf887f10f610044f285e305164724719898b037228dc57781a717f90a6e096829b0882279414582c1131628dc2b08e1d0ec206ac932429b9c12063c4968af90a8621ec43f8133026a3b1416189e50bc60b6451b898b0be6077c2b086450eca0a6c936818d15ce121c91e8720a4db178c01b840124ce404a762cec524d70a2c4f24ec590fe21ec09981351efe00dc76284010bbe499e18083d09d8b3dfc0c7901313c9141e6e78e910756141c8534e598be2188a394c5650e511cf672b8aaa831f063c4f2443d8ae63962217c2310e79063e555926715e6462409685e30696063c28a85510a9e2be457384470b9e25843a78e91087a0ea41d58e211592180c51b8a2d15f5063e43f887b085e462409a81330516178c0f6829b0312063c01b840107a23e1c17f812b1d8a0212217c42f231207b409e82e3044149a60478036a4cf21fc2a5887b2312178c0f68627026a04cc3708503031238327fec53b1ff9499621d923d86962aaa904c5e32411196e0c68d23097b130c91e84bc80af1a1c32d80570201498e16d86529e4b04c479285a5087146362d5918ca4c30eac92fc131087d497692e843ea49f1c84927525d8e061a4c0ab475f8bd61d7a8b2c54b22c942fe2a590bea4b70a940d851358992133c58b8b110ac644d2337c307099219ba92cc56706f53df67488f7ca4af293c0f28a8ea15f09c4857520f82d20b84175509f8ac6152c8d4920ea003179c37a9001213d42e616890b88fab191c32285090fa93f5e2a5827b1fad495616d8ee0871f152c02e859084b7096c1c78580a4a71564323513b83be096489d525183c20b448c2468f82161a3a927c75712c137967488e171bc9491e16e8ee0a47b0cec0ea84fca15315b485450af873a164a259c535096642bc316517b81b603027f4c5e722f53eee2738592894b15942fd84a49e431bd41c58e109d1715c41bd4a8b86f62a1e19c831c94bf09ec8f549bb94be26ec5458e09150d2a267ad81c70c192a1e5448e57248d29de2a084430b3a165c7908f3a94db110c507ce571fd21914380859d1e7526ee4dd8a8714be48f413c8a7714da3eec50744a58a8e139c88a85d3094a3a2c2c5524d8cc211aa4ddc2a91375492e04d8e6aa4933fd481549ab9d1207ec80786470e02165c27f89aaa48f3a345075245812a04da91ed245151648f453685f1248e191291ec4532479491e7048a891cae297a922c457247944661a29118a47b113491e523f98ca054466a523d9c122a246e3844714bd48d62138484a463177c253522d888a2582910c33d20c948561d9841b07f9483622d837aa3bf400485351d7822204342ff80f6a38f0a4c1674671823a03cc3384f4f86963d3a2d3cf3d0756169a8d6c5e3053502fe0f980bea24b1c048eb46f3a31a1bcc4b046b58d6a098280bcf17224a17841809016a34f03c487e510b83d209ac83b4a3588a628d225ac5ef096941560279054a06f0d1c81b417782ee442a8a9c5cd201544d626284c909762c42892c54f1e2e065411185e1060202b48a250d184d248b2864c34b08860d72387c4c90e1e3db283fc4511bfd41ee08d90fc9faf164415292309bff154431d4df58c02471a6e6c12d02812ba62a1920c956b09ec86849938216330246ac4cb099227b2334c1ab0cd115362a691c49177062c81948b78e12119a44bc5570af908e60d3823922ed1e1e1438eee88071814201470f8e1e12623c1c6f30c591cee17783048d932a140d588ba87e3177c1f846ab8d0e40aa282c54b0ad243220f2c1e51d190b5e2b3837e83cb0a1c91e81e484eb168479d41e584ea0b5c70481e50ec22a140d58dff123110d61c585370b010ae6103909884eb0b5c0f28e090c120ae42e485990b9a3a343b081ab150a3cec21a85050a9e471435584b91e2e0d0442482a5054e09d491a46ab850e3f444ac4505850e3f444c9443583d209a455a907713a10ae615c8e8d0ec206ac5428fb885730ae416b81e51c120a1c2218e8d0ec22a1421a8fd112fd10d690289d0857338240f2844105ae17b414382b508863a3455a884710921d8c24382b91d9a2afc21a827b0a9644d44bf850513a1143601791a68a0b07a4110821d015e02b40c78189080222da281c5671be90b5e0f285ed05ad0ec60968148875f111411642d78262403a15cc6f50ec61b5c83d845f213d079670481e505ae141437a8761150a0ae491f892e85af0ae428281e50b96)))) (q (q (q (ReplayFast.packedGroup 6 0x354245848f060a020487290db00ca415c76286dd21fa2d3c5ad80151fda0f5488d441595c62e845c88b6500062eb406a8b690916123c87290db060a0cd45bf8ec5027a2d6a001cba116ca2b8c0ac90d517222e845b28b6916be2ec42458b5315c6047c246844d15de000c434886f09922d6420a4aef96fe2bba5d8cba116ca2b8c06a80d3166e2c8c5c490e304d2403234cc69902be2b8a58ec03b00722c725bfcb5916fd2d7e75b8ba096a72e84245848f1f0a2b8c08f8ba116ca2e145af8b29176203545b48ba7009a00e4335868507ee2d141ea8b5322d2048c077810e96bf2e9c0268ae317422d945d880d5170a047c5b48b4500760fdc3358b530d0a35a48828b5e9d8b03cc87e4bc383b618e25dec3d708212dfe026804b16fd2cde06a8b3696a72eec5a98ba69753023404a8148972317042d683cc95c73b145b78ba115c62b261e18ac895c72e8471d8f1d16722f1c0b4837715c604ec09f8ba9176a2ef45e58b2b16c22d1c02680d101e643ec0e382e917212b8e28a851d0b163bec5de8bb517962f0c22f8ae29e3b2d945d046ad837e081c11590988a7f14fc16886ac9d8b2e84245848f21a62e84059851d0a4a0dfc75bc48b091e3e12731c1211cb5397608a91a69cab1474292837e9c77122c247908c8c670b443194ac98b82122c24785ad15920c1256bcbcb15ae2ed224bc5cf0a76125a719c1211fd935a602880f51ad137de292851d070137be028805507fd246648c844512212b8e57180189bb30d0c2194ae38916123457144a7891a123c2534d698922123c02092688397072c11e8e549a2f022c06780a49a1702240524c7d847e3caa00bd05f095e005c1864bfd809607043354b3584160602599c0c701a62cd2597cb33029a053c5974bbf809e014c12a4b6d820a2d3602683271e392cce5a6815316652cfe077810c8de32c545034415a0061054378868502022cfc5a24b6996d20ccc1988bac96d340145dd4b658916123c8694b59891a124485a4b4b900a22b40d387b696632f2c5d0849516f12bce5798b6c8f9b147429287cc963f11342424b1591da0b444e14b138f062bf2584cee90f152c0658f8b67040a2d9257dcb4b166205445ac4af9880a0f3a579cb6916c91e0e2228e3a892f1e0c24b4aef823e3b5a573cb79172208145954ad78af62e420e8c1d103312b2619f83cc957b146c291858c95570d0c75b44b59ce6397425a4a8d9a5637042328db894f7144c8ab4a4d9d1239ca51bc46308c236d24fec41b0c4126661d58a50927f13bc2788084916f111445a88b6925b39cc4dd48b583563a9479d859910f122ce2b58601237522c62b3851906c2162a457c33906860dea39ec2dd08ae3cda39ac4df23791b3e02191108d1f09e4537422580aa0892295c2870d1d0c2e70489fd06162c4c22e88b5116214ac39a8a8d0d9e0a2c16d82c9026604d47bf80371c86149c28d85e320260dc470682a50602388471980b91f7a180c82446cf962a1b3c72b8abc8e6b2c4c295893f06161a0622287348a5714ac096918902622a32295cb13157a22d445890171f022c02185c30b14990d367e082e502890c2e00c830b125a2b5a185c34d13320c2c09681311d3e2a32185c3ab146e1cf421f87010ece1b3a008c0650a561b74340801106151cf61a58abc869b042c1d58a370be622cc45785610c8a1d8c3b087670dd606ac3488fa107ba0c9453d81a703461cf489b843f02ae031c08f834d1ad2019239eca370be60eac08586450ec61bac1ee830714f6069c584856d0342130c2dc8761035600640988a8d025a0b3428d84f50e7a2c4a53dca37021617cc32287630d720a8251bc019162a28dc5468131149a0a1c22b8279211e3ce456b8b0913320eac0d386c90d6e3e3251bcb150032279616d898b88ae195232dc1890cb524b691489fc90ff0b440f0856109b121f62ae81e10a8a376243dc1d7050521e62238f308ed303047958f628e7b3bb455e46cf9d1a293235ec3ab244e1b2415f87610a121902253c337063908de2a192508033129c57c85db046e2bec00c8a7b0c6e2aac579834b0ab241fc228892d0c6a078457386bd0eca45ac51b423795560d2c13c82368d7b121c8f4423795920eac11b87010032497c53d46438e9e18c2253c2370e02006453d813115560d2c223843a8577078c15d443d891a122c27c42bd8a82111c8dc429b85361504555429b803229ec14d82d113ca24b42538ae70b9e2bec51b85f324822aaa14dcafb003229ec14d8509146e398c38e875b0ed237da14dc43d15e62bec00c8a7b09b20af43a78dcf05350af600c8a7b03c224b40f182bd1315136635e84d90b3637ba26cc6430b2e1af221ecafb087a28da253c87f10f6405a21ec01914f615642f986430ec22a147d8892d1d4a279443f887b087a2aaa11bcaab1c122be400c8a7b046e0b4449689e50eb221fc43d843d888e258480b8ae6846f129c4c5843d125a382457c87591e0208dc57344a78d8a006453d8787146d10f6362843d0032420453d443d803229ec1438a36875b17cc84a42bd93ca442c7808ae6846f48144f2418f8b360af2051c1e908790066051801915f60b6c93582c88033063c49680a31d3e262c51b856100322bbc0d389e50bc60a6c3b28e4f0e262bcc31b873d15f103fe0ed82b28033006407f89e4834b07340d840ff8146) (ReplayFast.packedGroup 6 0x467215fc843031e006c021804500ea01dc15f88370a9a45645b48847098a13ec41f85cb0ab215442208999146a20ba2a8c5e7008a0f2c2ec8405105e477c30542bf831e173400d85e7057e10142a887410c1d15466f9801a857f173402283cb0882112c42389990a7618b44178757076627bc1e78a3508a616a441d866f07f1063e0c7877700361f940f288071f661efa0ffc041008a30646d283571b79063e039807703fe1ddc0c782bf08660ecc20285cd0036179c2a8860b0e861d047528dcf10f222042ed858310e2123430287ed03ca204c71087c48b0739cc00d4551898a13247ed8870857f173400d80450796110415f8f3113321d3c4278dcf07660f3c2d485511ce621c22a8c073003a221a15fc01b008a0f2c220834b0bce22042ed83cf07522d8c21b418f831e0b6415f418f831e0afe2a8801b03fe1ddc37d85830696179c24986450ec61d8436b81ab1e763cf41d482bf10ca1314264880d109521962e680450c1610141e785e30bb61f62406c01b1fb620340f287e8857f18fc03a807709fa206442c887d057d063e00d81ff0eee1bec2c18865031e22e2432c5831ea216c414586370fb1212e03a807709f2487c4544551803607fc3bb86fb0b061544774818f0f0915462a8877e8df714f42ac84cf071641a437a45518aa222e22c1c01b03fe1ddc2e685e7092618fc03a80771e26395c8388f811ce604b437d884b1dd213f42c1484b8eee006c3b781e51d3e1dc237dc1ff00363e040968e571d3e212c16886fa9097006c74687e28eef07fc00d80191086063c461844912c21d3c6e78e8d0ff51c8e2ce8e6c83ff219400d80710082010c02280770e46006444988430bbe12ac5b485310a9e0c2c1d381ff0f011c8e00d8043008a1c8c435854d0bbe12ac5b488810932153c43a85cb088222fc3bb4723803621940388043008a01dc425854d0bbe12ac5b484990a62153c1d384410e46211c3b9883f0b9622fe7e791d10e9d1c8e0208043008a22fc58488b903ff15641c58c111a8a367c5d9857d06a607fc3914b098bce01142e58fa70eaa1d3c36b8e910c1610141e783a91e7522fe3c2877f1f4e156444ec38b2159221e18d8f2890cb1314022804322b221ac449884b906e212c44c818f8bb6063a425cfa70e9e373c00d8e8d0fe11e2e265888c8b07216415fcfdb20cd006e00d82bf10951266039804500ee2c2215fc07510ca01dc15f8b830a9a13f45c0801b118e22742e688bf0a6e2dd403880410c1a1d242d58705093243dc44383a70aa20e2c607878b040a160a5c0c01b10ca2e044634b8380360afc45f8865118e232c2e58b7510f21d5436b860d170317b44014b7580e601c4021804500ea01dc26284cf22b23af25b9c38b1b790afe00d82bf0bc61f7a15fc01b057e212a584c3cb20ea0f4215fc01b1612232c8208865031f01cc0228077057e0ecc0c742bf808a0afa584c01b16d2227422387df1612219446385cd10063ecc574882896d3010c02285df0a8e12aa432cb25003601145ae8865003a01cc087845b1d52200a5adc2071a752d0e7748890857f11441e8418f886611441e5401b80362d6c712401b8082007400d8045089a063c0a0813705be3d442d885c5079e01cc03b86bf057d143e1c588b6857f3cbc219418f88a2110409d8b231d3e063c4108785108e04c40f0834b08761c0c38e87d90bc6477414282be831f110422684510d7e2c8c09d8e9f031e172c28788130eee2ba43f6450f8882114435f8b2302763a7c0c78b430eb21c343a78e171d220564234840916d2143c7dc82d10edd2da6797880c8a1f199c2878f24831f20744618781108604c40f0854305a2389c0c78f5e9687172c5a14b6582a632725afc5c507a12d6e0228b598b5216dc1e84b5399b230c464c4b4f8262416421c4b45a10a1bf25a1cfa71f9e1dca5a0c8150a9a208259ec7f10a9a1ffa59bc53b0a861dea599c5cb21652ca60b4814a964f110446385ed1196172c31687550dae183a592c44d17e12c8e13491a88bb3011420b83ca8a9b17642a6455183d2154486f4b2180a6013c296852104a92c6e06e91e28e770cd439d4ae384560982564c57b06623d6a370c00305ea17042d683d083973cac0a0405980b203340638b1b16460db45934059959203540618ae3166e02340e58b8100b212442458fff16ea06040fc80b080b303545718b37009e010404686e101de016434e868902022d0258ec00305ea17042d683ce95c7031c5718b3895df000c17a85c107a11af62f982870d792b8e046836d1592030c060823f17312b260698b3301aa2e241b68b8c90df2f1c5aa910116c121a6069815e80072e8456480028d333fd488e4415802640aa032c3230469016e193823480271a148894003974238ec0018013177607045ac8b828027000c20a800300ca07045d08b6515c62d645c0846500be016c0dd848b09222d6459e8b2116e606640fc801280cb000c02f805b03762e845b28ae3091612445c28b4500ca06640fc86991652004e00991128dbb037463e469980061056032848b09223ffc5ac8b7c80cb2d645b9400380062d7c5d2806515c62e845b28bad01aa2eec8728b43007640d434c406580062e845b28b6915c612345d78415164a01943a283f3169e415c86d4065882a2c740018b2517422d945b48b7f174a2b8c5d08b65175a)) (q (ReplayFast.packedGroup 6 0x1d840d5843b0696211a14dc021245e010402187190f0907fe0ff85e30036010c70687910f26079412fc2a90f5907fe00d878e8043008400d804504be07fc3a78dcf0f2a47ec4178b5d0df6210a0ffc25f03fe110401085350ab2258414d87650e0a006c02180450f2a20dc3df91591e2e13148fc87728537011412f802103fe110490585cb10862d748fd882e84bf07fc220825f004214d42bb80710082010c0228077074e0a6c1c584991a8a304422587571f4e3ccc44386310a9a224c1058f170f01112e038807704be00842bb83a705360e2c24c80451b3e010c6a28559089614d4382857d098a12548ac86f51125126614d80210ab2112c8fd801b008a2d743cc8e810fd1112e1c585350036010c02287650ec21c14752857d0b02221c262825722b246a43d082590ef50a6e12f80210ab218fc022844b05362d742c1884e8897097c00d879d03fe110401085e70b96482c3ba874e83ff097c010857700e601c403a80770a7e0e9c28784990bbe13f40ff8551089600622a8c449071636e2287c53f008a0f2c202825f00422d7472b91fb0a1e213a29fc0450a7e17541e885c523ba1efa29fc25f0932178c3df444b899e3afa12fc045089a0f2c202825f17e200842ac80431086172c2a89001098a456441b425f8042112c12f85c924161104406425f889600842ac858310ca011443c85cb10ba1f0c12f91dc88972c9422585df089a00842ac8583008a0f2c2ec840510ba4004429444b964a1d3c6e780210ab221942c186f510b9008601087cf003600843d485610a7e178c3ae886508951d7601087770616172c2f3801b0f52158429f88750eba3cca3bbc01b00421ea42b0853f008a2d74225c58310b1097e2e287148043008400d878f0eee00843bf853f04be112c3eac76109b33a9443c444b9d021dba12fc0210896077c2b0853f0a82121c1a58dd70ec23a043dc40218eee006c5b482bf04be00843b5425f8eee14fc5b482bf0a82158412f877b102a077c26c425f8a7e0afc12f85cf090e15045ff87e30be648e23bfc5cf08951dde02080430e3114fe29f87be8e6b158c39a453f8a7e1ddc12fc04100861c6412f876e8eef14fc3fb825f8552097a29fc7bf107e2da400d82bf0a7e00863d087930f22173c010453f96d214fa26cc2d109b114fe41b853f100d1dd66e791d28df7179c8e9454d8b961f4a225cb690f8d0ec61548ec2857f178c775425f8bc60104021825d03ca38343b8871910310976020804306161c643c042499cda0924905418f9c2e373c3ea40218be642e200ec5590afd006e0c7804507622d74010801d0a9a214c41b801b10d6112c5f8401b869615340c7801b088646742ac855d112222fc4464021831e01145ae801b0fe22cf43f487c90fca1ddc3fb401d80e60074022818f16ba043c2ea83b1003601c4010804300ea01dc12f8861113245643e484ab098a137445c85130a3614c42a78e2b063a15643c2825d10420b6412682570afe1cb46e790a684bb15648b58e130eca1c1412e857e84bf063c2ea83b104be0afc41d801b0ab2063c2ea804516ba010c255854f0eea160c3b942bf831e010c02282bf0f9212ac2a7877e84bf0ec412f884b031e01145428fb116121f2437d425f8a8601cc00e8045031e2d7408783b10036008402180770ab2204c16886fb22b21374262831d04ba1fb42bf425d8082010c022825d04be080c1038bf517b22f5c5fb887d864220ce0248e5c9027006c2ac8543031e175403980710086011403a80771c261bec8ac84dd0956131471585130a361fb42bf8257049a0b6415487bc8fdb21f439643b190261fb41d8480d80822ca23f9c5fd09be18823f6c18f003601145ae8bf10e2a110422585b712c22184423834b233a15642ae88b91152137c40643b19026063c00d804516ba17541d887e90fda20cc1e583d1080a0ea43f987f7164647ea3f9c01b0fd217c40c7856916861cd43f98e7316472c8c3b04b438fd20c1c1ec86e916471f94438c1ab1e7520ce1d8844112c211443ff43b1808a063c5ae801b1646213c1d8844112c22204419834b233a15642ae8875117e21c21d8cb230762212e3b0884a876306ac022818f0baa0f441d4804110660d2c1d84b23831e212c3b0922d1c0201140c78b5d10c206ac79e8846961320647d987ce917f137c90f48878b9e3cca409c8130e9e21f66e7884b9d1a006a409c18f008a2d743a78dcf1d22006c3f491fb0fee1f94853855d0fe617f426f880d1e7a1fb2406c5d51d1d1bee3e38fb310290afe5a1877a831f006c37d880d031e204c425418f831e11340c785d9057d204e40985b1058109461288e4b04950afe409801b0df60afc22389990bc61f0a409c80d0df6204c3ec801b1f66212e41081e50ffd204e425818f0df60afc00d85cb0bce011443c87550dae204c305484b831e219415f86fb0086011426291591096131400d84471332214c26790af10b1212e0228043098a45640c7880d0df642bc4254865808a0ecc20b83ce9097226426788b890772c8c3bd4813880a11341e5480da1ee063a37dc18f089a0afc0c7801b0bb2217437d88930a9a2da4461830b0eef15642c146fb831e176442e82bf0036010402286fb1186176c82083d106160ea42ac834b214e1d840d583b1876210fa37dc2bf031e176442e866f8b9e3c4a2c1c34b088e) (ReplayFast.packedGroup 6 0x15426e86c303f610ec1a586488d87013c02886bb99a2054c63046a988861114324c63b1091154629f804f00aa20d42a888770ace0dfc2bf88730d521e7c32491f71cae220a354c52d04e23be22a8c04f00aa13742ac85510aea15fc43985ef0c821c9c31d88828aff18148dd45518036009401180270f3e1544439856d2395154629b85590696122432487650e4e1c8444181df1bfe1de203ac3b3083601d229fc84d0a7e159c460853711160e2c2b688ad0aea1edc2aa804f00aa014c221834b1ab6369c62d84af045e44e42be453f9116013c02a84dd06fa0dfc1a4852d109a116c221863b119a14cc4648fa70e9e3a44333843b105a04b44c487e08a67015402885ff0836143e1d983fe89bb144c28c837e89b306fc7b08ae2895317fc1ff43f581ea42ac795437986f2486a1d8c3e71f290bee091810d02220fd407b42f789c63bca15fc2071a2d0ade00d8e1e8537006c88c425f85da0c8417d425d85da0bda0ffc0cd01aa30420d9c627051642f203bc01b02d63ac203ac5d5079901ce01d803917a901c62ff85d513f9019e1c58f3d1d221c1c91540458bc6425a021c01b1d69010600d805116ad0086270858a803f006c8cf82ea8037019c2f1801b050a477200dc53300e2173c29d801b0366097c00f879103c60adc010801f100606cc29982d100821dba00fc0670d7614cc038853b0bc638240108045003e47740ff85c51f7a1014593401f836614cc00f82d100e9007e12e85ed00ce1aec03885e3003601cc00f804500ee47740ff85c500821dac1e78bc5089a10cc8ed877c8083019c2f191dd0b72010402191a905c61944111c5130a46088a12ec25f03661aec29980710b9e14ec010801b118e1eb43fd81e3056e0b443c0825d235245bc1718995114901d60d980710a663c043a78e1705361d5436b80750036007c0d885cf0f0e17b42a8860c85371aec00d87ad0f0e1fea0d9c1b304bf11040ffc0670bc601145af91dc836706cc299896100e106ce03382bf0fc61aec40e85ed00361e4c010882900ea007c0d8853300e2173c24385e3008a1d5c3aa89ef0dae3b348bb83a9137646bc2628af90c2101c615f806700e206cc154881c83670afc00d80710f26011403388151e2e1dc4021904d0a8e206412c855b0bc612a426285310fc614cc2e585ed0e6101c60338021003601cc0388041003e010c022807500ee097c0ff8f171d7a46a40d887f10e32095c1549179112246bc2ad81b3111907fe12f853300ce010c02286a903fe41343bd82d10fe21e1c38e875b05361aec449429ba1da14ca0ffc53300ce178c021804503fe1dec254876f0ee6131414d87810b9617b430684d90e850a6e033876f050e010c02285e30952131415f853300360ec426e871e83ff1aa403382a90a660b4412f801b003e01d40d8829b0e5e07fc28787870e3a1d6c31785cb0a7e224a287c7f10a8e1fda0ffc0670bc60084039807100ea01dc2bb855b04b215fc28784c51d7a224c8d781fe853714cc5428ea50f0e18bc2e587fa84bf019c00d80450f423c5c3ca876b053614cc168801b0f22460c29982d10036019c6ea825e8d5314cc0338043008a14c48268b368a7f010c02280670bc612a4262904d0a8e14cc2cd85cb1dde0c2c36184dd13de1fdc3a888a0857f0afc033453380ce178c0218e0d0a7e1aa43ae85331acd1d76704853f23521e1400d87b110421ffc35487870d8627bc01088cb04b222e45b488990eba18042fd88a922ee230a3aece090a7e46a43c28e0900361ec401088cb04b222e42998ee08d53382429f80410086086c3c286a9040e080c2998bf28d533824423804500ce178c8ee85c51042010c15483d10a7e010410d8785069611340398077079e10cc2a2801b0f621ffc0f180211196007c35488a90ad6476229fc53f1c12006c01088cb00ce178c03880750506477417185b91dc114fe7048067008a3c5c29f827b117114fe704801b0f6214fc70488990aee01d403b86bb09fa382400d87b10ab600844658067003e01d415f882103621ffc0f191af1a9a22a235dc2a900cd17661d58f9e836717dc35d40678bb21f0c0d987c500ce006c3c78e090fb200843ef85710ca20b6c22283ab0f723e443de45d9804209e43ef41b380ce008473487de80cf019c3e7801b0f1e00843ef801f00ea01dc30085fb03661f2c3e984fb1e121ee22a8c02100361ed426284c9235e1e92033ce090042010402180450e3215443e480670a261f7c3ec876d0f8e1efc8b18d3f0b9e1ee43de845715d211243e2455180e601d4159453385ca3bc2225c3a7070107fe0ff878a8537006c0f181e10ed507fe26784c911410086225907f03fe0a6c010853305360084038801b00ea0a0c02080430eda153669e854d180514ce3e782590ed90086225829b03fe15840108b0d057e15442f385d90fee2cf43b785cd0a66133c12c87308bb30a6c0ff802103ca20643b8906f1681154622582bf05362c3415481ff0ac2010418587810ff620740ef82591c2a38c46e6444b8042010c22580210fb114fe12b853e8a9b082c6b5453f84b246a43c2450f808601148e284a90a62465224cc5e31c190a6e917829a8897178c70687ff055220840f288c2853700840ff829b089605a44408fd50ec206ac42384431e7616746f0444b83fe00842b0804102960504220812d0c8e))) (q (q (ReplayFast.packedGroup 6 0x15e26e859080170a24005844d062627a4005844d014e29fc51d80570752110415480190b963e7a189c289014e015c00585c5075211041898a2514ce0a1c4e982a9158a172c3398f1f156e18cc2f0891a86270a242a080a707b2015c00583c10b8a110418985a70aaa0aa430945558a82029c1ec805700160f042e085b70b7a0ea42d784411362270c5008f3d050e0e2c37f8e91016a19cc36f87050e0e2c544f980a108d6153c0ac8e0b0282131492585550af9169e32c82a90f9226c44e189f3050e169a32cc541140a184e54a8f3d0e021d6430945a7890e173c2d3461392c218c458282d10bc2251a189cfa70e9e3a4479e428987b2015c00583c10b6e16bc2268451158e2bf479e86fd0dd61b5c50382a9163240240338409060e2c5c3be8612834714dc1c58896814f0f6400583b3089a11440538a5708b6407475440b58a82422479e40a787b2002c1d985b70b8a1134053805100a6201422d82c10216329c3248b4a814f02d41ec805700160ef41e083b307521134220845b203a0c4c096813d034610e451286fd0e06042c375869319962f7c66183dd02ae0e0c33f80a683473cf438087591f4e1bf435c81a31fc6295415489b083473cf438087590b3621e205ac3d900ae002c1de83c1076617141d4844d08a22bf4444888511162abc51d834b08b6407418982c11dda042c096813b027a04d44c786fd18de332c92e8c9d17be330c20086b90dd6047c1958089016a43fc0b783dd02be068c176869505460a2432c477d898a44d48f68b0687b3002c1d989dd0766002c552845115c2113456683a907b21d3c7488f3a87b30ecc7d382a915bd015e00583b3089a114402b8aa5159a29dc57040578bf2002c2288a570b2e002c22680571e262aba02bc00b0bf229dc512400b8766015c1ec800b0efa17c453b89c48f831314310477d80ae0f643f883a908821f043be859f13651fc602b8e570c89002e1ec805700160f041d983a9089a006422089d5138e39642c185cf0ab2277c3e489e287b3002c22683d90c470aa400c455d8aba160a1ecc05700160aa41e083d9061611041d483b30c4616542e787f11e2e156429a8e931efa41c4096874f108a245c189863105a2298a311c5970c451fc68388ab28c47188c85d8a7715410f661d983a908820f644228aa10be21df42cf8a6287b30f0422083a90b5e29dc3118e570b9e39cc7468a410fe2292202bc4510016015c56182a913a1015e228844d0b5e0ea41d9800b00ae0f623ffc7011e750f66220801915962ab42f8834b0ffe1bf438086eb0ece4674739855915e20f6457a47f189b647b23b6c54b23e609ec2c681610535002e228844d00160ea41d987f108823fcc3b187610ece1bac0d5870d0ffe1024234876d1ca11ffe7688aac8fe32a8c56580579e761c043f8400b88820ea45284009a46e0f32003c41b082e0062002c00b0012001c002805720491fee01c80cf04691fde16690630b860a4c28147ed89fe191432387011fd518ee0e38ac88a93010c8d841078be617fc20d83b300e2131414f81071d9513fe3b386450ece494c2a484ff0be6090a2a4c7670eb211147f344ff8c7613fc2a487670fd918ee31d87f70a921d9c739899713763ecc4fc47ed8c8a3a342f887ec8fef1d9c3628dfc8c771d9c7ea44ff8a921d9c7f984ff1fe2294a27fc7671fe61d6422284fe8a93152431d87f188a21d9c7f987f108821d6427fc6450c8e3a342cb84ff0c5a294a3f8c4410ece494c3ac87f11fe21fdc32286470b2e13fc31687ed149d1fde3b38fee87b317f439a84df060e188420283d88fe31d9c74687670c8e11043b3875909fe1fc47f286448fe31d9c7398a4a8fdb23a451847e9869621e42238e528fcb07248db47e3a20602c23efc345074d1f6622685b71f0d1f4e14585e08f9f09648d147cb85b63bf23e3c16502c21ee23e2c4e70b150d7e2a0835e893714ec24d47c385261e423dfc10b1cfa387220fd22322a901de2a38453073a3b7c77a84e900ee107c3c9435f807200fc1a5844706bd126e2e7849a8f7b060434e86892055006e00d8aaa8f73006c49f422580360892252c01b09491ed600d8fd68f63006c80b41ad803606b2281c01b0a051eb600d8f068633006c18c47a98036467a3d3c01b1d9d1e9600d914486e3006c1b8431380360c4a3d0c01b1e091e7600d8f408e67006c399479980363bfa04fc01b013d1e5600d8dd28863006c218479380363ac23c8c01b1cf5100600d84008f1f006c71e478b803638fa3c3c01b1c6d00de00d8036810b006c04247858ac247f23c0c039040e39323bfcc07040a35023bec01b062604b47df477b80360d0c73340578076015a3bcc27b213d08e62af823880cb0134032477781922b8a339c5cf0ce5019e2218066817f189c05f46338a8618ca259c5cb09651cc62e687308eeb0c848914773847a2c6a1dcc3b9240d028e16e80a28e4f0b7439347718bc638823b7c27b23011db62f88f488ed717dc5e2475d8c0a42a2398c5e722f90276292809c830700fc0c1472783d2383a032c0d500c91c7e00d91890bc604d4706818908011aa66998f308a7f013c02a837d0a7e116a324c56d237515467398e8d0fe914fe2a8853f009e015426e86a90c921c043b38e731d1a3f5438f85750ada1e9a38fc57f0fe91b0e6688c6102a234aa324c53f009e) (ReplayFast.packedGroup 6 0x292452a8e35121215ec0e38c871b6a0ccc56649099c6a3064648890910d21a24781867b040e2dcc7bd4acd82360414344803b01a620cc11a8cb317ba081c0024ac9840e02a252aca491355184e2f190070c2603da524c04704ae178c5248e3510062b345648a54959b034c2bd81c7190e36d401d811b220a0ccc3428ec517fa01fc78690e3048e364a564ce3519222f2c43486d1179a0bea52ac14d19ad2926023813d011e3e1c81f83cb076a0edc1d98a2b220e29242bd8e35190e36a4527c03b038e034c08d8b6c9493011c6488e3510d2292423184651b7d29266db84611b6528ae0298a4e926b0414815811d199d249e5f0889318192426082902b023a3332449c32710650bc617883d08ce3347444940478bc615dc49a844d008e232c2db800b00e715c41728650808f24d422685770ce20504023834307860e9c06180df00e63dcc64789091592071c65089271a41242601d811b155604140e3868900fe08d41968d811816331452a8c5680e70e1c1b2910100e631dc68e8ac9038e224e4198ca080e701cc01d811b020a1a2455581c700fe08d402d832d1b3901ce484815118e1011e3388935089a15dc4498a2b14a23ef443f80c301be29240398c77008e34b2528c5b70e7e002a524c0d3149200ec08d81050d1229440e3807f046a0ccc6098d87199e295462f4a4994923072515c67113573dcc0a048938ce215dc1b68365112628ac0398c77159226ac0234ac9993e343c61c8bed01922952555ccd702a2319a515c0d3127e00ec08d81050d1219ec5158c191b1e319c1038d0a9457071c03f805b046a0ccc6d5489391260502023c1c7008e30d460f83331065011e0e3804714560ccc5f48d0d19362956103808911012946631815119a5293e3d2803702e646b2524c15118dd28ae50781050d1208d43fd80c9179d283e08e81151935265e4cb8c1a93fb045c08f8c6c932f054463548c386660c9c642489381ea224a338c935089a15dc13985e3027a433446b831f066e0d0c2db83b7001637d439f810d06da19c42e291ad1c5a230a338c1c700fe265c63b86711357032461d499780fe034c49f811b10663b1464b493f98e2054460e48c39e16230a338c03b1066324c3388c9a926f462c05684009187340461c80c9118524d62bb893501d224dc49c893b86860e9a49cc0e910fe0f2a49bc169126b15dc0a580e5126a0d0c1d389350256052c072814508ba48a47f6893702560d0c3c782a510d2006c1128d011a6234946508c3b064e03244194937926a11c46474935829605140478f87079617141da833d22921784182405b809a016a434c11b020a391443449338af6095c6088d85057e200a493c32d1065247e06f887e9227091c83e48cb82ca0e9c43f88ca9213321c647836d183923de2f1814b219e0f4246bd0cd219e232e1a183ce918f095c2bb8833063e4334401814d1c69230e63a8833193d22fe19c83eb1173049421948a9842a4692452d03d04bd0fbe1f7901c914304941124899844a0d1c7b448978b5216dc1e748938226043422982728f7f17c43df489188123e6a446c60507fd1f0e6fc86a4853b069c14e40bf85b20b0405f8f7f0f850f4e1a583d29113325466c8151185522165a9814f029a3082427c885109e0534612488599b6213c61b4881a49202922a6c54d0eff2fec3bf487f867a0e9a43dc0e310f521d62fc83ab088e3e7a35ec1310d7921ae09380e9053521960f4848b0a9e14ba1d6ce171b9e0a1c1d648618a8621fa42ec3b308320f3a13ac38b0696160439781ab04ea375a00dc04f0035216619e90428977147c294837e836b04940e68225036a392c8ad84ba90a700ec86b46758946450c81640178cea1b6400b484f829e2d9214ac02d052905ee0bd81b490970a1c4d845ef8be617bc2f88a2a908f119467a484399d233ac1ab8be2907f1194643483b81ba021241bcca3187a054467f482f9f56116a414c51309850a56015829490430abc0cf481d9c22494a40cc1e11cbd20561cf839901091ffe2ff83fb0ffe188418d8f7090273014409820304163002409cb5b17f11b463688dba901b146c289824f05c6095224ac20b092a169a403c5ff2429200e6728cf50af633f23ffc5ff239a18823f8c51b0a262efa319d073033e09b4126429d8be60a72122c24506c614ba2d3c6331272244c2d3893b1cae3a3447b46338c6643dc49346338c66169c49d8e091272283c489477d8ffe13fa34ac1311355063e0c7874e8cff3a14660465982da05ac15b87b9074643021d2c3a507460ada319c4431225169e31986030b4e389446b4633923e19643198457124d18ce47b85a711ae1afc49b84091f361ba40d58f3d1225169e47b86331266069c13c891f0756169c4848673850e3e3409886728b4f169c47b4633932a0b6c4848633060e23dc14381e31bf61b043758279123e17e4737463391ee242414381e30ad6180426181a10c6637ea32cc8f70cb21d2c49b46598c9e24cc33f90c30cb2242233fc6091e72235c3278933034e24d427984cb1f1e359222ac4551d4d19ce36486b68c6311ac33086308cb33ce446b88f7034e0a1c7e886338d821ae47c68279123d184e17a80028b4f247c08582db1f4a33022aac84d11820e2c44543d98696110c21d4313884e11340b48289873a1212139c0811e8d029e1d08273017a)) (q (ReplayFast.packedGroup 6 0x127606680d5018e2f42008c49d0021005e1938016893f337461d81531941127603d8798802300440a5446382a2311a194cc5d02a233220dacf73017501f602780d901090046806807d093a001424f80bb093a01f4007849f054e0aa42bb887b01c60b8c1138225036a004468d8d9708c6364a008c07f0032134401d8329194230ec6988d271a4a045426a84d70996032c00844d1927e31da0dac1b50ef512de6828c2f1889127e15382a9028a15dc45f8fed22020ecc47b837c893b051403e8005245210942148fed036a021407180d901750ca608d81050d0a1a5c0af80d51b250636353914080fb3e1c2e283cb029605148d6808f036a063403e8798831b0ed4200818d0609059e2fc9190801f0aa400740e182c6059c042400f8aee003c0709031206e17843d885b90c9109761a384328137342463d8d3d02360414344869d0daa35bc873825f1a9612dc6b8400f813600142bb82a701c20d1c00785c5076e0ecc8d6810f086605a4921814b10f60ca479580ba801f038481b9031054e076c2f183d10d1609740b48165001d09768d687a904b90efe2318d728177312468481511961026e2bb809a815717bc320409b81c20d1c2f182a509fa13ec095809b07a217141d991ad0866127c0c68169141d026e0708347054a13ec2b784fd0bc62bbc345849d235a24cc2df84e501360522002c2a90009011e5f78c7711023282002c005008e0ecc0558347025610cc0b4804701560efc2bb800520623c5c1de85c5235a052c19487988157011c2db80bb001601cc02380bb001615dc00280ab09e617148d6849f1ece01bc0c684010ae21342055c047000a095c2bb800b0ad616dc2e291ad0cb602ac45044d18b8216f488191e4815717148d6800b0c9e16dc1538e2522ce1b3c1bb8365015603b205dc0050aee0382023c00503b6178c2bb80bb024e011c2dc829702d205943c3800f09a240c481b83c30f1620a425544d1808e02ec2bb8005024e076c0b285b91f7a37b43248638801f076c2f18f8707a2002481890370602406431c800f0a7d011e05d80050bc615dc023844d027e232c8d6868b079e0d1c81890372076124c85e8ba3165a2e5c5db820714f102ee00281db04ae15dc05d84d1068e40c481b812b0afe0a3414b825d089a476c219425d8bc60f440a5830104b915fe2688005008e11341e18ac8808f15dc00285e3008e0f42268c0bb000a095c2bb8fbd0d1646b4145834122f20c040ed8ded0d160bac153825d02821344170425d8b7215fc034825c8aff0d0431c867d2376017405840bb800a076c70482570bc615dc4348405068e40c481b812b0ade293c220844d078610cc78b8605036615fc0428ac9052e12ac7128519159a02ac05d81410a9a03b409683871222119c40e8709129222d448d491191ea24c44838911069648ca566c28d051e1e9418c82f2959304ac1a384330aee40c42499037217a2e8c5a48b710236041434486d504be0c6c5d54a4f800a076c4348347087a15dc81885e307a212745278933029521a600281db0aee3ef471d83411bda45e42b7849d159216fc434893323c92b267de8a4f800a15dc0234a0f8b8216dc2de856f12121004881809b028521a650784f310d237b2507c56f09c924ce2dc85bf09fa13ec180856f1212440c3d249098ade46ea463ccf5118e349a450c5b71166196c200486980da0c043d244e58b720d048dd87a505de0c0427284c289a318940ed8e3b06821a2c6f69179235a22cc2b5849d0602026c3d243eb8236283a194c07d00d202ac8bc818d0801097605587a4836b01a43cc40e19f0e0f2c2e280478d1646b2007c4fb11660212002c257008e003c401800501c215ec64380f302061a2433d893281c3306464880f302061a2433d82bf1b1d0016070857b008e00141728d9281c30014070813f008e003c12b8803024e324407981030d121a7436a84d1036a36f406b8dc919ae0fac0e982251b620c8c12e88331b4a06fc19f832887d7363c2f191ad1a8e1714101818100120ca63c78f0c836b13440238c91001e095c40180f302061a2436a869d000a038409f812700a221a46e48329036a074c83c88a1067e36c412e8da4836b363c8d680451a8e0a341018181036a3c32194c31f06460ca4020878f1b6236940e983eb220e01148ad4869808e36f2268c0471922003c12b880301e6040c34686f7000a038409f81271f0e0f2c2e291ad03a602a42688dbd1b9237146d88cd708be04741978bbc89a3001409f8f8707660edc85b40a980aa0cd4042400f800a049c023813b027202a42bd81c7190e30446c280cf040e396c664883311020c7c19384d1011236a40078c5d00aa351406d81d3010902a660c8c91019e36f46e48d8f06b2081c05486790d0e40ac0818b3f19ad001600288690281231e0a68cc890d3011c71a800510d215ec6438bb7176a071c06985e32486231c66482fb1b7521a671a825710062f2c2f1814d179a335c17d8dca800b011c71a8909149e21a42bd8c87023630440e380d3029636141e182071b3e0014196885290d330646488e3502360414344867b01a621a46de838b1592363a527c0471c6a242409e8869159a15ec6438a4f1b5236ec8808cc902a20ddc62e4acd9b7a118c6e448699c6a2b342bd8869190d2b3671a8a5590d232420bdc17b149338b48d64909808e) (ReplayFast.packedGroup 6 0x431281ff0242044408686030c2507fe00080930aee178c00481cb008a0014048cd7518f635cc68480d5012106d60028001001215dc2f18093039638c40da41cb889a037c43f836d14a20f3a0dac093008a00040028d751a1231ec6588d73065e11940788edd07ae35ec062c3771ae1024e004844d0bc615dc04981b50242031486388ca818b024c0da8121001204ec09f8045000200140b2810d054a00c4077828f200e44341818c7b1806404c08184fd03f21a2433d80c48303060467041b58012024c09d8045000a31246728153196106060a98caa818b437405280891851024e004844d0bc615dc04980c51ee6050446b83b32039031602280050175026e684814d1961024e0228001000a12dc6ba8d091ae631ec048c465171d0116000857703ae0a9c17480910132011406e84e50506072c027808d126e08547de80932359011617180010012178c02283cf0b6e3ea4005404585d20b8c15380450282396c0234099a0fa1a9c92d404798aa346c0a88cc0808b00241e0809105c60ba415381d7000211342bb813d01c621ec05481f9042a46b402285b9051a06c47d4804681270bfc3d24047821a0ffc22d80471a5d024617482a703ae0004004844d0aee09a47d980931f7a2164048804f201a13940a082ff060602543d287a92025024e2db8e250015024613782e3054e0aa40eb8001001211342bb80930b7216dc8d68fbd0d1602a4048837d0aea0dfc22d852d1fb60262048c2a703ae09bc00080930b6e3ef405482e3012215cc12a852d22a9024e1748093028209bc7d982a703ae000400485e31c4a002c7de80a90cf9024e1378269054e075c00084d1234a00b404985b90b6e404c1818fbc812709a400491a50126075c153826f000238940058fbd0152455204cc17b04a9011e41b893f126a1a2434e818119bd004606880c518b90006004844d000a178c2bb83bd008e000446b834311960e9c0a080df0369000602380051ae60004027804700120f0c0028011054a0a9c04c8165027602141a3864081330a9c15482a5002200040238009089a00142f185770282025404c8347206e10f412e81b30c0a04dc5c980fc8133004402380090786001404c40118002011c00483c3000a15dc09f813d201a036478b82a5054e40c41128c7b100634246b78d7101e6035408d8b8f07164182000c047000a35cc023800907860ef422680050aee0a9415482a700020d1c8189037087a0974249860505f246ec042816517260a6404d4001808e00241e180050022300c04c8c7b02760002008c0470012001409f813d0021011e004844d0aee2ddc1718d9303ae011c06e82e900120ef415384e50446050420c8347044a0aa422681ff1e56178c7d98241047a4584303809d2419088e027900d011a08543c591ac83ff011c06e82e903fe438c0e541ff83ae0b8c4ca817b054e011c2728347063e037411282e900120f0c1348fb31c4a40342dc8141248a192401880ef2026124c0ff8223190200ec5c7811b02060e2c34486850daa0bf46d28bfd1aad088e63b8d311a06070433841ff83fe03445f74047854e0aa40eb8009089a15dc0238347206e097430282230d9e39c217cc5e30a26147c14c84aa844724243ce404783ae011c36781d702f6014c15380090786178c134826f0f3a089444c81af0b72404c26e8e0a812338944ca85b91491011e174809102820b8c15382a900120f0c1de844d0ef6011c1298223117e44041be422384460f8c6cc422384460f941be42238976395414c8d43198235fc6aa8c81232e1ef2023c49d03ae15dc1128649050607e478b8047044646b4406857f09aa366417c845a901b2654406860308660c7c26ac07f1556265c269811b10a61352406c625053214743284223852e46ac111837e8ef70ba4048814100120f0c2f182691f662034705877b202620a601687a9806204da3bdc1d705d202440a0826f1f660a9c2f185b90ef51e2e3d2834f1aa11dee112867d813a4552048c2a703ae038c11280910cfa1b3e0d8907d0d4f0a348d6467d84d24694049915481230a9c0eb80e305c6002409e82e9089a15dc0488283042a011432d80410832043a32dc885111102460718269234a1344048841904aa15cc22d8d988c9301440928fed08320212320cc7b1806000640180f302061a2433d86d5000235ca269c4d709a6133457f46399822342c62e45e19dc602940448c56808f30ec5f78089008d1396027883a813331ec684811b020a1a2436a867b180600066be8d6f06620d5c000911e8023200c04c8d08801f15cc9254009800a15dc0078011097200247c385e10b8a0ecc0a58149235a38cc0b4818905d2190449c84e480130044152800f097200142f1800902c205a40b282e90b7a16dc1d9807308b635ea2dfc67d026d0026008800f0972052c05782a50b7e06242f186390c820024095807c8c73004400784b9029602bc1528639028a00140da4641809e2ea42004639842a16fa2f0c0ad1f0e0f2c1da83b714560c1403789368b7f178c8d685c5025616f61e88009229a02122bfc57f1b7a0c9c6d4457f86620c8c6d844e598f6139460144fd818a034462244e589ca19e4343902b196113966248d73226235da26acc1117a630640658926802300440028e3089a319f4058449d893a134406880cb179d13465f380c51865))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a1422d867483d707ac2f18a3683d707ac2b9845b11c629e22b9c57308b607ac5554a7994f23622555ca791b8d2a361a290cc9517172c8b84a7993ce111c17e4a758ace466a471c9e7136e0b444714a51837e070c69c4a4f9b8233441eb8dac9493110c48c47198b6e0f220f5c45b0559066e13d854b0e32088489e81eb033528de09083cc941f39dc3cc49fd81ca15fa4f5d0cd0295265e552810b144925e60f982d91d35257e19e833705e524fe1d0839b056d24e65328ac303ca288a49bc5cb1fbd24d628d824e92674234869858e8e231564388843e924f1cec9104909876a0f2c7c4879891ef242454642ad91ee371a155c2ad055524463dc8620921328dc694845f1a4d23de69784611b85239679e870109fd15ce7c381450b8a0edc1da814b235a023c2b9483b907629f246bc54b1cfd148628c85210b21232e5758a7503ca28ca41dc83b15f922be0e381c3037e34da450cc1d045631e20aac15514b522662b291989113331c66b84af195122166d78dcb095e358a440c443088a25fa437c3470686163a42ccc27045632a2427c0d3019a3002425c3470686164a196c003065a0c845d3483b83ca28e23e7c04f00aa0df213ecdad20d6358213bc27704fa02123d2ce571ce50aae15580848f1711a438684fe8c83013c32047778a6a3aca399cc551982054c67941818302310a395c1e512bd0c6618c90f28d331e448d94695829e05346114675a47e34ba332c84b138519362228694814f15a405345398a721f3a31dc1bf0eed134e2698df68a5f046c4fe452983aa19d21dcc34f0771136602584d88a3f035c31d44e598c234ac0a78cf889ab340c654815118810f4e42c8d9286a3147c294838481a3034434c42c39b7640e46bd401d9cda199400e424d8a26146c126428f85860b820aac44714f9038e8368580813b34bc049ccfb029a3352000cf95013a1ccc000864f0aee1d2c049409d80021cfc2db85b50b5215c41e98733013a038c1a8864f0c4a15dc0aa84810e9a0a3c047857f1152085c108905b0a5e0d3c472428f86a205120aac73f0b6a193c3268f39051d02761a887330aee0f4c04e84e50002193c2bb8155027a40343c583c31075055609e849e813b0004399886f0aee0f4c04e864d00021cfc2db85a90ae219541a1873306a21e94327872b016222040aa82db02561434427838082ab055481984d507092206000835108e50276000873307a60d44327857709024124437809c81271394049886f9e72438a427c8e50673074c19c483b82aa13cc1e28f148f4b094c072848086a3000479c83d30c9e0d42399c0010c9e0f4c79c83510e6615dc272814a8e67000432783d31e720d4439f85b50aee0a3c353c44d09010a3e129828e86a315c4887809301b6030401783511515091612280968c9b0d0c35344e5868611d435344639a0e118c6574473909e33ea1e9c0010e9508061008d10877b1e948d6437f955634c2000c457000101162ef854f2495000602284e5000213f2022c457008902762df8aab017615ec19440458aee02741a190cd0089088e06380cd17a5011630f8044833f26342238978808b0dfc2ea8473013a0db42fd812d0c4a15dc70082a9055e3eac32682e505c60b6c0a580450786154c0cf924b04462ce40a8886e86ff17542fd84730c4a0aa41578fa905ca0b8c16d8733043603f47ab85c7077a0482120c1e307a5027630f85fb0baa0274239808f0c4a3eac16d82e315ae39aa04ec5d5107617ec15784730c4a3ea42b882db05c6027456b824101d9027604e812b044a0dfc36e924515ae03f2194c3291a4d05e60bc81b090f72cbc57d486999ae32c42bd8cc890b315ec6cd485399d631340a98cb888e70004239846f039620ec0a086bf21c63e5424f4473828a214c239812909ca000415948539076051241bc8370886212241dc5fb00e520de41a844711052036326852e8f53317467a815319911aee35d8cf88f1716fc401814d118e026c2bd8cd68ef7346c367cf3519e519f633e8c7a8d4f09cc219467d992215ec6434671829e3152324c14f18b9127e24f8649185a054464b4649829e0534613464181ba010a309c3ab169d026e04d8ce48b7f38d4684428f8ae2189404980970182146401788af150e0a3a05ac445016915fe04780b08ae7062401b44fd82560aca272c083208d13563a28b58851f15c414744d39772395225bc5150a4e0882255c5191f39127628991ee878310041e043e3a09615cc900419d82ea06721e0c5df24ce00da1c0d10d0b7d0ce62ef905a863f1e441bf431d93a20e2c4f342ff9e46275217ec9d1088a271a10cc219225d0be62bb88d5099e27aa14ac03708020bca147d0651d15004e0099104851b046c7624155868e0552141c14d19d1090607e9244847b00ec01e803917ad024e1be83390125088e5798b010b4d01162ef848b029641142ef848b028203f402242138786052a0ffc3391e31072e0958433036b020c1594187a1c6196a090c3b723cd040e10c8213030e1e4429740938ae20e041be834f063900260248008812302bc0424045852a04da004c04d00963292002c5770bc600140048001008a024c0da81cb03fe002c7de8091027e036c09082a91fee0434152905501de0a3c88680a918f635f46018d75172635cc08190bd060635c401d84d301a204745a641ff836a) (ReplayFast.packedGroup 6 0x1d6e0dc8fac8adf0aa4551856f154a18940028a9f0eb63ecc16e87e314b2243c1688d7e8eb7286455085cb153225dc46a82db0eb6296246ac9771432265454e8f8f1f591d6e1438831088a3f44574871d121e1d6c3d88961153515be551856f05522a822b7ca9911aa25dc7ea87611d4a06ac2e5856f14b211140fd8fcf025a462448748d59f6622062b78a588c871114744456f8ade0aa44e243ada02a0eb4321487b8bfe17541d98526906f1e9c3c985908ddb1c0438686ed1ca211a40a68eba84ef0ba4023409184ee152c0f6918104420754048482f8a8618ba40ac5cb1e4d20360a78c64849f0fac12747158e2a02723ffc1e31e211fde2a0853b1561162e2a381d10b151fa60ef876c8fc71d142dd83631d451f3618d8a1f07760df428c8079012d1dc657989028b47156c2d1476d8912157c28845a383c63f442d187368e2b3cac33a46e1a3c219d2356c2e31be108ee0988e288007000c11d42c580060b122c2c0030b090f8600183e086e3000c1b84699800628da33bc00311ad09160018244808b000c022421980060862081c003020502fe00180be801f000c007463380061f8a17dc00305f50de600183788b8f000c8eb45c38006492a281c0030a0517060018e9c8b77000c8ba45b580061dc207ec00301f916b600190ee8533000c14c457580063f7207bc00301ed0f1e00183c6812f000c04b43df80060f7a2a4c0031c81149e00185c68a4b0a9415387a68a3b0a941538814861b0bb4186451586020662279d18d0ec9134e2a3858e896f152c0f6821e894f173c4e444958b96482c3aa86d72369123e1a5853524161fa47d18756891b28ac8c5448b8d5a0df223bc45d14910fe63e78698833f020c0cf420f86860fe20bac20f02e910f62238e571cda165c1a5859d224a10da13ac53704e90fa61f487fe865b1db48cd419d833a18ca10fc6270fed067e0368548817322040cf4059819e19da001c6e100b202e458e8477000601bc21e851d0a2a087c8a382e90b1902e605c8058843f1f3402c40b980a2013c5b78b5502a22ce202ccbc700b20b8c5ce404381d60d0c021409f8256006a02ccb1d089a000c2da851d0b82170c2dd85150b5a016409d813f0172203404f836d0b2102e62938515027e0884001848b091a13cc10f4059891e145428e858d163a2ee4196844d16fe125405c84b7015e04f449d8d1f00b22df42ba44958a2a149c10e84950a2a14742c682eb027a129c56b83432199129e25382dd21c621ea253c0030616170c8d6848b091a419c46a8bca891f2c74001848b091a0d1c88444759daa20da001c6e1163a000c23a813f0a4e1454110861f0172125223ac47500072c7400182f50a3a14942e0848d091e1c545ae842b150e19041c282e3105d1256001848b172a2f2c595849516f111d628a8b1d0a3a134c1a18ae70b1a11d44f58475163a04ac28a84d30a4a149c20e8471028a052c4fe821d094e074c00d447595ce2c7426983430a2a14742c6852708ea433457644d395ce145429384d315db088410fc0b9043d134e58e84d305522bb2269c5150a4e087480684d295cf187c58e421f8a4e145410f800305ea122c573457596de2d1c1468b6089230fcc08840b980060bd428a849103a602e202cc05916d6035c5b3441f8aea107a584c06f00d20e9a582c01910da13244394ae796622b9c2d3480d8a3a1454406443d80de01b421e40f981f2480a102cc091a8608146b64b01a122217257dcdcf1d190e0e814903d070508ee1b9856706da08ec2c84ac99b2611946ca49398aca2bea45cc54720a6434c2c9486f8502148c28d879303a2162c19e91ec901b0f9c43743cd88020f32162c627058a2032437c86f117113ae2758cf6911b362c6c3845f1b0906d604081b490f70ec443d4179839e05e242ec593209e1642351c939158d18ee18d888c80b7070402d403f807600fc64143f987660cdc19e83f90b522172297c1bf045618ec0d484238d461ac21fece071ad90fae28d8ee4823314bc08c43e98b5216bc1fe43e187d20f8208cc3eb1592046463443198c0a0c62210c4230842021226cc0c909b127d64fa830a8ebf0cdc8a346698ebe2ccc3a185010cd1068e26581a28493179c2e582488f8b151c3e2471187561c4257fc4891f312bae2f88aea95f7151c2c84af98b96482a575c5f315d52bce48b81e511e12bbe2e5860a85470a1c7cb8e4905452bae2f38a2e95c726bc0f28a0285ef02143c982f68adf2a840f28a18835f15bc0d784c2959b177c8f643719c860dc43b846e78dce15f2458c4c51f8d028e0d080a28e8b15a4135919882fb07d4148817c894f147425383848d5b22c416b43d387a635b2178ca870e8a0bc2044c0890d592b2629783eb18e5211e0e981968c6b18d468a46d1989e32ec0a98cec89d7211c66e44e98da234ba0e8c4eb09d202120bac17503a100e667d8d8d182e35ec6478daf1b960afc01c80cf023a013419281c71db119de1038677057d2aae6288cef02a632f20cdc49d222a066a53cc27100c128de30d86170b8d242628d85230b1d21964548215005a457231acceb029a32e2087c10f1bfe18d44848e82821f043c0a2457398a232f40a88d1883d7189c13482c1043612ac24e886502ed043e0f585730296116c74b82c121c604cc2bf8079021e19d22b9c14b03d602bc74b82c11e56)) (q (ReplayFast.packedGroup 6 0xb8c02b43738b3a0eac3228e570add0d4600c8f2310690c9e4208f2310b50c860128023026d0c36029804f0ad20952184c34b0f850c1602a8053115a15b47e942ed9ce2116a130c4170fc504962b288b3009e01b413882dd1ec903fe34c80fe817b06fc130401b9fb60d1c73881cf0c0a15b48dd83b308060494042801b06fa02f43ae401b8766100c0928fdb083618142b691bb068e39c40e780850742006c7ec83510bbe03aa14bcf3d0696077c732426b8dda1d6212fc5cd000a27c211ac54b04d648740b9821c8447237416889ae810f001c1118a02800f0a5c5028087137e001c4ab8f2f05ba26b44ec8131021619fc6794007800e021c4df85011359001e04389bf03c60a5c50289ad010e26fc09880191cbe1b043758169000e2712043c087046a13d4501825f140a0a5e750865c800f10140038f9b13b1097e4f28235846a255c12f8f8b1409097e73c8019140608d44ab8e9f025a1114744865c846b089c00c8235140a0b6c4ca8f7f135a1d6c4fb42358446280c53689ce8447021c37c42198dfe1d943918436842b189416e872703d209a41bc83e30439082e09887170d8e20620ffccbf02a6314a0cbcac91a35061668d867119e503de363871681d703dc1f68f9480ff1314765405b8b521c62008cc4b00b630ec008813900a200a6172873280232f4c60e8011005201bc1828c1d00a2309c815868900a631040758c3d022a016c61d805518b201fc2518c6703820c9c3fd8e3080230144613805318822f4c075805b187600441038e308023015462c8c5706420144613811517a640ac34186890d1a1b6433d86d50dee00440c28c5f07ae0e0c209830d0e1e097a0c2c05518b20bb41908051184e014c620806b08f20c2487c821918cd03ae10587bc80c72294080405b80aa31640298c41004e01b40ac805b030a30f40cb8d3503f2124c10a8bd3044630740ff8c5705da08d40e0806318ce0d5c0758c5c846b015462c8c570642014482b8c2683ff014c62084a318ce07040ff421580b6061461e8d3500da009c0cb80531882085404d81bf01a630740288c2700aa31640ff887d18ad07fe02a8c5900a2309c251889318cd06160298c4100a2309c0c28bd304161ef460e4185983a014c6208051184e01ac034806d00de07fa02dc05318820144613806b00d201b40378c1d00b6088c069809b030a30f40ffc7bd03f213420c2c0231151016e0288c27183a40ac34486d50cf61a1401d811702b2015462c8053188200a403f805b18ce061461e8297046a19ac8168c5703fe014c62081bf0136009c03681991ffe07e45e980eb002108d602a8c5900d601b459d832106460c9462b8c5d18be128c81183c6830b01446138c1d20561a2434e803b022e015462c8053188201ac036807f037a05c459a818500ca08d45e9849318ba0c848a78c5684330f541eb8c5f0c3e3762075c1bb037e026c1a280eb00820b8c02341ff8926097a077c567219d026e04d80ef1a1103d608f917281df0b946b640c5a036132418640bba04244c204dc15901de02ec6bd836d1ae6031441f8787013635dc1df80f502be300c34d83590725026e0ac80ef013607fc09e8c0283ff03bc6588159017635ec63d80f11ada0db46b980c5107e01240ff8d7d043241ea0ffcc7b02b203bc05d8cb11af60db46b9883f0f0e03c481586850d2e057c22e84651aea04ac30f81ff078635c488b8d6e843307140e08d3d1226352a07ac0ef1af6056405d8d6d01362e4c06c90e121c60dcc1238d4b01ea06f469e82190afd03d60778cb102b202ec63d80f11af60db46b980c5107e012483d40c586460312077cd7b1ede27ac6ba80f519ca053c624836d1ae611948588d75065e31ec07783d51db927ae1d88d7a907f03541b68d728f0f046c63d46398c66151c8af45e183b61e1a008c0110c7200442f047a7907e3222373c29302663d722d7c55b09961b9c70d44f18be60eba241c41d0bfe120c5c385af1bde13c41d2859289e3107424181d70bfe2e1c2d78def056211343d389ea8907114c2778a1909e2038420e84829433107422987e282cf121c2e7816693d70ba424249c588ae20c24bbcaf508120c2a374c6c90dd1243e21484250f25199e096849e8bb317e42ec4501888a0a1c0f18e990b3211140988de50ea61d3c362862d0e02140433340f781ee3b4a46ac27908ae235246bce0914712356000883091030e7422b84809063113423f47e380a23b9a37dc1690031044e07b8112846715c469f419d833a3824551419d8ade20c40ce8aa5040a29644e2823305a2243c46a87e3153d08ce1028a5914321bec44082331542172c8c246fb91aa2a7c0ce8aa5040a296431281e103c61bec4874881938a0674552856f106214d42a18a9f121e1f8e2b287b48df725dc16e87e2846706745528e950add08160ce8aa513ca15ba0cec88111aa2a7c50c85f311ae067412b8271050225dc322856f11aa2a7c50c890f03be15842a187651c9e08cc0d081a7153a3bdc5508937088205a43cc419d91aa2a7c2b7839d033a25dc46a8a9f13d6151c54d8a190be6164c26282051542454c37d4205898a235454f8a1909be3f1c54e419d91aa2a7c4f585470a26235c4878fb305b225e40ce900d040927ae2b788d51dea2a7a46bc56f11aa484454f48d5800a271223ec44d08f915be704856f1389) (ReplayFast.packedGroup 6 0xb5c46288491d820c2216bc2d7149a229a16bc5e70b9637aa162c04f00a2127a117c801104a0794462418d8052176c31b8b088307013c0288472816b15b402a80531fa5015e02b80b502d20094011804f00a2115c4c582db026e11ca092c3ab10bd032602a8053064102d602b8029073a230400287e080af063405a88b300ae00a413c822f08820e1c035806d00de48bc064843309f2060c0928873160a0b5a092c06f116601b427c8183009e004402a805300a209f41628889060a102442281251129060e459804f00220154029805110c6215c42a819d111204960a98f808193013c13c84410c4a00441c385fb0baa1d2c77e8361058a101431084c50b12161404d81dd0192218c4288855033a22d47c087091e3503260278011019209e416288b305ce102c0c188ab1136212429e8f3d06961c043b68124830722cc0c1888f10723cf41a585411e261c0c380876d0b361c746fd82de8307015402780510b9e258437984971e261d3c3ac81c31d221c340c18e510d2a11aa162c2c505ce119c38481ab1d4a3cf4424896110710b9e44188350cde21b2162c86310a222dc0ce40b58052015c13c822f00d602d46ec83c30f9102d602b822f005248bc459827908820e1c17382c50e9a131404d80b510c621440ce885f116a29dc2e587430c1902d605a8351110502d6027801100a202d44228409064e333a05ac04f0022014c0288f3d0dfe3a4431e870708d6119c0ac811f060a101c05a82bd06be135410384d8858b0b9c13c82c485cf17ec2e942c5888222cc0278011070e0154029805104fa22243a38305058a0b9a182c88310c6102446242e7833a042c3f342c5858a21440a888b51d0d0b160858f230ff909f641e88ab10ae3c8c453422f805201a403783a704f208bc014838723ee013c00880511092220c43184751e7a334474881510cc5049609287b2845f09e411780291daa0154027857110a222cc439806b00a60094011805105ce09f46ec80010c2a371c43b865106c2161c35d82c5026d08be13c8305033a11242a0822e860b00a476a805119a201546d6838707ae119c38481ab009e0c14008432788ce1c240d5830582a63942173c05500a2293a0c6c88b05ce23340c68029070e0c9c43383b3060a10147c387e0864f00a417388cd031a222c22280551b5a0144668838707ae0c1645b884c831b0b9c466884d031a227c2e78304831b1f8402b82e7119a06342e582a91191063642685410016222c2228029070e3ccc193818d0eae22b426284e70c7a23248a085e91fc220520c6c029070e2b3442682f5031a3cca193c05500a6015c190c4db24250c16466888b088a227c4b0874f1d221d5436b80531e7a219c2998e71119222b42f48f6a85cf11442ee87e0845f013c0088029070e014c0288d6119a2365c36186bb02a20b9c09c86310136022460a4057961200a602b8029045e05a470488bd0f9e114c1c98327061508be02b822f0052083429f4029845e015c02a8053009e0144182853f08820d2419080290cea135424f812d05da137437c8777061b0c343d94029845e0c1429f804f00a204ec01443218a7e013c02a805300a20c8409d873305ce107a190c04f00a2011c24f82d906410d260278051069215541944349809e14fc028813b0aaa1ea2182c22f00d601a4029804f00a201b403781690cea011c26a849f1c120d2446684530702219c16c87b7100a069c182884d1e4623221a4c04f00a205a424f8047004a008c1a482d9026d0d26028804f02d219d4229805309aa382424f812d06921564008835904561e6c2c1879686b3013c0288169008e0b8c04d434988a6218c388823186962122117c05700aa013c1be8349046208bc035806900a6013c028806d00de11641c087330f520b8c16e809b072a0e2c0ce87e706b21e5a1cac053009e014442887ef0f3e0d660858858869308bc035806900a201b4037881b0f9e116442d8381210e1fe2186c8ab034e200216bc05500a601446d8874707ae2222117c23105b60b5c1a4830d06920b6c11788b310e61f3c2b884590ca2215c2fd883d00ce229a117c2db045e014c7d6434985b60b5c11788b300a6228c7d687aa845f0b6c3fc88b300da01bc2b886510bf613ec45987fd045e1fd2186c7cf0ae2116422b86510f361e7c2fd879700ce1eba16bcb210fe21702118c4570f9d08be2658d9a8197096404d405780ae08bc11882d70aee01540278051002233046c98d9101960c8c1ca8c810d561b9216bcefd1166014c16b830d0692172c45387af1f5a1ff216bc055009e14b416b4349a27e22cc18680531aaa3c4c3f5879b034e215a118c22f00ae0154029804f04620b5c4268349164215043db83591192172c43c801117363554217875686b3013c02a82d716421edc42685410a5a0d242b387350f8a0c141df889f0abe173c29988670bea0eac77686ff0dfa1c8476681e3050a37c4416423180ae320402b8d9300aa3644191804f0022032c0288cc1045e15dc81586890da60e5c5368394845f015c917804f00aa0b5c59087b3069221242b3801100d601a4029805100da01bc6608d9317363554118822f23361e242688545181214441ac870102a610ea16fc7a305be205a11dc44704750efe2438489111d0e4e22692348707077c57f437985c61642127c569049d015e02780550ace))) (q (q (ReplayFast.packedGroup 6 0x31fc5c78d10802b31fc1f38d8707e6360c1928d11023e0f540e284111dba1bbc00a912a838b2e5c17d85e31356048c63f83e71b0e0fcc6c18325009a34442188f0308c203946c581ad027a363c67380f3038a026c0e3907a838b048c07281ad1b1e31fc43281c51a81119e1b28d84842f40345cb82118422085c2d6446586da3632228c3771b0510c606a80c71b0a10be1b68c4a8843362c209c13b19cd0bbe192832b1b060bbc6c040d181a2407a155c12b055610ca206c57704e500d601a851481df0cf407280ef0c72433a205c44d0295101e072805085cf0b6c17344038b8e3b2a200c1131f2a40fa1f6c3b70526149a1f1c9e90716274a011c38b00450f360fb813505950f1e15489c0877f139c2694025a3ce03f40a2400f8d7e382401283d50c4a0efc5098a930216111c77687010eb21cf41e38e8510f2258466a8cd10b92001c540813b0a8e003c001864b008d0f1e01283d514263bb400c8e910e0e1c043ac844702160b7479c83c710f225841e68007150211ac138838712710f1e8588c96877f0efc79180259e5e00941c6ce0914e500961e380251e5e29c2012c5cb05ba3cbc7128f3914d217942248fa70eaa1d3c3ac86d71d221c341c68449079a00921c6c80f1016089c234846b081e10341c5838d151229bc138809a879b04b40ac814f0d9e31547ca836d032d0f1e223844d05ba365a003c5cb000e0f06002830a877f1cf45498a7d1e5e29cc2048f3d0dfa1bac7cd8a14874b115c32a82e31de90e5e1d28967072e25947048f2312e50e961d28e0912e50ef62b586250c0a116418d801b077609cc3e643a5877a0e944b7843d12c90e961d2896908a60e944b481691d710e961d283bd84f225d21d2c94d072e11142e583a512d604944698fcf0e9e373c8ea892c874b0e5c2f385cb07aa48b43aa874f0dae373c739896d098a18321d1c44d1c310e5e4b882a912990a3617c8086838b071414643958e0a18f429b835d0b02028412b8fb48643076c02042dfa17e0d148cd424581be0912010c0210ac60b7c03d83208043158c1d180208703167c2d28fb686e30fac1868abc80370c6c00d436b909e341c0678bea86bf0c0401b4359888a172c3344351890e14ec92740118022243a1a4c0110b1502460088090865b0044292432780221472190c011106d0c7e00884b6808700440214319802221ba186c01110d50c26008831e860b00441e642f780221082173c01106e10b7e00882f683a300440e842d780222442155c01105550b16008893e821f004408742b780220ef214ac01105290a6e00883c08207004408140bf802202fa070c01101c109f600883a484c3004432c425580221f1a10fc011043d01de008807684630044196422f80222f0a102c0110e3d06b6008829a831b00443dc418380221de20a8c011094904de00887b4824b00443d840e3802206b2064c0110a0502d600887ac810b0044878406f80221e82036c0110f3901ae008879480d30044218405780221e4a02ac0110f21014e0088400806f004401b405180220212027c011056d00a6667802799421194664402588ba394421d834b0add008e2ac80e28023009c02b802300da004440d86bd0ff10046008806902d2013c02882d900de15ca011c023004a009c02b80c90e21009603582308047015c2ac8011004e17c4034816900520e1c02980250046013c02885351cda1d94382858104ae092c16c80b48023015c0138029070e015406481250ab214d421e85070f2e1cb40088580824b032402a806900520e7401380570f5621042238784819304b40348169058902d609b849e80ab01a4014806b073a22f400287dc8023013c008802700d200a402a805300a221641158d631ab211c41eb8d5e804f009c035886300d2015c014839d033a10f442d406f8052014c02782d903e60dac12a406d80520e74034406ba1ee01a60278051004e015c31f845b016a01b415a806b00de01a41c08aab05ca11ca05ac0b501920aa43dd40b5804e015c09280c91c0202d4431881114da081205ac0570be6009c31f845b024a03247008029016a0e1c0278051021630940a888ab09fe403c222870d1e35054602b8e730ec206ac02880270c7e116c0858053194e069c65e81251e7a1e5c16c8808824b009c4288057019202d44398e01110639cc3b081ab1dda20d2064c057004e032442f85e7031a218c2e588510c7e00a41c384451bd237ac235812d02b2116c0c140c9831a015c0648883003211d44cc40c982a2063446280570be2009c09285950b9e2254003800506160324422855d04f9054620480570be200a41c3815108ce37cc38341518052110423a91f71611009e29982e704c20634441805500a20b5c1fd840500ae00a41c38053004a008c013804f21e60c642dc822f05821ecc18682df194e054461f42e780a20b5c02781690ce9098616b826105ce015c1828e8d0fdd0c161738e5710690b9e314805500a20b5c1fd840500520e1c0298e7108ea119c702805700520e1c73988b710790b5e02980570c7e0b5c0b482ed05ce06340ac8029070e11d4182846b0e0e373c2a84305906a1e9443942e785ae05a40c6888302b200a41c382e70ece1c3423a846a85cf015c746880085bf11b47028fd485af114c162812d00ae00a402980250046013c5848e71031a04dc23a89790a66) (ReplayFast.packedGroup 6 0x3522109c60324a906260c685928063048c01841778696110c1c591c3043103f628989348037098407e801b0312429410d86190c3a05dc313800b0a4d06260a581ed04364294139401b83da429410d8177042607b4852821b02ee0b3400d80fd04c247ac24e847d1ee605dc4038277021e391c0b990b50016062213bc47d0c4e1754403810f00160f3c34c873b23420b0c44290668037086c85281ed003609ce0bb821385ca37c20c4c5fd0b69006e07e826103da47ac852821b02ee006c0f682cd1ee620c41f4810e803707b4852801b01fa47ac255849d089a249c44b85d50c41006e852821b03aa0d140f691eb09ee0984255862703121a7c6f8801b01c2451a00dc83104e603fc005801b021d062615480fd84c207b48f584ab093a429410d8627227a05dc6f882cd05ca0b0407e814b031213f41028298831320c400585b51cee06d4795844a81fb086c852849d03da47ac130913d02ee37c4166827705ca3dcc30380fd0e76084c1fd40fd84c2086c852849d095607b48f5913d02ee0b3413b86070b6e16a431386e7026a225c27e83e1031203f213bc177058241f425e82770c0a225c0958fd9097e08945ac844d04a509de345873b097d098624e82db04c1099614689f484c3195c711424596261e0c2218ac684830984213844104fa121211fcd13050632da11dc6070b6908d62f584090dd9088e3f68761150a13fc380838082db0a1c2f983ac82d70eac339416782d605b417481d10b25016e19e805a812f159c04b40fd85e600da063c885137502e605c82e51df902e606387cb1c0202e41e382a9136603f40a889b881fb173c7a982351369031e3e586bf01720e5c0548e0102ce0aa406380cd058a164c26284df13761d447e1871b0b4a3d3c4d940b9858a02e470087cb01520aa40638131056217ec07385930c3e186c0c680fd163e238a07ec8f709d604f407e924501d9059e22087cb0bf6039c2ea8024818f0ac42b280a9018d02e605c823b088205447008445088e08d4111819d154e059c50d40b98476110470086bf046a088c05c8dd105521b14380823f033a110c565423fa4c20d2c17e423b847608fc09882411ba21b14380843b046a0d2c0ce42418d7e380411a898684771afc098823b1c4e0aec7cb895c847715041a5823a847f380435f8151047e184c2d28287048a09044b142458c26166c70086bf02a23d4c11fc23f14463e4c4bf423f847e1ffc4ae423f8ffe25ec2e785d8846b17ec22c8eac8447109c14440c791321ce4063821781ca06b2100c5690469057e1718276818f0aa40af40bb8bbe031a041c0830175067e03d819e838b159485f41b18c4e0fb20d4c5350fed006e7ed8e71039e0c6c00d856d070a091c0d88605077601e4874419b877e2c020afc27b0335054e215842d00a1047e09a803681530a0402784ef085644cc2ea811f056209fc1e780a9024f09ec174848b14f2470208fc2810736013a078ce09135d033611189a2818f0c0c0e891ec810b398c04240bb8bbe0c0c8909158810b0b241498f3e80cb0dbc122402d8352108c1324015802a07140638d10802b019404280bb111a3c0c0168c4b002a32d40a98412817700b400a80651b0e32d40668d8307ae31fc08f820101d203c408a804921fa02ec2188d80823f01946c383251b0603361b28d8c805b00b46c640bb867a049a016c0651b0e0f9c042806506ee360c1b68d851e06223409d80db00ca361c00a8cb507ae31fc08a803b0092339c09f8c07023e085c041834102be363c060802d0176197c36c81b1019a0c3a10bcc7f002a32d441981278376049c028415f844e005465a8c7f022a00ec02483411b1e147c6b5823f1afd047e00a8cb518fe04546c0835701a1021604280651b0e005465a8c7f01e22e5c76e832f06560ccc19282ef1b0a36046c78d83205e0d9c6bf8245061a0802042c0651b0e005465a8c7f01e201246c683d71b06021487d8466810b005465a80651b0e0f5c6c18d8d02be34440dd80851b1e02ee0e3811e810b049c00a8cb518fe03c408a830d067636141bb80851896301c0a980bb0841057e0ac80651b0e005465a83d71b06085c6c6406580ae019468880c708ba005465a8c7f022a00ec0248201029a339c6bf86dd0136057c76b8065002a11946c28d8d04020c8c228415f837e070c6a789131a8101960b480579b1a015c6c28015196a31fc078811502be0e4403290c50272312c60380bb082101961c8815f00ae361400a8cb518fe03c408a803b1a220804030809b06ee04046c1868900ca06fc0e18d4f20fa35021c8c015196a339c0e2814d1a21099e871814082bf071402b8d85002a080400a8cb518fe344406a822701e2045402481010d121a1435986971afe057c11f82470136353c0df907b0722099202bc057085e339a02bc4650272301c1a180e9025201440dd8015196a31fc0788115228e15dc08086890d66015c04d80cf04ce074c3bf4465802a1194100442f802a32d40a9842f1b190f9e19783e6842f0ddc1004015802a3632063c0d5018e3612066c4af1a9d031e06980cd018e35ac6038217189510c608086830db21dd2208c13b1b150f9e1b68d84802b00540e2c2e51afd00c617d85e30b6216a471c81cd1ede124407f8031224d047e1748d6a802b00547428d11023e0ec47818ce7029e10ba08fcd110862)) (q (ReplayFast.packedGroup 6 0x1421c8c0af14bd06fe50485550472299c1c8824114c629842b381bf14ba136c13884e714b60e748cd85930136240c262853b15163a3410184f289cf08e45338391037e297429d85cf09e1136e11c8a670722090453181bf14ba173c2f9839705c23a043b2876313de1b5c8bb89bb0c1a13147ed819d2162264a120ca610472299c74681bf14ba0e443b08ea512c209049168a5a874b02a488a41bf93660e9453184db09ce06fa26dc3a514c6001453085470ace02a42c643a5936606fc1c8823914ce172c2f983a5098a136c4dd900b1ce50e9611c8a670a8e3b7c1c883a51206150c2e585f30472299c1c883af14b50e964d984b9098a08e453383910b960e944dd84db1fd229821d2d205097222c41cb426b8baa109c0b4862121462c7a11cc4ed141209ac52d855d14c60e9422b908f0e7a0e742a3854b14f626ec1cb8a5d120602cc0ef823889db2984135819314b509ae1c8855d14c609e40ce84ed04d62982276c55d14c609e40ce839106b2131422285cb038a2824481889109da3f3a2aec2a91365155600289b2828711340a14553873a164c008848485e30bc42164407955211141df438f9256111419d405d80ba086c1c78ab50e720d14203455182d22c7a29fc00513850de62b283788a7b0d1c095805083ff0f9c1438f4c8333003c53041818302214c2bd81ff0331033670480cc84bf382412f45339c1225da294ce0924ad149670486a28a433824571451f9c1220ea23bce0908ed147670488e282ab38240aa45159c122462122ce0904890bf670482fc863b382418e45119c121bc2285ce091d81141e70487d68a0738243ed44fb9c122c1a27bce09149513d67048a1489d7382451844dd9c12256226cce09130d1356704894489a7382456144d19c122b72264ce09152512fe7048af4897b38244e044b79c12208a255ce09103d129670489fe893b38244f344919c122bc2245ce0915f911f6704896288f3382452b44759c1229f2236ce091595119e7048b0e88cb382452944599c12267a228ce091631112e7048aac887738244c644319c122682217ce0915a910b67048ae08847382454b44219c122c42209ce0915b11046704899a87f7382456343ed9c122c5a1f4ce0912910f9e7048a8e87c3382458543df9c12281a1ebce0913b50f4670488ea878f38244fc43bf9c122afa1ddce0912fd0eb67048a22872738244e843919c1229921c2ce0911b50e0e70489248703382449743679c12243219dce0912810cce7048552865f38244f84319819e3b6a187c293006d08ee0e684fc842f459428282170e8904de13d81370ad2483a0fdcf75009d0546704815111fe111c47841519c1223c40fd88fb02a2240421e88fe83f708ec0fd816911e908ee70481fb11ea0e740a8890111fe1134240845311e626641c988fc83f707ec0a8c27902a107ee70488ff088a24040fd874f12c2169c11d88f311e210f472b88fb1ce6475447c41fb9c1223fc32688ef088a3a446e781fb1faa04b474f88d08477382448088ff088a266447e82a911b905460a8823b11f509ae22285cb0bd61024135920a82a323cc4788e0911fe3c8c78988fd0b9e05442d34303826a3d72178ce090216295a177c1230b8d0b3679e86ff058f15144dd838304250aee2b282df1d92086212dc161054a096a14cc445026237943a7920b0b32166c7e68438851b106c7c141778a6e05da144c14f19c50a0e0b4883081c7014c071427780da0182139cfbd00160f2a12dc34501d2014211dc00511b9084e007839684230a1c1d5850b24c20eac8ff41c98ab6096a046c08d0422469200bc0170cbd06fe0028a60822b045428f419999e233ac2bd8ce0830724c400c88f503ca241a0b9c17303921f948fa819882df0e5c395898e8187030c13b8a428187030c522823b037d030e0618a0d030628fc0b7864d1465030e0c18a3f042629140b780c2842708ec5148183042628fa061c0c3146508ee13b8a4304e608ec0618a448477060c51f80b9148209dc11d8a4284fb0b4400a4277830648bc51f42739466060c51f82732082290a139c183147e05bc522823b0172290211dc5cb1e2628720dfc2791451064e0b488d4830700144d4416f82de0c4c520416fa082290c2e58a1d1e26395c5148e73146a28f2061ca6d143900d62a28dde805b064c05d805080430a9c13081750b26076c01082a9005a0a2c13083eb059a164c29087d30a9646641c7849d1422158c894808f09f2401c19d8294805b09840108b1f005a0a2c0ba859303b6178c01a816f0366043c8d68529018505be1308021163e0aa40ba85930bc613e41a0827304ed030e00583ce806b09840ba85930a8e0b1c0e8402d84c205d41f582db1c8500860ba884b05520a2c13085930a42178c31381db02560144010827d04a5008613086a7051609840ba859303b600847d9809907d6105c425812b00a2030c8d682cd1ee615dc2f1844d06ea0bc48cd819b095a0ddc808816f08ba00d45c7809b09aa22840df802c806b026c26a8c3b037e08ac01640219f660264130817507d61ca420b859303b6212c09582a9089a00842db856709862172010c28b03b646b42f1823b07a200840c1803520a509f61ef83e124b109de7a2810e82eb0a2c2f191ad0d5a0a9c18c817484e7002c7de426187420e6c10cc2a7054a01420e0cd790382) (ReplayFast.packedGroup 6 0x2660938a91089a05a40b38099140105be7898ac08133049c56d90b10131059e09392291401055e4f2868e824f055c0938169082e059a08fc133023d055e121806b1d1a395c554820d048601ac7468e570ec23a9491685f3201e04b455885df088a1d9c3868127028a056423484051f05049e12181270be601ac74683731cae2aa42ca800705522732093c24300d63a343b18e570dd6067435e8f9b037e101409389cd02d211341a68125081604d48a48550824f090c74687630dd601ac72b819d1f36101422689cd024e08147c340fb828a479c41480fb2025049e1218e8d0ec61b5c3b285ab0c4e11342f9806b0bc60a2c1a68401202604b48d681f51f7e05fc69180150c56049c24d82f507961014213860f0615049e1458acf02d23ecc356810b081626448718859013502ee21380b78aa20e7c1cc804e8067178c01940b5882e11347c140999f6626740a28243025a17e40858e5119761bf438182e30d721a4c65682e702ad02064de82d111cd01ae04c83e7010212fc1df871700d6020425f870109fe0fb4381871d01320f9c0988f4d05ba3984208406b80d602d432983ec816b026405a8529061502d67d583ed01320f9c04084bf00d602a61118075888201d204cc06b24c6020425f83ed09fe1c047a6809901523a7a04cc3ed082215840358e1d0eca12942f1828b013204b47e08989231202d4171801503ba0cec1f0809b04122bfc1df409987da020425f84ff0e020262054c12d01330f641df408180d6114c141841700d73d3404c83ed00d601b60fb82db1f5101ae03684bf07ce01ac040830a813302a4252809906163ecc29440998826042c2fc86450ec61ae405b8413082202ec1f085f90c8a1d8c35c84a502161bac04c85610f7e0f742028533060e15b43ec84c2817717e432287630d72042c0d382a081530aa42524099821617e40d082a08103090c14384130756224409886e880db090c209898b13ca423c1f383e102d6069c16e841080d7104c7d583e7048607fc25f813108c20b743a9841080d304f41e5404387560f6a020c2b103ae0b8c174826f1ea201b403580690b6216e41a286208023010400880a90369010613f82810082010c171827105d2061c0a04043850209fc53c815f0082020472d401f87be148425e401185020b8c10c801100860cf404c4011854e0a04008827f044a14f4093401185d20b8c13d801f0132065c0084099912e3b84139401181520b8c008801904e2026422082a70502086405d817504f608bc19a9213033e0a142dc8ee1030607bc465816f0a3e1dac2e78ae91375067e1748175054e0a0410c80bb04f646b480984c1105205020bdcde31ca20672008c2e900220cb458f4171883a059e2298830818b0f4447688dd05a617cc350900f2225018e08e81010d061b64031832b0189054e7aa8d9082530e740b34115857e3fd48a8410987ea099a025c04b009a26ec25a882a81d30e4c221849c80af0064222844309a500fe0b48129007e010c07483430f1e0b940288109009e086402b811506d20ff445f81d3071e44f42a688ce821304240cf41158136074c1868d9b1b2238bc6a184af040605c42978c5502130db46cc40db88b60b0a01fc17b01b6015c01f833905ca072c2f1810881b70abc0a9403f85d2026c0bd833905ca036c81d833f007e089c08a40db844e04a4174809b02f60ce417281cd0496036c1578051067e00fc08a41cd839a054e0b28152822b094c6c98d9b1902012408a417b84ca178c0bd833905ca015c084c2e90136164c5cf8d931b360f4c07580d70662071c1218cc100920ba404d8109071e1e04604438f8272438c399426582f60ce417482e5080a059417b805704ca164c1e9895484cb07340e9859302b20ff487187690ca644f42a6851d0a220f4c1c7878a82f705940bd833905d2164c17282f703a607341578e71049a48c41328d9a85ef0bdc27e417b82520a940bd80db083201420bdc2a502520ba419c82e504960594112909302f5038623b80e107010ce60ed81650a790886130802105d20fac1728e42826f021c15a8451000a005418582d1026e251a0c8c26903d2153c86882210316038e0c8844d015e02b4071416788a612020a3c02104c2059a070c4470a29020e2a787d30dce11347a5833901060c040708037026a051a0b1c44705f9014e22681630852102c7c380ad076a0edc2468052856f14440f280cc83df00640b7851f0306282c4308a3a832b3c5c0ca9077060207bc15b44f3913a3cca268c5a10b3a376a230c6c50d221c0436086eb1f3639442308e0281ef03dc6fd42e784560a8202ec2e714e2134413e805d010d0b9e26884f305ce2b7c536819c85cf021c0fb82e689e7021c002830b0df600821e0c09b05c6262a02ec3c10aaa0174196801880bb248c51784f3033a134402e8ad10b9e3ccc3ab85ab231e261435482bb15bd155653a892280bb09ec0ca82a700b913ce2688449033913c67b991c71edd132e7768b451e2507de16d81f689671b8404e41f7931607da155c1851fee1cca129d0b1198107de2fd86030b6e16e416d82c11be23dfc1648fa50a5a07dc099803704a640fc09d82eb00c2057a129c2530396354415542978a8a0a5a22fc4cb0a6a386c2d781a713de12cc3a4845f15dd13b61068d5289cf173c4dc44db82c2059405d81d10672)))) (q (q (q (ReplayFast.packedGroup 6 0x18f47488dcf0dea274c1f189e906960b8c1ae83d91a2e026a082cde702c6365c09d8d1b1902046c082416f89e2057a074c1a700da03a42238f13092a277451a89fa81d31f5437a40e380da0f7c2ac82b503f203c470e87650e0a038c0748731065d03a60b780838bbe417404140e387be15642818507002a03a424e831d05aa420c7908ff90d96135c0ae80f4803b046429b806d0b32165c2e5811f07be03a41a580f10ab2153c0f68e1d0ec206ac21f812d20c6020c262801d04ae087407190a4823304642e58392823304647f484cf098a272437385df03160fc482e830306bd062e148811901d2020c0b7c4c51fd1046603689d28203388c17183030dce153c8bf818b0535031e53f8a3b046e24c2006c00905c60b94006844d064e0e641cf847f009e409c27e823b03a619d4259809b06d2458422e879921a2153c04382f914aa34c2006c00905ca0014006867501be06d40fa400d85620abc33a836906de0d8c06f809f06e6090c0d688970bad00260f881ef043207c40f7804f05ca00242d9800d04460054104834d06d212cc16c82dd048e4584043816f018d0036172867480130b9433a873f03de07c402781dd06d243cc17281cb021e0274795813d05b20adc1238829108e00241fa822280130b941718f2b044e08f41b58813182e002445781c080130464004809b0cda098c35886af0d0e2dec052800d0202230c64640fd9f6a086c8f880fc862306a419a89fc8447088c0324203802a026c101864f0de613146fa836503510a2e313828b0ae9030601b831106fa0fe406043f588b62f22003d225000d061e0c3800682ff15dc0bf41298252001a0a3c147000d0886110800687db44fc00340118022001a1f5c553000d0f9e26d800687230e44003437986f2001a15dc2bb000d0f867638006842f085c003437186e2001a189c313000d0986130800682e705cc003402d805a001a010c021000d06260c4800687b748440034097812e001a05cc0b9000d0b7e16f8006838b071400343bd8aee0ef2090c121000d0f4e24180068797220400343c19d56001a1a4c349000d02460488006849f093c003432d865a001a18fc31f000d0efe45c80068007000c00343b78b0a001a04cc099000d0ed642e80068337066c00343a78aee2a321d2c3eb000d0e862bb875e873b1fcc003439b8fa2001a1c7c3a5000d07460e8800686e715dc48f434da17e001a1a1c909000d0cfe52f8006867719dc00343399266001a16bc2d7000d0b161628006866b1ce400340f981f2001a199c84b000d0cc62bb9146862f15dc49d430f8aee21fa10fc21f000d0c367dd800680ef01dc003430b8aee1f7a118c231000d029e0538006860b1dbc00342e78aee1dca16dcabd000d06360c680068587141400342b7a2ca001a150d247000d0a0e8ea80068503442c00340c98192001a13fcab5000d09ee757800684e347cc003426fa3ea001a132c5771bd9097e2dd800684ab466c00342539dc2001a125c577219d02062bb8080848715dc832424191d2001a11ccec9000d08ce77a800681cf039c003422f89c6001a115c4e1000d089626f80068447161c003420d8ad2001a104c567000d08162b280068403152c00341ff8a8e001a0fbc4ef000d07d62bb83a683e30e8400341ef8736001a0eec39d000d07362bb83328393164400341b98b1e001a0d9c58d000d06a62c98006834f172c0434013889a117424285bf0852105c04d80d30cfa046c009811b034d004e4348fed0026200a0d3c0d30829067e2ea813b007e0c120ccc41b062a0ffa0c3c3cd00220bac0b2816104aa00fc1b8804f031248648998df112be05d20bfc17f000e10f4002894e82ff001c00284dc82eb0a44187416f856a0ada011c537004503a60b180e882af14dc0e4412183e2080208fc5cb04bd0266008893881031134866406b83b614f201ac34b0ac2191c3b081ab086e16842ce8034804b111c2474007802a047c035809905a202041e0898b04860b74312813104f2001c4aa89d703c614ac115816a800f11340b482b500d6178c1548053004a001c49085e50421020609089e3139a01ac2228099056a020408f81310a821c5c7c087030e0227b438e87590a9e18b410a859b1fa22552090c099026201ac1218157024a06a40908ae51f022aa2090c099023e01ac2228501024201ac4b0862d13221afc00341578132090c08f806b05a224ac48a85010e2e236438086bf0eb2001c7994127a45a04863a78e911c2e3ee208fc06b01320b4409881271402250c0928b031f022b02029c2a5024a178c226816900a6052c09080af0b79026603581270132111c5608099023e01ac22389e5080d047e0358099088e08e204cc099023e066404c811f02de05d40ab83bd14dd05d6121806b02ea0c2c791823882eb042c265824082df090c1cb86251376069c34783d5021605bc18585fb0baa044c7c78ca882df01ac79181be823f01ac119830b0b96498c08f8e9f025a02fc298862d02cf1d3c748817a823f0b6c9318fa51efe08cc18581672096459c1068377062e047c368416780d6172c7bf81671e2605ba0b3c98302ce2b4a0b7c97d1572059e12184ad034e06e42764099824e2a4404c8af702ce05bc7d981b3048626747c7893d034e08346b0416f824e28020b3c06b024e059c0b78ada82cf049c0358fc5000d) (ReplayFast.packedGroup 6 0x4c42228e5101931bf435c8287237d030e00c81c1143502160ce80c30a6a04c422282991ca21c040028759129e1afc081406f80f601bc02b806d009200dc5578085089a08841898e77003a1e62042c06d00ae2abc04280c9016a246a064c0bb003901be042806f00ae01b448d806d00ae274c04ac2a90039021602b806d130101be222805700da00dc51282e300de1d5c3aa89ef0dd6021456282a913a5021602b8891033a274c2f680570516181455d845f0ea245dc1048261098a021455b406f80ae3f3c4e985cb05522b1202bc06f00ae0254056c0bf0039025603780570092032c04a844d0626283a04ac0cb138e02b409680950c860322065c05700de0882056c06f00ae088405640c980ae01ec7ea8e8d12b902b605688df012a01bc2208543134a3fec25381a7018b08241c740ad80ae01240a2406f80de015c01b800501760074064406f812a01bc05692530ec23a94905800502c502b600284a680df177c00280570c4e18fc03792530eca1d843828ea50196116c06285ff083621ec0d8829100f600dc0bf82e30c42131429c88df00aa153c2a4917f214a0dd425180ad0529032e04a92530eca1c1400285350ab2015c02080cb0193032446f40cb889a007408085b904d5032602b807b129e02d617180ca80df001404a853500ae494c3b08ea5016a032400e806f03a503260b483a2816b02d40ce85f1012a494c3b08ea503561d8c37586b9000a015c06280c9241616642cd843900f604b44d2894f20c6042c22783dd13960c1c0ec40c9800a0bf2062c0950a6a032205ac09524a61d8475285df000a14d402b80b5018a032617e8102818b189c43d880705263dba061c005138d02fe104823905be013a02bc1bf017e015c35e819c80af06fc05f809500ae079404380c31d1a1d9438285ff07a6156429a826a818706fc04a80570c9a271a05fc9a500af0aa404a8057037e28842e580bf0ee20b440c7882e817f001402b8a210bce025405f8a1b018a1d0c3a08ea51b9e474c4ae8281245a030a062c09500ae28842e585e7017e286c31f80c5098a182c202812504e6030c17a8445092d031604a80570972030c29d8a210b96179c05f83af143502fe02b81bf012a00140088015065a0b442a883a5035205441c8806a80af001402b82a9037e0a1c04a8011065a15441d281a900d60e443b882d122da1b0435c9229237e067202bc1bf03ca17cc04a82a9000a004402b816d05a2245c0ca8ab30b9e14ec11640578552015a04ac095017e18fc2928221072502fe0028392812b0aa41c9408f84120ed2042c1ff037101ee16c803680df012401b82e305b201b415a809b191e34bc08d80d300de04b47b987150cea036460b8207018901be697814119f6438c406404985ca00de01b8049010a0f347bf819e806f0bac0208f7f0092021403683cd026600dc03d845b00de17fc7b9819880f701ec0428f730ae501ee04280e301ba018405f8519010a02541608175052617147bf8049011e0214020806d08b601ec09a4049810a0074064801105d23dfc68d8f7302be075c6cc8cc105ce01841b68049022e35541bb8fb31b2636448ae84fd01aa0c8c6a18d95032e054c01e81bd07ed03260208085003a0bac09c8c0901360054103813b01c2365a020c041242d030600281b480830214020806102d23dcc02340418082485a042c085089a3de4042c2cf1bce01b43138e9f079a0b2416581750526148c060917b010a2aac064845b07720c5418480ef0291032606082e905960f340648e9f22f60214555816102ca0d942f080e881930b2c2968e9f079a03048bd808515560b242e2817505e616e403683c307fe116a060c2cb0a46146c16482931d3e379c313814121c6196c08680790c650236008811905d50106046844d00810236174826d1f6607cc31384fd089a1214064808d0295023e027895f018101ee04781f301624694806807b1efe094209ac1eb1efe3a7c0998135006e0ee418a80bf058216e40f9862703da052c1e181cd0a1e004401883c083db0c041dc41e78af6026a0ecc56d0bfa291a0e9c1a70c5d07462e1849e83970eac09882870d921adc8df41c182620eac2f5828702161b2435b829e831709e405181930032111402e853500da00140d381031e261d3c7488e51026206fa0c0c13108c2397a051c4d30302119c05184648303134c03684c90ae205ac00c845511aa115c02e8ff71d5211920b5c557091204c429b834b07160f6437f863d0e0a1cdc91d90c9086a15f40f181e7099a4262051c60100da1324143818108b239a4797801900ba082c0b580a309a906060f180f71cd2006208fc169023d05be117822b00a1047e22683ca823b05840e8411985d20dc2082c0b91ced040e0d3862c81a3047406840658c4a01941bc40e983020d0a071c26900c103260b79216803b0074041c005044100760f6801d067e004410086e70c4e020c104833b063e03241a7806911760ce2041c6e70c4e07b400e833f060a082408184fc803b03a4036801d093a021c1ef85590726038c352859910e21d8200ec06d01d20f7c2ac8393010e07b4071834b0b92047c00e919d089a153c04183d70766105c51a83c904ca128c0ec821c81d3021c036810501d2046412489d2820b021c03682b503f2005416986cb0d9a1a1c33d81050a6a058c57c87570e9e)) (q (ReplayFast.packedGroup 6 0x2fa02ec05703ca006402985d502621af43928de308da1104146405791ae015c4d38053055200642f3918680af000451d400f8002003c00c80571196020c4ef40578002000c00780190b96015c0028125002208840c1805d0a86005413782d1137639d4002822102a90176000812500ba006202bc0010006015c4f4405d8b96031a02bc9a71f92014a021cfc91415003e00182a9001e03140218047887a014a021c00113d100a60008244801f0aa44ef4003893a0004041851f0c450006000811f0006003c05c8018801f00a4000811f0006003c03684750382235a014c5cb013e003e13c80030002047c23689d50b96000c000811f08da01b40428a69144e08dc48e40038002003c001802900860194100805300ba011c02b806f050e03da037c27909d5011e02e804700a63e9c3a78e910e2d0176029806f08920172037c06d001e09e41c6405d808e0004014804300ca014c7d3875700da07fc1008011001e09e44828a6b04060b1a023c0010172003c13c805c8087010c001800100da02e4007827900ba42c4029844300a6199c0bd80470e0213ac3ac8fa6808f014c0bd87030e021c743ac8fa709b239841c6404385ca00a2016c449249a3e9a014c00100220fb41cd90b1005202640ff81f106da0f8408e80468053000400883ed2162094c2db85a9000601b403780290a1a0efc017802d008d00be86282ea805300041f680110736094c0378053216216dc2d480030086438c1b68029035200bc829802d01a9010e00083ed055500b601f83ce805300041f690b1000645ec3bd40038002004405c862505420b7479c85a90b6e180407c836d000602640d4824d039e023c86c8f58801f014c0008205005207fc2ef809907aa01b4312800f07ce049410a8271020a025c85880090c960742007c001001e02e4036808d00520044137802d059a242a016c3ab01923cea014c001017201b40078053005a08040468043011200a4264820b09a900a600080b900da0f5404683ab00a63cec37f810b019a242c16390b10c0201cc01440cd90ea1a042e785a68087000405c806d011a042c2fc8053080a010a046c46502a21a045094089800202e40078261010d00b600080b9002208140d981c9068a01bc39f82a1005a4422037c001002208140d981c9068a02e43009108801342c4004402d8c020004312836506c237d42e88179076d003e00785cb013d003e000801100da03340e080531e7a1bf43759009060e003c1298089132a16e40a884f7052e03c423e80a7011a46b4153802d1a460f02007c0d10002004403680cd0382014c79e86fd0dd6402418387030e3a04c416e864b00de003c3a98085050a46b40a88173052e174427b40d1800201b406681c100a60e6c327806f001e13dc042829702a1033620485eb09ea042c02180528113000410282390461021600082ba808b0e2c0684001802a001431f806d00020212007c1c101e1000613c800f0112062c35f80cd00020a644a881cb129500060368571000226d2013c15b063100067a18fab0bf600040368625013e1724273811305ca268c02291cf093e042c1b68026819b09e40c9806d136e27540e589a6814b11240294089832609e40078089014a182429a84450262059c08140a58c1214d422281030eae1d3c3ac863d0e0a3a443868235088a01b42e5853503f2203c405805302f60e2c10988b72192022c235855b02ae0294279867909ae03d2044c2ff00a5015e0f081e30709003e13c8057001e021a02bc06d00ae03340858fab05c61afc2fd80d30002189404d85d502260b9431082b1055e3aa4014836d068a464c028849f01ca2f840448829034a32a2069c06d01b5015e06c83d6801f01b402b800f01b2034c06dc1930a39003e0368603001e39a428e400f80a601b402b85cb10f21d3c74887570e0a11740d18717001e0ef44dd40d381a61d64386805300da015c224838b2455036647082d11369034e03680531f4e015a04fcf1300a501f61c5805280273e5404f812b002600fc6cc82e300fa11340068480813f004c01f8001084e10ac30f82af1f2a19d404f864101b501f6000825d1bb2036a009c03f0002116c237801321ea0512009c00108b611c401f8429084a034c06c877b02860b8c03e81db0025036621280d30852001413b90270025034e002902701a5035606a863501b208fc1ab8bda81b3053442140d59a262f941ab8d1481a70dfc194815f03cd032e326892c818711442168423038211e2051c26901f9021602b800507bd019e79e84d880af064c13c805300ce11b4275838d050e015c13c806709b20e340c9846d00a60b744ca816b085d019e0c980530a6e021427a88d71e7a019c37f870308ca1c747d585a300dd021602981930696021423a806701460aa425e40858bf2042c1088b4524c101be16e847c80af078c07b405380a60eb4042819d00ae014c1fd806d037e01bc22581810382078c26986bf0775021602b805304f20fea037c05700a60fec0c9811e80a701bc042816900a6235408f405382d206fc02b89d305522b1451285ed245200140299243132e004448d840b025a483c168900d13fa0a8c0d0824e810b01bc0428057155e06fc02b89d30d02246c2228a25024a049c55b408580de06fc13c819d010a02e40618681019628840a88359098a0712065c06f037e) (ReplayFast.packedGroup 6 0xcb40468551035211340a28405098a04b43088f0f1031003e1548072800b0014007801b00e5003e0028013003602ac007825903be156c00b80bb000609d4029400f800a003c00d8056802701ec007801b000a035400a400f800a006c00980d90046000c01380cd00da140409880ab00a6037407b871706963e0428486ff072a153c0074013802e004c2ff80230006006c03d80530156156c1c58535002e22dc45a84050e5e17543e0857c8027004c00d80c68027004c013c0a5006d004e00985350c5a1d3c748802300063cf4029401387aa009c0098002804f173c002801b00a6003c2a785990a6a22d41c58f3d0e5e1b7c37f80a10c7a3ebc8a080ab05ea156c85083f0804700bc00b401b8072006c023803724a61d9438284ff0dc61c042ac803b0be6010425b84ab008a014c29b834b071605dc3be83d92106008c1ae8ff9103a0cac268812f038e07f4013404580ea005a020c037007202a400b403b89fe1c0401d84f4807300dc27f8701007200ee38b80528073006c0238037071a23940294037802e000c017c169005d006e00b80490036000c017c1710027005c00980b68037006c012c34b00a5006e92987650e0a005c2ea801b0bfe106c31084c52106014a00dc02509fe1b8c929876508ba00dc1718049008e15640598065171611048ce8053070614dc1c5835d0142006a012c07b02fd005e00b8047005d005e002802f0a6a005c0d3802500f600e403680cd007608dc2f680570322014c00784cf0c1a1d243a183551d4a040a01dc55700de28d40e080c6804b005c012801d00ae010405a80aa804b03bc01780870156014c2e5855b03c604c4012403981c602e2017c02f000a007a017c005003a005c0178169141d00be226801780c600e40018017005e0db401d822700fa017a01dc039005e0db40318017027604fc0498003019200fc6798c091b2a32040228d92805f005c174809b00c604ec09f8093002a00bc064803f19e630246ca8115190100be0318017027e024c00a8441000a028c04380d50492007a00bc09300c600e40178017093e061485882e301920fcc0a0803b0182020201dc4bb0062107a00bc039000600bc1b6837700fa022c5db8d271b52231c113815b02ba01341f783b121620bec09180311b6a1e9c1ea85b10bc603fc1598d5d064a00ec6de81bb002d00be049801500c600e4001813d1ee602741b6802f044e014c1c58c11190e3324693902b02ba1a246c986b305c6091c04d8d5d040e02f2017c0c900c200ba04ecf730006014c1c58005065206d473b81f48127000c03d8049000a06d473b805303ea0e2c0458f731e560ca2045cd27118e33d4084864880c700e4059808b0006014c1c5803907aa030c6dc80e504960e9c206836506da0c5c6d08dc91b5a370403186c31cb61392031c13919f2322c07980628117000c029838b0a6e00e4045815902ca0ba404d809307aa030c6dc8bc1182a11ac1b2836d06160c3c067870b1b5a31846e48da1038e15e41a987750e421b6c11481fd0d69024e05980388117030c0018053071600e46dc808b06da1392045c03906da3dcc361403981be022c0018053071636ec20680391fda024a01cc00300a60e2c6dd840d0026370c04e816505d20e841858038813b044404e40df8006014c1c58dbb01ea03c407a820f03ea037c7b9867481eb083c19840f199f6000c029838b1b7634bc0a78c6501be083c0fa4093801a3662045c00300a60e2c6dd80e504960c5c896800300a60e2c6dd80e503ea0cdc6d783171b860e9c6e5824b1b4634bc156813d012633ec64790b101e60f54031405f85d204fc09d809b182233d4643801501160afc15c867900be452a061c0030886014a000c001018503be000853e81d30004178404b8002012a00fc001003d038e000813681c3000413940dd80020f8a06dc001051d036600086648017000400540d580021442069c001241d034600084fa819b00044d840c980020b82063c00113b902e60008a948167000422d40ab8002256a04fc001142d02660008826812f000423c409580021142048c0010861023e000842c811b0004211408980021082042c00107d101ce00083de80df00044fd406d8002270a02bc00111d901560008946808700043c6401980022a0a007c00113e5000e02980550032003c00185cf10f21d3c6e78ff30002010c036822113d1010e029800100ae29fc021800280ab015c15489b700a6000415489e900da01bc112807b036e0aa40078493056207dc048861f104205f42ea8617036201540c681f1098a254c1a580e705de01cc1d98ecb13c101ce000856100da082400780030a76121c22d80ab0bde0dec3b28ddd060e27bc258892880df000403680e70baa061c177801100e206a422d800c80db000402b806d08ea011c53f406d80da01cc037838080e7000403688d7001e01ec21d848b0ab238743b289ef098e1244727803705c6012412c8713227606840598e7105da118c74282891a0d01be04a849c80db000403d8047131e156c029824500da24c404a89e880db0d2c00781df06a101960008013021d015e000805700a6122c00781311f010176153821680af015c14382b5001e079400c82a900ba173c032851d1eee014c2238f5315d23f2c48e86b70482041c494406580ba003c2e7805703ca00640298447145a))) (q (q (ReplayFast.packedGroup 5 0x6b43c7827f05b606cc28b8007002e006c18880b100563dbc24f401b825610cc0a08f73001a0f9406d8527078a052a00bcf2b2381001e0028011000e0db4806800d21d60502009c0050022006c0d480130666005a00dc61f0025005e0f8804e802700142ea80110026002c00b816102ca0f3c0c4833d009d005e00280130016175407380110006005c03c85c700360c3427480b309520ddc39d80ed00d2127a00dc00503e1005e00181fb016613a400282c4802700140018013055a23dc05981f103f5004e00285d5002205840b2818905ae016c027400f80a600140018001003613fc38080170baa039c00983d9025a003c20d80eb016600fc1338472801f0ac4002800111ca13fc380877d0b4a17541ce850b001e1d8c35c83a901ce171c1e38001004613ac14e8066804717fc03f80708037001400b85d501ce0004001807b09fe1c04029877d11ca1c5c1d4838d0bfe106c120807113760ac42628402802f001400180530026006c011800109fe1c041ec812d0dc6004404d8015004e007483181a5108e294402c802905b6005c289821e805306d473b83212382127a00bc005035206cc1c38016804f001400180530026006c011801101920baa011c005000213fc38087170e1a110c0ac8049072e11ac01a838706ce082412a401b800213fc380871700f612f200bc5312191004e00280110026005c0b28218802f001400880030442000427f870105d6032402e80530e2e1df41ec84f50b3a16940968e8d23821d8c845849e8027001419980e1067a0d040d4400f8002387473984f68003001400780c50036022400b808f0002014c002807b0122004c042800f052e000c0a380728003005c000401b800a0044137800e802f001400780170506022200bc005001e07fc00b84c500363d2a00bc017002602140ef81e1012201ec0464017800a014c1a58013010a003c04b80770006008c2af80168047001400780770006004c04285450912025c6eb871b0ea2005a00dc0050026021400780530a8a0bd400881ff012e082403b81b9000600a41c3834b06b61b8c3f48017812201ec105808c802701cc092800f800a003c009801702ca012406482090461005e009800f000a004417580bf003a0322009c0050026003c100820d21a20b0c05f82df03aa13e41d98605063601740d784a0802700140078201002608347d781e921a202bc13d82c305be03a40ea805100ba048c1ed90cb016604845a885ac80270014009808d0122078c047800f012e0f6c0c0800280270014056800f81a2003c04a85cd00e6021404b80130006020c046820b00a5004e0028011012e02542f681690442) (ReplayFast.packedGroup 4 0x1c243838ea51b9e3ccc2cb8644801700140ac834d04aa0e1c12d846b0cc2040a004c00f04fa00140048007009205940b08159001e00440298003089208240098397006a001405c8fa7005a1d541c386d703520d240b780191eda26ea004c0050022026c003804902ca05840ac800f00a6150400184490412004c113827d0012002c1c380d7071206a41a484c502de26ec02585f7001a02e404c8019102a1bcc2078f2c801b3ff449b8a8080171124016846b01722bec3834009801e09f400380490026003c00180530a8211245098937013d001e00280110026001c00481ef03520d0407081b48013001400882eb0016003400280b300110036002800b001e004c13081a7070e004402980030892003400e801501363cc43ab874f0c7a373c00b81511d1a015a00bc20705790036002800b001e004c130800700220bac0298017001a0d941b0850f019216cc2f2825f002a069c2a08003089208b406a4017800a002c0f8826100a60824007800306420d3400a8a6d01a9002e003800311ee13a40028013002208240e481ff0352076c27c8517001602cc73880310c75001e002801105d608240098333025610cc00381a90392095403581ff20a239c418d8d23014e39dc24c80c8800f00140088013066604ac21983b305d6082413081f105ee)) (q (ReplayFast.packedGroup 3 0x1e001844d00160014001800d065a06a458f8347054a008417580c9041a066c01940018016000c002800d0002008406980050006002c006800100420cb40d48b1f068e0a94106819b000e0e94035839101f50006004800100f6007a000c00709ba002c001800d000a00042b0802507b608cc09483d10a6207fc1eb832f0be2121c6ee400d82d2000a005c0050021002600283130005001e2268003800a004c008800f0006082402984490a82001c0ac816102ca012404d8009001600341c380d7071206a41a484c502de169c3798887007a070c3a787591b9e1c3423480cb00aa010c2078e4c801b1124016846b00aa) (q (ReplayFast.packedGroup 1 0x1314226800908f62c7c0d3808715d6101484e400f801a00040038003000a113400481a7010e07741f5847b163e014c26280c7080a3bb42f5909b0df9) (ReplayFast.packedGroup 0 0x1600340018007000a000400781dd0352)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28223 : (runProg 6 (evenMask 217) (s28223,get4 s28223 0) p28223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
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
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  intro h15 h26 h31 h45 h47 h64 h74 h78 h91 h92 h94 h96 h102 h103 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s28223 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4364 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1084,(R Z5414 u26 26),Z1084,Z1084⟩,⟨Z2240,(R Z6826 u47 47),Z2240,Z2240⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z172 68),Z4666,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1228 96),Z5574,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2504 u128 128),(R (R (R (R Z7144 u31 31) u64 64) u74 74) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3385⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5101 u91 91),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u106 Z1746 106),Z5857,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2724 53),Z7421,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3739⟩,⟨⟨(R Z885 u26 26),(R Z5257 u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u103 Z2027 103),Z6426,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2883 u64 64),(R (R (R Z7747 u64 64) u94 94) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4178⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4414,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1126 u94 94),(R (R Z5451 u91 91) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2276,(R Z6908 u31 31),Z2276,Z2276⟩,(R Z3099 u128 128)⟩,⟨⟨Z228,Z4694,Z228,Z228⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5677 u102 102),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2601,(R (R Z7201 u64 64) u128 128),Z2601,Z2601⟩,Z3498⟩,⟨⟨(R u68 Z577 68),Z5161,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u4 Z1822 4),Z5978,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3799⟩,⟨⟨Z917,Z5312,Z917,Z917⟩,⟨(R u103 Z2066 103),(R (R Z6626 u64 64) u128 128),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2926 57),(R (R Z7814 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4230⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4500 u102 102),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1165,(R Z5496 u91 91),Z1165,Z1165⟩,⟨Z2348,(R (R Z6970 u64 64) u128 128),Z2348,Z2348⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R Z328 u79 79),Z4720,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1484,(R Z5704 u102 102),Z1484,Z1484⟩,⟨Z2663,(R (R (R Z7264 u31 31) u64 64) u128 128),Z2663,Z2663⟩,Z3593⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),Z5188,(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R u68 Z1860 68),(R Z6146 u74 74),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3858⟩,⟨⟨(R u4 Z980 4),(R Z5338 u26 26),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z2167 106),(R (R Z6697 u64 64) u128 128),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2942 121),(R (R Z7845 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4268 u26 26) u102 102)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4614,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1203 u32 32),(R Z5528 u102 102),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2467,(R (R Z7033 u64 64) u128 128),Z2467,Z2467⟩,Z3331⟩,⟨⟨(R u68 Z371 68),(R Z5079 u26 26),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5816,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2698,(R Z7334 u31 31),Z2698,Z2698⟩,Z3675⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5218 u91 91),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u103 Z2005 103),(R (R Z6290 u64 64) u128 128),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2821 53),(R (R Z7629 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3882⟩,⟨⟨(R u53 Z1032 53),(R Z5398 u26 26),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2217,(R (R Z6763 u64 64) u128 128),Z2217,Z2217⟩,(R u121 Z2981 121),(R Z4312 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4376 u102 102),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1091,(R (R Z5419 u91 91) u102 102),Z1091,Z1091⟩,⟨Z2248,(R (R (R Z6855 u31 31) u64 64) u128 128),Z2248,Z2248⟩,Z3052⟩,⟨⟨(R u1 Z176 1),Z4671,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1251 57),Z5579,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z7166 u64 64) u74 74) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3417⟩,⟨⟨(R u15 Z499 15),Z5109,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1787 u39 39),Z5863,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2729 53),(R (R Z7433 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3759⟩,⟨⟨Z895,Z5294,Z895,Z895⟩,⟨Z2041,Z6470,Z2041,Z2041⟩,⟨Z2904,(R (R Z7763 u47 47) u94 94),Z2904,Z2904⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4418,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1132,(R Z5475 u91 91),Z1132,Z1132⟩,⟨(R u106 Z2281 106),Z6920,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3158⟩,⟨⟨(R Z254 u14 14),Z4702,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 (R u92 Z1433 92) 96),(R Z5689 u102 102),(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨Z2610,(R (R Z7226 u64 64) u128 128),Z2610,Z2610⟩,Z3538⟩,⟨⟨(R u68 Z590 68),Z5173,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1831 4),Z6022,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3808⟩,⟨⟨Z940,(R (R Z5321 u26 26) u91 91),Z940,Z940⟩,⟨Z2083,(R (R Z6650 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u121 Z2930 121),(R (R Z7822 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4238⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4508 u102 102),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1173,(R Z5500 u91 91),Z1173,Z1173⟩,⟨Z2362,(R (R Z6981 u64 64) u128 128),Z2362,Z2362⟩,(R (R (R Z3237 u31 31) u47 47) u61 61)⟩,⟨⟨(R u4 Z340 4),Z4728,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1496 u94 94),Z5799,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2668,(R (R Z7282 u64 64) u128 128),Z2668,Z2668⟩,Z3599⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u94 94),Z5192,(R (R u78 (R Z703 u74 74) 78) u94 94),(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,⟨Z1871,(R (R (R Z6168 u64 64) u74 74) u128 128),Z1871,Z1871⟩,⟨(R u117 Z2781 117),(R Z7575 u47 47),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3862⟩,⟨⟨(R u68 Z999 68),(R (R Z5357 u26 26) u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2183 106),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2946,(R (R Z7851 u64 64) u128 128),Z2946,Z2946⟩,(R Z4292 u26 26)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4649,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1210 96),Z5552,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z7038 u74 74),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3341⟩,⟨⟨(R u68 Z378 68),(R Z5085 u26 26),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 (R u92 Z1649 92) 96),Z5841,(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨Z2704,(R Z7362 u31 31),Z2704,Z2704⟩,Z3718⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5228,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u103 Z2010 103),Z6318,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2836 117),(R (R Z7649 u47 47) u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3886⟩,⟨⟨(R u117 Z1053 117),(R Z5402 u26 26),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2223,Z6788,Z2223,Z2223⟩,(R u57 Z3001 57),(R Z4334 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4388,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1105,(R Z5427 u91 91),Z1105,Z1105⟩,⟨(R Z2264 u42 42),(R (R Z6873 u64 64) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u65 Z207 65),Z4678,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1279 121),Z5583,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7172 u64 64) u74 74) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3465⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5131 u102 102),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u103 Z1792 103),Z5868,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R (R Z7452 u64 64) u94 94) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3775⟩,⟨⟨Z903,Z5299,Z903,Z903⟩,⟨Z2047,(R (R Z6490 u64 64) u128 128),Z2047,Z2047⟩,⟨(R Z2909 u128 128),(R (R (R Z7781 u31 31) u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4480 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,(R Z5479 u91 91),Z1148,Z1148⟩,⟨Z2287,(R Z6937 u31 31),Z2287,Z2287⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z277 u102 102),Z4710,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u96 (R u92 Z1439 92) 96),(R Z5694 u102 102),(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨Z2634,(R (R Z7237 u64 64) u128 128),Z2634,Z2634⟩,Z3547⟩,⟨⟨(R u45 (R u15 Z615 15) 45),Z5177,(R u45 (R u15 Z615 15) 45),(R u45 (R u15 Z615 15) 45)⟩,⟨(R u4 Z1837 4),Z6038,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,(R (R Z7488 u64 64) u128 128),Z2753,Z2753⟩,Z3828⟩,⟨⟨(R Z964 u91 91),(R (R Z5326 u26 26) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u57 (R u45 Z2102 45) 57),Z6666,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u121 Z2934 121),(R (R Z7832 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4246⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4596,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1179,(R Z5505 u91 91),Z1179,Z1179⟩,⟨(R u106 (R u78 Z2393 78) 106),(R (R Z7006 u31 31) u47 47),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u4 Z347 4),(R Z5058 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1509,Z5804,Z1509,Z1509⟩,⟨Z2678,(R (R Z7289 u64 64) u128 128),Z2678,Z2678⟩,Z3613⟩,⟨⟨(R u15 Z710 15),(R Z5199 u26 26),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6224 u47 47),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2788 117),(R Z7597 u31 31),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3874⟩,⟨⟨(R u68 Z1008 68),(R (R Z5361 u26 26) u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6725,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,(R u121 Z2973 121),(R Z4301 u26 26)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4654,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1217 96),Z5556,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2485,(R (R (R Z7052 u64 64) u74 74) u128 128),Z2485,Z2485⟩,Z3355⟩,⟨⟨(R u1 Z389 1),(R (R Z5090 u91 91) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1700 65),Z5845,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2710,(R Z7368 u31 31),Z2710,Z2710⟩,Z3726⟩,⟨⟨(R u1 Z814 1),Z5232,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z2014 103),(R (R Z6348 u64 64) u128 128),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7672 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z4134⟩,⟨⟨(R u117 Z1062 117),(R Z5406 u26 26),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2230,Z6793,Z2230,Z2230⟩,(R u57 Z3011 57),(R Z4346 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4406,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1121,(R (R Z5445 u91 91) u102 102),Z1121,Z1121⟩,⟨(R u106 Z2270 106),(R (R Z6883 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u92 Z3088 92)⟩,⟨⟨(R u65 Z214 65),Z4686,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u92 Z1329 92),(R Z5673 u102 102),(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨Z2582,(R Z7193 u31 31),Z2582,Z2582⟩,Z3471⟩,⟨⟨(R u4 Z555 4),(R Z5136 u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1805,Z5872,Z1805,Z1805⟩,⟨(R u117 Z2740 117),(R (R Z7458 u31 31) u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3784⟩,⟨⟨Z913,Z5307,Z913,Z913⟩,⟨(R u103 Z2061 103),(R (R Z6590 u31 31) u47 47),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u57 Z2917 57),(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4218⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4492 u102 102),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1155 u31 31),(R Z5492 u91 91),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R (R (R u45 Z2318 45) u47 47) u61 61),Z6944,(R (R (R u45 Z2318 45) u47 47) u61 61),(R (R (R u45 Z2318 45) u47 47) u61 61)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R Z304 u39 39),Z4714,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5698 u102 102),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2659,(R Z7259 u31 31),Z2659,Z2659⟩,Z3575⟩,⟨⟨(R u78 Z680 78),Z5181,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u68 Z1853 68),(R (R Z6098 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2757 53),(R (R Z7500 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3835⟩,⟨⟨(R Z969 u91 91),(R Z5334 u26 26),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 Z2123 121),(R Z6678 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2938 121),(R (R Z7839 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4254 u26 26) u91 91)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4606,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1186,(R Z5523 u102 102),Z1186,Z1186⟩,⟨(R u103 Z2444 103),(R (R Z7021 u64 64) u128 128),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3317⟩,⟨⟨(R u68 Z361 68),Z5069,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1581 96),Z5812,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2690,(R Z7298 u31 31),Z2690,Z2690⟩,Z3642⟩,⟨⟨Z758,(R Z5206 u26 26),Z758,Z758⟩,⟨Z1939,Z6234,Z1939,Z1939⟩,⟨(R u53 Z2808 53),(R (R Z7617 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3878⟩,⟨⟨(R u68 Z1015 68),(R Z5387 u26 26),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2210 u47 47),Z6750,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 Z2977 121),(R Z4306 u26 26)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4661,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1222 96),Z5568,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2498,(R (R (R Z7106 u64 64) u74 74) u128 128),Z2498,Z2498⟩,Z3375⟩,⟨⟨(R u65 Z428 65),(R Z5097 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1735,Z5850,Z1735,Z1735⟩,⟨Z2716,(R (R Z7394 u64 64) u128 128),Z2716,Z2716⟩,Z3733⟩,⟨⟨(R u65 Z849 65),(R Z5251 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z2023 103),(R (R Z6398 u64 64) u128 128),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2866,(R Z7685 u47 47),Z2866,Z2866⟩,Z4164⟩,⟨⟨Z1076,(R Z5410 u26 26),Z1076,Z1076⟩,⟨Z2236,(R Z6803 u47 47),Z2236,Z2236⟩,(R u57 Z3015 57),(R Z4356 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4366 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1087,(R Z5415 u26 26),Z1087,Z1087⟩,⟨Z2241,(R (R Z6828 u64 64) u128 128),Z2241,Z2241⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z173 68),Z4668,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1231,Z5576,Z1231,Z1231⟩,⟨(R Z2505 u128 128),(R (R (R Z7151 u64 64) u74 74) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3412⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R Z5103 u102 102),(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R u106 Z1752 106),Z5859,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2725 53),(R (R Z7422 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3741⟩,⟨⟨Z887,Z5281,Z887,Z887⟩,⟨(R u103 Z2028 103),Z6430,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2885 u64 64),(R (R (R Z7753 u64 64) u94 94) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z4181⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4415,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1127 u94 94),(R (R Z5452 u91 91) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2278,Z6910,Z2278,Z2278⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z244,Z4696,Z244,Z244⟩,⟨(R Z1367 u31 31),(R Z5678 u102 102),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2602,(R (R Z7214 u64 64) u128 128),Z2602,Z2602⟩,Z3501⟩,⟨⟨(R u92 (R u68 Z580 68) 92),Z5162,(R u92 (R u68 Z580 68) 92),(R u92 (R u68 Z580 68) 92)⟩,⟨(R u4 Z1825 4),Z6006,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),Z7472,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3801⟩,⟨⟨Z922,(R (R Z5313 u26 26) u91 91),Z922,Z922⟩,⟨Z2073,(R (R Z6628 u64 64) u128 128),Z2073,Z2073⟩,⟨(R u57 Z2927 57),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4232⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4502 u102 102),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1167,(R Z5497 u91 91),Z1167,Z1167⟩,⟨(R u45 Z2350 45),(R Z6973 u31 31),(R u45 Z2350 45),(R u45 Z2350 45)⟩,(R (R (R Z3233 u31 31) u61 61) u64 64)⟩,⟨⟨Z334,Z4722,Z334,Z334⟩,⟨Z1485,(R Z5705 u102 102),Z1485,Z1485⟩,⟨Z2665,(R Z7269 u47 47),Z2665,Z2665⟩,Z3594⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z5189,(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R u68 Z1862 68),(R Z6150 u74 74),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),(R (R (R Z7538 u31 31) u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3859⟩,⟨⟨(R u4 Z982 4),(R Z5339 u26 26),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z2173 106),(R (R Z6698 u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2943 121),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4278 u26 26)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4616,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1205,(R Z5529 u102 102),Z1205,Z1205⟩,⟨Z2469,(R Z7034 u47 47),Z2469,Z2469⟩,Z3333⟩,⟨⟨(R u68 Z372 68),(R Z5081 u26 26),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 (R u92 Z1637 92) 96),Z5838,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2699,(R Z7340 u47 47),Z2699,Z2699⟩,Z3677⟩,⟨⟨(R u78 Z797 78),(R Z5220 u91 91),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u103 Z2007 103),(R (R Z6292 u64 64) u128 128),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2833 117),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3883⟩,⟨⟨(R u53 Z1038 53),(R Z5399 u26 26),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2220,(R Z6770 u31 31),Z2220,Z2220⟩,(R u121 (R u106 Z2982 106) 121),(R Z4314 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4385,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1093,(R Z5424 u91 91),Z1093,Z1093⟩,⟨Z2249,(R (R Z6862 u64 64) u128 128),Z2249,Z2249⟩,(R Z3073 u64 64)⟩,⟨⟨(R u1 Z180 1),Z4672,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1268 121),Z5580,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z7169 u64 64) u74 74) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3418⟩,⟨⟨(R u15 Z512 15),Z5112,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1788 u39 39),Z5864,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2731 53),(R (R Z7444 u31 31) u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3761⟩,⟨⟨Z897,Z5295,Z897,Z897⟩,⟨Z2044,(R Z6481 u47 47),Z2044,Z2044⟩,⟨(R Z2906 u128 128),(R (R (R Z7765 u64 64) u94 94) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4419,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1135,(R Z5476 u91 91),Z1135,Z1135⟩,⟨(R u106 Z2282 106),(R Z6923 u31 31),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3177⟩,⟨⟨(R u78 Z256 78),Z4704,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u92 Z1435 92),(R Z5690 u102 102),(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨Z2611,(R Z7229 u31 31),Z2611,Z2611⟩,Z3539⟩,⟨⟨(R u92 (R u68 Z592 68) 92),Z5174,(R u92 (R u68 Z592 68) 92),(R u92 (R u68 Z592 68) 92)⟩,⟨(R u4 Z1833 4),(R (R Z6026 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),(R (R Z7485 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3823⟩,⟨⟨Z944,(R (R Z5323 u26 26) u91 91),Z944,Z944⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R Z6652 u64 64) u128 128),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2931 121),(R (R Z7826 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4240⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4510 u102 102),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1176,(R Z5501 u91 91),Z1176,Z1176⟩,⟨(R u106 Z2386 106),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3256⟩,⟨⟨(R u4 Z341 4),Z4730,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1497 u94 94),Z5800,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2671,(R Z7284 u47 47),Z2671,Z2671⟩,Z3601⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R Z5193 u26 26) u91 91),(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z6170,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2783 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3866⟩,⟨⟨(R u68 Z1002 68),(R (R Z5358 u26 26) u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 (R Z2184 u74 74) 106),(R (R Z6710 u64 64) u128 128),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u57 Z2947 57),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4294 u26 26)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4650,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1212,Z5553,Z1212,Z1212⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z7044 u31 31) u74 74),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3351⟩,⟨⟨(R u68 Z379 68),(R Z5086 u26 26),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5842,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2705,(R Z7364 u31 31),Z2705,Z2705⟩,Z3719⟩,⟨⟨(R u96 Z803 96),Z5229,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u103 Z2011 103),Z6326,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2843 117),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4122⟩,⟨⟨(R u117 Z1056 117),(R Z5403 u26 26),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2224,(R Z6790 u47 47),Z2224,Z2224⟩,(R u57 Z3002 57),(R Z4336 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4394,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,(R Z5428 u91 91),Z1108,Z1108⟩,⟨(R Z2266 u42 42),(R (R Z6877 u64 64) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u65 Z208 65),Z4682,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1280 121),Z5584,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2560,Z7173,Z2560,Z2560⟩,Z3467⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5132 u102 102),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u103 Z1796 103),Z5869,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 Z2737 117),(R Z7453 u31 31),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3776⟩,⟨⟨Z905,Z5301,Z905,Z905⟩,⟨(R Z2052 u39 39),(R (R Z6492 u64 64) u128 128),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2910 u128 128),(R (R (R Z7786 u31 31) u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩,Z4198⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4486 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1151 u31 31),(R Z5488 u91 91),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2293,Z6940,Z2293,Z2293⟩,(R Z3183 u61 61)⟩,⟨⟨Z281,Z4711,Z281,Z281⟩,⟨(R u92 (R Z1444 u91 91) 92),(R Z5695 u102 102),(R u92 (R Z1444 u91 91) 92),(R u92 (R Z1444 u91 91) 92)⟩,⟨Z2635,(R Z7251 u94 94),Z2635,Z2635⟩,Z3548⟩,⟨⟨(R u78 Z631 78),Z5178,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u4 Z1838 4),Z6042,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),(R Z7491 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3829⟩,⟨⟨Z966,(R (R Z5328 u26 26) u102 102),Z966,Z966⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6669 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2935 121),Z7835,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4598,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1180,(R Z5506 u91 91),Z1180,Z1180⟩,⟨(R u103 Z2432 103),(R Z7007 u31 31),(R u103 Z2432 103),(R u103 Z2432 103)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u4 Z351 4),Z5059,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),Z5807,(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨Z2679,(R Z7290 u47 47),Z2679,Z2679⟩,Z3620⟩,⟨⟨(R u15 Z716 15),(R Z5201 u26 26),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1931,Z6226,Z1931,Z1931⟩,⟨(R Z2805 u102 102),(R Z7601 u31 31),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3875⟩,⟨⟨(R u92 (R u68 Z1010 68) 92),(R (R Z5362 u26 26) u102 102),(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨(R u106 (R Z2188 u74 74) 106),(R (R Z6730 u64 64) u128 128),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,(R u121 Z2974 121),(R Z4302 u26 26)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4656,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1218,Z5557,Z1218,Z1218⟩,⟨Z2487,(R Z7077 u74 74),Z2487,Z2487⟩,Z3357⟩,⟨⟨(R u1 Z392 1),(R Z5093 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1706,Z5847,Z1706,Z1706⟩,⟨Z2713,(R (R (R Z7369 u31 31) u64 64) u128 128),Z2713,Z2713⟩,Z3727⟩,⟨⟨(R u65 Z840 65),Z5233,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z2018 103),Z6350,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2847 117),(R (R Z7677 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4142 u102 102)⟩,⟨⟨(R u117 Z1064 117),(R Z5407 u26 26),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2233,(R Z6797 u31 31),Z2233,Z2233⟩,(R u57 Z3012 57),(R Z4350 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4408,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1123 u94 94),(R (R Z5447 u91 91) u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u106 Z2271 106),(R (R Z6892 u31 31) u74 74),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u92 Z3093 92)⟩,⟨⟨(R u65 Z218 65),Z4688,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5674 u102 102),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2585,Z7197,Z2585,Z2585⟩,Z3472⟩,⟨⟨(R u4 Z557 4),(R Z5137 u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u103 Z1808 103),Z5954,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2741 117),(R (R (R Z7460 u31 31) u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3786⟩,⟨⟨Z914,Z5308,Z914,Z914⟩,⟨(R u103 Z2062 103),(R (R (R Z6597 u31 31) u64 64) u128 128),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2918 57),(R (R (R Z7796 u31 31) u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4220⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4494 u102 102),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1158,(R Z5493 u91 91),Z1158,Z1158⟩,⟨(R (R (R u45 Z2319 45) u47 47) u61 61),(R (R Z6945 u64 64) u128 128),(R (R (R u45 Z2319 45) u47 47) u61 61),(R (R (R u45 Z2319 45) u47 47) u61 61)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨Z310,Z4715,Z310,Z310⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5701 u102 102),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2660,(R Z7261 u31 31),Z2660,Z2660⟩,Z3577⟩,⟨⟨(R u78 Z682 78),Z5182,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u68 Z1854 68),(R (R Z6100 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),(R Z7509 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3837⟩,⟨⟨Z970,(R Z5335 u26 26),Z970,Z970⟩,⟨(R u121 Z2125 121),Z6682,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2939 121),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4256 u26 26) u91 91)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4608,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1192,(R Z5525 u102 102),Z1192,Z1192⟩,⟨(R (R Z2450 u79 79) u109 109),Z7023,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3321⟩,⟨⟨(R u68 Z365 68),Z5071,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1583 96),Z5813,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2693,(R Z7304 u47 47),Z2693,Z2693⟩,Z3649⟩,⟨⟨(R u15 Z765 15),(R Z5207 u26 26),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1945,Z6270,Z1945,Z1945⟩,⟨(R u53 Z2810 53),Z7619,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3879⟩,⟨⟨(R u92 (R u68 Z1016 68) 92),(R Z5388 u26 26),(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨(R Z2212 u47 47),(R Z6755 u31 31),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u121 (R u106 Z2978 106) 121),(R Z4307 u26 26)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4662,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1223 96),Z5569,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2501 u128 128),(R (R (R Z7117 u64 64) u74 74) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3376⟩,⟨⟨(R u65 Z430 65),(R Z5098 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1736 u42 42),Z5851,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2717,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2717,Z2717⟩,Z3735⟩,⟨⟨(R u65 Z851 65),(R Z5252 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z2024 103),(R (R Z6400 u64 64) u128 128),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2878,(R (R (R Z7686 u47 47) u64 64) u128 128),Z2878,Z2878⟩,Z4166⟩,⟨⟨Z1077,(R Z5411 u26 26),Z1077,Z1077⟩,⟨Z2237,(R (R Z6805 u64 64) u128 128),Z2237,Z2237⟩,(R u121 Z3026 121),(R Z4358 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4368 u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1088,(R Z5416 u26 26),Z1088,Z1088⟩,⟨Z2242,(R (R Z6845 u47 47) u94 94),Z2242,Z2242⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z174 68),Z4669,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1235,Z5577,Z1235,Z1235⟩,⟨(R Z2506 u128 128),(R Z7153 u74 74),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3413⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),Z5106,(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R Z1761 u102 102),Z5861,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2726 53),Z7428,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3756⟩,⟨⟨(R Z888 u26 26),Z5282,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u103 Z2029 103),Z6442,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2891,(R (R (R Z7758 u64 64) u94 94) u128 128),Z2891,Z2891⟩,Z4182⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4416,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1128 u94 94),(R (R Z5453 u91 91) u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u106 Z2279 106),(R Z6914 u47 47),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z249 u14 14),Z4698,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 (R u92 Z1431 92) 96),(R Z5679 u102 102),(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨Z2607,Z7220,Z2607,Z2607⟩,Z3531⟩,⟨⟨(R u68 Z581 68),Z5163,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1827 4),Z6010,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3803⟩,⟨⟨Z928,(R (R (R Z5315 u26 26) u91 91) u102 102),Z928,Z928⟩,⟨Z2076,Z6634,Z2076,Z2076⟩,⟨(R u57 Z2928 57),(R (R Z7817 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4234⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4504 u102 102),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1169,(R Z5498 u91 91),Z1169,Z1169⟩,⟨(R u45 Z2351 45),Z6976,(R u45 Z2351 45),(R u45 Z2351 45)⟩,(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩,⟨⟨(R u4 Z335 4),Z4724,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1487,(R Z5706 u102 102),Z1487,Z1487⟩,⟨Z2666,(R (R Z7271 u64 64) u128 128),Z2666,Z2666⟩,Z3595⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u94 94),Z5190,(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨(R u68 Z1863 68),(R Z6162 u74 74),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2763 53),(R (R Z7556 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3860⟩,⟨⟨(R u4 Z986 4),(R (R Z5354 u26 26) u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z2174 106),(R (R (R Z6705 u47 47) u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2944 121),(R (R Z7848 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4286 u26 26)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4618,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1207 u32 32),(R Z5530 u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2472,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2472,Z2472⟩,Z3335⟩,⟨⟨(R u68 Z373 68),(R Z5082 u26 26),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 (R u92 Z1638 92) 96),Z5839,(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨Z2700,(R (R Z7342 u64 64) u128 128),Z2700,Z2700⟩,Z3691⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5223 u102 102),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u103 Z2008 103),Z6294,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2834 117),(R (R Z7632 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3884⟩,⟨⟨(R u53 Z1041 53),(R Z5400 u26 26),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2221,(R Z6784 u31 31),Z2221,Z2221⟩,Z2999,(R (R Z4322 u91 91) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4386,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1099,(R Z5425 u91 91),Z1099,Z1099⟩,⟨Z2259,(R (R Z6868 u64 64) u128 128),Z2259,Z2259⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u65 Z202 65),Z4674,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1270 121),Z5581,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7170 u47 47) u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3420⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z5113,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1789,Z5865,Z1789,Z1789⟩,⟨(R u53 Z2732 53),(R Z7448 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3762⟩,⟨⟨Z899,Z5296,Z899,Z899⟩,⟨Z2045,(R Z6482 u47 47),Z2045,Z2045⟩,⟨(R Z2907 u128 128),(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩,Z4187⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4420,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1136,(R Z5477 u91 91),Z1136,Z1136⟩,⟨(R u106 Z2284 106),(R (R Z6931 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u78 Z262 78),Z4708,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u92 Z1436 92),(R Z5691 u102 102),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2613,Z7234,Z2613,Z2613⟩,Z3540⟩,⟨⟨Z599,Z5175,Z599,Z599⟩,⟨(R u4 Z1834 4),(R (R Z6028 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),(R Z7486 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3826⟩,⟨⟨Z947,(R (R Z5324 u26 26) u91 91),Z947,Z947⟩,⟨(R u57 Z2097 57),Z6654,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2932 121),(R (R Z7829 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4242⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4512 u102 102),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1177,(R Z5503 u91 91),Z1177,Z1177⟩,⟨(R u106 (R u78 Z2387 78) 106),(R Z7003 u31 31),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,Z3257⟩,⟨⟨(R u4 Z345 4),Z4732,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1498 u94 94),Z5801,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2673,Z7285,Z2673,Z2673⟩,Z3602⟩,⟨⟨(R u15 Z706 15),(R Z5194 u26 26),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z6174,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u117 Z2784 117),(R (R Z7588 u31 31) u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3868⟩,⟨⟨(R u92 (R u68 Z1004 68) 92),(R (R Z5359 u26 26) u102 102),(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨(R u106 (R Z2185 u74 74) 106),(R (R Z6712 u64 64) u128 128),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,(R u57 Z2948 57),(R Z4296 u26 26)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4652,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1213 96),Z5554,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7048 u74 74),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3352⟩,⟨⟨Z384,(R Z5087 u26 26),Z384,Z384⟩,⟨(R u1 Z1663 1),Z5843,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2706,(R Z7366 u31 31),Z2706,Z2706⟩,Z3722⟩,⟨⟨(R u96 Z804 96),Z5230,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u103 Z2012 103),Z6342,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R (R Z7659 u31 31) u64 64) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,(R Z4126 u26 26)⟩,⟨⟨(R u117 Z1058 117),(R Z5404 u26 26),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2225,Z6791,Z2225,Z2225⟩,(R u57 Z3003 57),(R Z4342 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4398,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,(R Z5429 u91 91),Z1114,Z1114⟩,⟨(R Z2268 u42 42),(R (R Z6880 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3086⟩,⟨⟨(R u65 Z212 65),Z4684,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1282 u91 91),Z5585,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2576,(R Z7179 u31 31),Z2576,Z2576⟩,Z3469⟩,⟨⟨(R u4 Z548 4),(R Z5134 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u103 Z1802 103),Z5870,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2738 117),(R Z7455 u31 31),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3778⟩,⟨⟨Z908,Z5303,Z908,Z908⟩,⟨(R Z2053 u39 39),(R (R (R Z6566 u64 64) u94 94) u128 128),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2911 u128 128),(R (R (R Z7790 u31 31) u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩,(R Z4206 u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4488 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1152,(R Z5490 u91 91),Z1152,Z1152⟩,⟨(R u45 Z2302 45),Z6941,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u15 Z289 15),Z4712,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1447,(R Z5696 u102 102),Z1447,Z1447⟩,⟨Z2639,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2639,Z2639⟩,Z3550⟩,⟨⟨(R u78 Z633 78),Z5179,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u68 Z1848 68),Z6054,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),(R Z7492 u31 31),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3830⟩,⟨⟨(R Z967 u91 91),(R Z5331 u26 26),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6670 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2936 121),(R (R Z7836 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4250⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4600,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1181,(R Z5507 u91 91),Z1181,Z1181⟩,⟨Z2433,(R (R (R Z7008 u31 31) u64 64) u128 128),Z2433,Z2433⟩,(R Z3261 u128 128)⟩,⟨⟨(R u4 Z352 4),Z5064,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1525 u14 14) u26 26),Z5809,(R (R Z1525 u14 14) u26 26),(R (R Z1525 u14 14) u26 26)⟩,⟨Z2683,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2683,Z2683⟩,Z3637⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R Z5204 u26 26),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1935,(R (R Z6230 u64 64) u128 128),Z1935,Z1935⟩,⟨Z2806,(R (R (R Z7604 u31 31) u64 64) u128 128),Z2806,Z2806⟩,Z3876⟩,⟨⟨(R u68 Z1012 68),(R Z5383 u26 26),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2189,(R Z6733 u74 74),Z2189,Z2189⟩,(R u121 (R u106 Z2975 106) 121),(R Z4304 u26 26)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4658,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1219 96),Z5566,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2491,(R Z7080 u74 74),Z2491,Z2491⟩,Z3359⟩,⟨⟨(R u65 Z424 65),(R Z5095 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1712,Z5848,Z1712,Z1712⟩,⟨Z2714,(R (R Z7387 u64 64) u128 128),Z2714,Z2714⟩,Z3729⟩,⟨⟨(R u65 Z843 65),Z5234,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z2020 103),Z6378,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7681 u64 64) u128 128),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z4154⟩,⟨⟨(R u117 Z1067 117),(R Z5408 u26 26),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2234,Z6798,Z2234,Z2234⟩,(R u57 Z3013 57),(R Z4352 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4410,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1124 u94 94),(R (R Z5448 u91 91) u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2274,(R (R (R Z6900 u64 64) u74 74) u128 128),Z2274,Z2274⟩,(R u92 Z3094 92)⟩,⟨⟨(R u65 Z219 65),Z4690,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5675 u102 102),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2598,(R Z7199 u47 47),Z2598,Z2598⟩,Z3493⟩,⟨⟨(R u4 Z561 4),Z5158,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1815,(R Z5958 u74 74),Z1815,Z1815⟩,⟨(R u117 Z2742 117),Z7461,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3787⟩,⟨⟨Z915,Z5309,Z915,Z915⟩,⟨(R u103 Z2064 103),(R (R (R Z6598 u31 31) u64 64) u128 128),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u57 Z2921 57),(R (R Z7802 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4226⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4496 u102 102),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1161,(R Z5494 u91 91),Z1161,Z1161⟩,⟨(R (R u45 Z2320 45) u61 61),(R (R Z6958 u64 64) u128 128),(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u103 Z317 103),Z4716,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R Z1472 u61 61),(R Z5702 u102 102),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2661,(R (R Z7262 u31 31) u47 47),Z2661,Z2661⟩,Z3589⟩,⟨⟨(R u78 Z687 78),Z5183,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u68 Z1857 68),(R Z6118 u74 74),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2759 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3840⟩,⟨⟨(R u4 Z973 4),(R Z5336 u26 26),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z2163 106),(R (R Z6686 u64 64) u128 128),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2940 121),(R (R Z7842 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4258 u26 26)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4610,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1195,(R Z5526 u102 102),Z1195,Z1195⟩,⟨Z2454,(R (R Z7026 u64 64) u128 128),Z2454,Z2454⟩,Z3324⟩,⟨⟨(R u68 Z366 68),(R (R Z5073 u26 26) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1588 96),Z5814,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2694,(R (R Z7306 u64 64) u128 128),Z2694,Z2694⟩,Z3651⟩,⟨⟨(R u15 Z767 15),(R (R Z5210 u91 91) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1948,Z6274,Z1948,Z1948⟩,⟨(R u53 Z2817 53),(R (R Z7622 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3880⟩,⟨⟨Z1023,(R Z5389 u26 26),Z1023,Z1023⟩,⟨(R Z2215 u47 47),Z6758,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u121 Z2979 121),(R Z4308 u26 26)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4663,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1224,Z5570,Z1224,Z1224⟩,⟨Z2502,(R (R (R Z7128 u31 31) u74 74) u94 94),Z2502,Z2502⟩,Z3378⟩,⟨⟨(R u65 Z431 65),(R Z5099 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1738 u42 42),Z5852,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2718,(R (R Z7397 u64 64) u128 128),Z2718,Z2718⟩,Z3737⟩,⟨⟨Z859,(R Z5254 u102 102),Z859,Z859⟩,⟨(R u103 Z2025 103),Z6402,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2880 u64 64),(R (R Z7687 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4170⟩,⟨⟨Z1079,(R Z5412 u26 26),Z1079,Z1079⟩,⟨Z2238,(R Z6809 u31 31),Z2238,Z2238⟩,(R u121 Z3027 121),(R Z4360 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4374 u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1090,(R Z5417 u26 26),Z1090,Z1090⟩,⟨Z2247,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2247,Z2247⟩,(R Z3050 u91 91)⟩,⟨⟨Z175,Z4670,Z175,Z175⟩,⟨(R u57 Z1248 57),Z5578,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z7162 u64 64) u74 74) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3415⟩,⟨⟨Z493,Z5108,Z493,Z493⟩,⟨Z1765,Z5862,Z1765,Z1765⟩,⟨(R u53 Z2728 53),(R Z7431 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3758⟩,⟨⟨Z891,Z5283,Z891,Z891⟩,⟨Z2030,(R (R Z6448 u64 64) u128 128),Z2030,Z2030⟩,⟨Z2897,(R (R (R Z7762 u64 64) u94 94) u128 128),Z2897,Z2897⟩,Z4183⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4417,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,(R Z5474 u91 91),Z1129,Z1129⟩,⟨(R u106 Z2280 106),(R (R Z6916 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z250 u14 14),Z4700,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 (R u92 Z1432 92) 96),(R Z5687 u102 102),(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨Z2608,(R Z7224 u47 47),Z2608,Z2608⟩,Z3536⟩,⟨⟨(R u92 (R u68 Z589 68) 92),Z5172,(R u92 (R u68 Z589 68) 92),(R u92 (R u68 Z589 68) 92)⟩,⟨(R u4 Z1828 4),(R Z6018 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3806⟩,⟨⟨Z935,(R (R Z5320 u26 26) u91 91),Z935,Z935⟩,⟨(R Z2082 u102 102),Z6646,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R u57 Z2929 57) u61 61),Z7819,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩,Z4236⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4506 u102 102),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1172,(R Z5499 u91 91),Z1172,Z1172⟩,⟨(R u45 Z2356 45),(R Z6979 u47 47),(R u45 Z2356 45),(R u45 Z2356 45)⟩,(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩,⟨⟨(R u4 Z339 4),Z4726,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1495 u94 94),(R Z5707 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2667,(R (R Z7277 u64 64) u128 128),Z2667,Z2667⟩,Z3596⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5191,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u68 Z1864 68),(R (R (R Z6166 u64 64) u74 74) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2780 117),(R (R Z7566 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3861⟩,⟨⟨(R u4 Z989 4),(R (R Z5356 u26 26) u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z2176 106),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2945 121),(R (R (R Z7850 u47 47) u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4290 u26 26)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4620,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1208 u32 32),(R Z5531 u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z7036 u64 64) u128 128),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3337⟩,⟨⟨(R u68 Z377 68),(R Z5084 u26 26),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1640 96),Z5840,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2703,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2703,Z2703⟩,Z3692⟩,⟨⟨(R u78 Z799 78),Z5226,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u103 Z2009 103),Z6302,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7643 u31 31) u94 94),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3885⟩,⟨⟨(R u53 Z1043 53),(R Z5401 u26 26),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2222,Z6787,Z2222,Z2222⟩,(R u57 Z3000 57),(R (R Z4324 u91 91) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4387,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1103,(R Z5426 u91 91),Z1103,Z1103⟩,⟨Z2261,Z6872,Z2261,Z2261⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u65 Z206 65),Z4676,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1271 121),Z5582,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R (R Z7171 u47 47) u64 64) u74 74) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3462⟩,⟨⟨(R Z543 u91 91),(R Z5129 u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1790 u39 39),Z5866,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2735 53),(R Z7451 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3763⟩,⟨⟨Z901,Z5297,Z901,Z901⟩,⟨Z2046,Z6486,Z2046,Z2046⟩,⟨Z2908,(R (R (R Z7768 u64 64) u94 94) u128 128),Z2908,Z2908⟩,(R Z4190 u26 26)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4478 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1141,(R Z5478 u91 91),Z1141,Z1141⟩,⟨Z2285,Z6934,Z2285,Z2285⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u78 Z268 78),Z4709,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R Z5692 u102 102),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨Z2623,(R Z7235 u47 47),Z2623,Z2623⟩,Z3546⟩,⟨⟨(R u45 (R u15 Z614 15) 45),Z5176,(R u45 (R u15 Z614 15) 45),(R u45 (R u15 Z614 15) 45)⟩,⟨(R u4 Z1836 4),Z6034,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3827⟩,⟨⟨Z956,(R (R Z5325 u26 26) u91 91),Z956,Z956⟩,⟨(R u57 (R u45 Z2100 45) 57),(R Z6662 u47 47),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u121 Z2933 121),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4244⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4594,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1178,(R Z5504 u91 91),Z1178,Z1178⟩,⟨(R u78 Z2390 78),(R Z7005 u31 31),(R u78 Z2390 78),(R u78 Z2390 78)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u4 Z346 4),(R Z5057 u26 26),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1499,Z5803,Z1499,Z1499⟩,⟨Z2677,(R (R Z7286 u64 64) u128 128),Z2677,Z2677⟩,Z3603⟩,⟨⟨(R u15 Z707 15),(R (R Z5196 u26 26) u102 102),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6214,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2786 117),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3873⟩,⟨⟨(R u68 Z1006 68),(R (R Z5360 u26 26) u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6716,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,(R u57 Z2951 57),(R Z4298 u26 26)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4653,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1216 96),Z5555,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2481,(R (R Z7050 u47 47) u74 74),Z2481,Z2481⟩,Z3353⟩,⟨⟨Z387,(R Z5088 u91 91),Z387,Z387⟩,⟨(R u65 Z1689 65),Z5844,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2709,(R (R Z7367 u31 31) u47 47),Z2709,Z2709⟩,Z3725⟩,⟨⟨Z811,Z5231,Z811,Z811⟩,⟨(R u103 Z2013 103),(R (R Z6346 u64 64) u128 128),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2845 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4130 u91 91)⟩,⟨⟨(R u117 Z1059 117),(R Z5405 u26 26),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2228,(R (R Z6792 u64 64) u128 128),Z2228,Z2228⟩,(R u57 Z3010 57),(R Z4344 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4400,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1118,(R Z5430 u91 91),Z1118,Z1118⟩,⟨(R u106 Z2269 106),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u92 Z3087 92)⟩,⟨⟨(R u65 Z213 65),Z4685,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u92 Z1316 92),Z5586,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2581,(R (R Z7187 u64 64) u128 128),Z2581,Z2581⟩,Z3470⟩,⟨⟨(R u4 Z551 4),(R Z5135 u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u103 Z1803 103),Z5871,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2739 117),(R Z7457 u31 31),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3780⟩,⟨⟨Z911,Z5305,Z911,Z911⟩,⟨(R Z2055 u39 39),(R (R (R Z6568 u64 64) u94 94) u128 128),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z2914 57),(R (R (R Z7793 u31 31) u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4208 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4490 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1153 u31 31),(R Z5491 u91 91),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R (R (R u45 Z2316 45) u47 47) u61 61),(R Z6943 u47 47),(R (R (R u45 Z2316 45) u47 47) u61 61),(R (R (R u45 Z2316 45) u47 47) u61 61)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u15 Z295 15),Z4713,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5697 u102 102),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2649,(R Z7257 u31 31),Z2649,Z2649⟩,Z3574⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z5180,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u68 Z1851 68),Z6078,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2756 53),Z7499,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3833⟩,⟨⟨(R Z968 u91 91),(R Z5333 u26 26),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6672 u64 64) u128 128),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2937 121),Z7838,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4252⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4604,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1182,(R Z5508 u91 91),Z1182,Z1182⟩,⟨(R u103 Z2435 103),(R (R Z7015 u64 64) u128 128),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3263⟩,⟨⟨(R u4 Z353 4),Z5067,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R (R Z1526 u14 14) u26 26) u32 32),Z5811,(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R (R Z1526 u14 14) u26 26) u32 32)⟩,⟨Z2684,(R (R Z7292 u64 64) u128 128),Z2684,Z2684⟩,Z3641⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),(R Z5205 u26 26),(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨Z1937,(R (R Z6232 u64 64) u128 128),Z1937,Z1937⟩,⟨(R u53 Z2807 53),(R (R Z7611 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3877⟩,⟨⟨(R u92 (R u68 Z1013 68) 92),(R Z5386 u26 26),(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨Z2198,(R Z6734 u74 74),Z2198,Z2198⟩,(R u121 Z2976 121),(R Z4305 u26 26)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4660,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1221,Z5567,Z1221,Z1221⟩,⟨Z2493,(R (R (R Z7081 u64 64) u74 74) u128 128),Z2493,Z2493⟩,Z3373⟩,⟨⟨(R u65 Z427 65),(R Z5096 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1734 u42 42),Z5849,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2715,(R (R Z7391 u64 64) u128 128),Z2715,Z2715⟩,Z3732⟩,⟨⟨(R u65 Z845 65),(R Z5249 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z2021 103),Z6394,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2859,(R (R Z7684 u64 64) u128 128),Z2859,Z2859⟩,Z4162⟩,⟨⟨(R u117 Z1069 117),(R Z5409 u26 26),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2235,Z6799,Z2235,Z2235⟩,(R u57 Z3014 57),(R Z4354 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4413,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1125,(R (R Z5450 u91 91) u102 102),Z1125,Z1125⟩,⟨Z2275,Z6902,Z2275,Z2275⟩,(R u92 Z3098 92)⟩,⟨⟨Z225,Z4692,Z225,Z225⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5676 u102 102),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2599,Z7200,Z2599,Z2599⟩,Z3495⟩,⟨⟨(R u4 Z564 4),Z5159,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1818,Z5970,Z1818,Z1818⟩,⟨(R u117 Z2743 117),Z7466,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3789⟩,⟨⟨Z916,Z5310,Z916,Z916⟩,⟨(R u103 Z2065 103),(R (R (R Z6600 u31 31) u64 64) u128 128),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2922 57),(R (R Z7807 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4228⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4498 u102 102),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1163,(R Z5495 u91 91),Z1163,Z1163⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R Z6968 u47 47),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,Z3211⟩,⟨⟨(R u103 Z323 103),Z4718,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5703 u102 102),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2662,(R Z7263 u31 31),Z2662,Z2662⟩,Z3591⟩,⟨⟨(R u78 Z693 78),Z5187,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u68 Z1859 68),(R Z6142 u74 74),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2760 53),(R (R Z7528 u47 47) u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3854⟩,⟨⟨(R u4 Z976 4),(R Z5337 u26 26),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z2164 106),(R (R Z6688 u64 64) u128 128),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2941 121),Z7844,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4266 u26 26) u102 102)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4612,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1198,(R Z5527 u102 102),Z1198,Z1198⟩,⟨Z2465,(R (R Z7030 u64 64) u128 128),Z2465,Z2465⟩,Z3325⟩,⟨⟨(R u68 Z367 68),(R (R Z5076 u26 26) u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1594,Z5815,Z1594,Z1594⟩,⟨Z2697,(R (R Z7331 u64 64) u128 128),Z2697,Z2697⟩,Z3671⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5215 u91 91),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1949,Z6286,Z1949,Z1949⟩,⟨(R u53 Z2819 53),(R (R Z7626 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3881⟩,⟨⟨(R u53 Z1027 53),(R Z5397 u26 26),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2216,(R Z6761 u47 47),Z2216,Z2216⟩,(R u121 (R u106 Z2980 106) 121),(R Z4310 u26 26)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4664,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1226 96),Z5571,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2503 u128 128),(R (R (R (R Z7136 u64 64) u74 74) u94 94) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3380⟩,⟨⟨(R Z436 u74 74),(R Z5100 u91 91),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u106 Z1740 106),Z5854,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2721 53),(R (R Z7410 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3738⟩,⟨⟨Z864,(R Z5256 u102 102),Z864,Z864⟩,⟨(R u103 Z2026 103),Z6422,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2881 u64 64),(R (R (R (R Z7740 u31 31) u64 64) u94 94) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4174⟩,⟨⟨Z1082,(R Z5413 u26 26),Z1082,Z1082⟩,⟨Z2239,Z6810,Z2239,Z2239⟩,(R u121 Z3028 121),(R Z4362 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28223 ok28223)
