import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s27094 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1135009369739460666) (lf 286725) (lf 286725)) (node (lf 11879653541) (lf 981902372551442516) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192721) (lf 7231844330904412749838) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007221) (lf 140751985426520) (lf 2007221) (lf 2007221))) (node (node (lf 1006739467) (lf 138547391594592) (lf 1006739467) (lf 1006739467)) (node (lf 3959857203) (lf 9372026978707803340900) (lf 3959857203) (lf 3959857203)) (node (lf 12765696388194831515674) (lf 1153040261795479572) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 8486529190285791756334) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178115550791936065562) (lf 1022424878290599968) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 62129454227529) (lf 999913476820959258) (lf 62129454227529) (lf 62129454227529)) (lf 3227975)) (node (node (lf 120957017735316) (lf 1135009369000935482) (lf 120957017735316) (lf 120957017735316)) (node (lf 5973286983) (lf 1022435875822960708) (lf 5973286983) (lf 5973286983)) (node (lf 17114734831) (lf 140748628918310) (lf 17114734831) (lf 17114734831)) (lf 3473789))) (node (node (node (lf 1597575) (lf 138547391594572) (lf 1597575) (lf 1597575)) (node (lf 12550758563) (lf 139646433230932) (lf 12550758563) (lf 12550758563)) (node (lf 14698569875) (lf 120959030902798) (lf 14698569875) (lf 14698569875)) (node (lf 15638143161) (lf 140752254009424) (lf 15638143161) (lf 15638143161))) (node (node (lf 1207006482650996740) (lf 1135039056419192944) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 33538930286629) (lf 1022401787338113038) (lf 33538930286629) (lf 33538930286629)) (node (lf 16913244378) (lf 7969714098252183502870) (lf 16913244378) (lf 16913244378)) (lf 3293455)) (node (node (lf 963853893275631750) (lf 98961684267060) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 139650796044462) (lf 1022435873675477028) (lf 139650796044462) (lf 139650796044462)) (node (lf 8855486620552901755048) (lf 7969822190140798730272) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342681)) (node (node (lf 10805772432) (lf 1035930175722487866) (lf 10805772432) (lf 10805772432)) (node (lf 15638077641) (lf 17181728988) (lf 15638077641) (lf 15638077641)) (node (lf 13577312604388730732592) (lf 120959031181360) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 95666571935790))) (node (node (node (lf 1613957) (lf 139646433132549) (lf 1613957) (lf 1613957)) (node (lf 26941189316623) (lf 1135024762163822678) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748167) (lf 7969669061156398088212) (lf 119311441748167) (lf 119311441748167)) (lf 14020088513050675347516)) (node (node (lf 2214731789) (lf 7896044228741662457902) (lf 2214731789) (lf 2214731789)) (node (lf 1098979476296204436) (lf 1022418280415428628) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1859779) (lf 122058542596118) (lf 1859779) (lf 1859779)) (lf 3195173)) (node (node (lf 12416393365) (lf 8412697181293080428596) (lf 12416393365) (lf 12416393365)) (node (lf 14161584323) (lf 124809335144496) (lf 14161584323) (lf 14161584323)) (node (lf 1941675) (lf 122058542678048) (lf 1941675) (lf 1941675)) (lf 3424613)) (node (node (lf 125906229436579) (lf 6443139148) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124497688531386436) (lf 6789194529629104635916) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9445818464106941382832) (lf 882809992917844024) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 1144009971924451374))) (node (node (node (lf 1106053) (lf 1035947770123173978) (lf 1106053) (lf 1106053)) (node (lf 7010555477762724118670) (lf 9371972930014716657754) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53332287348809) (lf 7674584206371291693076) (lf 53332287348809) (lf 53332287348809)) (lf 141304358887647)) (node (node (lf 1204243) (lf 1080959575597416494) (lf 1204243) (lf 1204243)) (node (lf 3825639465) (lf 1022405086678351898) (lf 3825639465) (lf 3825639465)) (node (lf 57731273252903) (lf 7305631313796454940698) (lf 57731273252903) (lf 57731273252903)) (lf 3277113)) (node (node (lf 14698111115) (lf 9372080995515052818484) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 124809065988156) (lf 1630279) (lf 1630279)) (node (lf 7315693645) (lf 140752253616160) (lf 7315693645) (lf 7315693645)) (lf 3441009)) (node (node (lf 15503581351) (lf 1080983764853276748) (lf 15503581351) (lf 15503581351)) (node (lf 16040845511) (lf 999880490666328078) (lf 16040845511) (lf 16040845511)) (node (lf 2007219) (lf 972891874627551292) (lf 2007219) (lf 2007219)) (lf 1135006070465789959)))) (node (node (node (node (lf 548871) (lf 1144016568994218042) (lf 548871) (lf 548871)) (node (lf 15637815465) (lf 1135024762163740756) (lf 15637815465) (lf 15637815465)) (node (lf 16174948497) (lf 8560009904213916385294) (lf 16174948497) (lf 16174948497)) (node (lf 8523800679) (lf 140753059168360) (lf 8523800679) (lf 8523800679))) (node (node (lf 9597722763) (lf 1080989263820882020) (lf 9597722763) (lf 9597722763)) (node (lf 3959840787) (lf 9372081023002843512934) (lf 3959840787) (lf 3959840787)) (node (lf 121510733439179) (lf 1153049057888632852) (lf 121510733439179) (lf 121510733439179)) (lf 3211529)) (node (node (lf 10182981044251920580612) (lf 9371981913024715604014) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1126004372998078618) (lf 124809335013408) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13282160193960214593576) (lf 140752387784730) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3391821)) (node (node (lf 2214813719) (lf 8412679170193105797178) (lf 2214813719) (lf 2214813719)) (node (lf 7047028805) (lf 140752723673156) (lf 7047028805) (lf 7047028805)) (node (lf 1958119) (lf 855785096081768496) (lf 1958119) (lf 1958119)) (lf 3383707))) (node (node (node (lf 1335443) (lf 139646903238732) (lf 1335443) (lf 1335443)) (node (lf 11476967565) (lf 1080990361923141716) (lf 11476967565) (lf 11476967565)) (node (lf 64327403610133) (lf 990899679691046926) (lf 64327403610133) (lf 64327403610133)) (node (lf 134155989614776) (lf 140752388292696) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1171471) (lf 1144046255808168048) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 1022413881966198798) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 17114587351) (lf 1153009475603660822) (lf 17114587351) (lf 17114587351)) (lf 3277077)) (node (node (lf 5972893719) (lf 1080962874132234292) (lf 5972893719) (lf 5972893719)) (node (lf 3825606689) (lf 140752723410980) (lf 3825606689) (lf 3825606689)) (node (lf 892971) (lf 1153022670414479392) (lf 892971) (lf 892971)) (lf 3473755)) (node (node (lf 12013838499) (lf 8486529196882861523002) (lf 12013838499) (lf 12013838499)) (node (lf 6107537483) (lf 999877191997177868) (lf 6107537483) (lf 6107537483)) (node (lf 141303419347177) (lf 1153035865627951152) (lf 141303419347177) (lf 141303419347177)) (lf 95666437881902))) (node (node (node (lf 319495) (lf 981902375437156438) (lf 319495) (lf 319495)) (node (lf 11142328842320922066958) (lf 8855473100950141190230) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119311441649815) (lf 855768601528057876) (lf 119311441649815) (lf 119311441649815)) (lf 141304224719069)) (node (node (lf 5436088337) (lf 8486340039101441851438) (lf 5436088337) (lf 5436088337)) (node (lf 12819308695) (lf 1022425976996937748) (lf 12819308695) (lf 12819308695)) (node (lf 59930430971941) (lf 999906879482658838) (lf 59930430971941) (lf 59930430971941)) (lf 3211559)) (node (node (lf 14564139161) (lf 9371927873127721943092) (lf 14564139161) (lf 14564139161)) (node (lf 1613893) (lf 140754334122032) (lf 1613893) (lf 1613893)) (node (lf 1958059) (lf 999906880153747488) (lf 1958059) (lf 1958059)) (lf 3424615)) (node (node (lf 8412526037914533249156) (lf 138546787287116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124497688531337228) (lf 828739301277106188) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 958547) (lf 1153040264211398712) (lf 958547) (lf 958547)) (lf 98961147199495))) (node (node (node (lf 1646727) (lf 1080983766396960858) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715618958) (lf 9298239996915272777818) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103971162662587912732344344) (lf 1153018271562596372) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1153061709118554302)) (node (node (lf 1812127763) (lf 8855401021365870575662) (lf 1812127763) (lf 1812127763)) (node (lf 12416622745) (lf 124804905009178) (lf 12416622745) (lf 12416622745)) (node (lf 131407277777063) (lf 1153009475872096282) (lf 131407277777063) (lf 131407277777063)) (lf 3440955)) (node (node (lf 10805797013) (lf 102261024456762) (lf 10805797013) (lf 10805797013)) (node (lf 12027736542807803314182) (lf 17181728828) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1974509) (lf 1153018272636338212) (lf 1974509) (lf 1974509)) (lf 3359091)) (node (node (lf 3288670247) (lf 126450683084876) (lf 3288670247) (lf 3288670247)) (node (lf 1071978771065159878) (lf 7231799294908138962958) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1859763) (lf 120960775290940) (lf 1859763) (lf 1859763)) (lf 102259682131973)))) (node (node (node (node (lf 548883) (lf 117653516156935) (lf 548883) (lf 548883)) (node (lf 3959775267) (lf 1035947767908483156) (lf 3959775267) (lf 3959775267)) (node (lf 6107603027) (lf 999895883829346318) (lf 6107603027) (lf 6107603027)) (node (lf 17248985305) (lf 8560262135479863541828) (lf 17248985305) (lf 17248985305))) (node (node (lf 11476787339) (lf 1144039658134208519) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 1022413881831981068) (lf 12148170899) (lf 12148170899)) (node (lf 122610245001371) (lf 999883789738131478) (lf 122610245001371) (lf 122610245001371)) (lf 3326217)) (node (node (lf 810731505810817156) (lf 837768492375031860) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094124085) (lf 140754333990944) (lf 4094124085) (lf 4094124085)) (node (lf 132506789404873) (lf 792721499374354464) (lf 132506789404873) (lf 132506789404873)) (lf 3375445)) (node (node (lf 157232310468630) (lf 9371909862027747311674) (lf 157232310468630) (lf 157232310468630)) (node (lf 13490512069) (lf 124809469624400) (lf 13490512069) (lf 13490512069)) (node (lf 1958063) (lf 1153022671488221232) (lf 1958063) (lf 1958063)) (lf 3506559))) (node (node (node (lf 1089541) (lf 119855827861588) (lf 1089541) (lf 1089541)) (node (lf 15906152589) (lf 1144046255204073556) (lf 15906152589) (lf 15906152589)) (node (lf 1761367) (lf 999917874062229518) (lf 1761367) (lf 1761367)) (lf 1007707)) (node (node (lf 11745239183) (lf 6862999539014284247086) (lf 11745239183) (lf 11745239183)) (node (lf 99517816152213) (lf 1022431474152505358) (lf 99517816152213) (lf 99517816152213)) (node (lf 193520556769312) (lf 1153018271696814102) (lf 193520556769312) (lf 193520556769312)) (lf 3211543)) (node (node (lf 3825475609) (lf 98962489638964) (lf 3825475609) (lf 3825475609)) (node (lf 175925887369248) (lf 1022425978204897318) (lf 175925887369248) (lf 175925887369248)) (node (lf 811083) (lf 122056528592928) (lf 811083) (lf 811083)) (lf 3375457)) (node (node (lf 55528894308389) (lf 8855473085556978401338) (lf 55528894308389) (lf 55528894308389)) (node (lf 1794251) (lf 6493974566855176880140) (lf 1794251) (lf 1794251)) (node (lf 141303419314385) (lf 140752387964976) (lf 141303419314385) (lf 141303419314385)) (lf 1035923580867362862))) (node (node (node (lf 1368199) (lf 1035945571099918422) (lf 1368199) (lf 1368199)) (node (lf 97318524477583) (lf 9372081014206750490710) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609976533143) (lf 855771900062990356) (lf 122609976533143) (lf 122609976533143)) (lf 1153060609606910172)) (node (node (lf 11879456911) (lf 95663149383726) (lf 11879456911) (lf 11879456911)) (node (lf 12013854871) (lf 1044959918052671508) (lf 12013854871) (lf 12013854871)) (node (lf 107598678076771388835266596) (lf 999917874599100438) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440943)) (node (node (lf 3959644171) (lf 1135006070466150452) (lf 3959644171) (lf 3959644171)) (node (lf 55531042086981) (lf 1022431476971077688) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056363) (lf 990906277968871456) (lf 2056363) (lf 2056363)) (lf 3260777)) (node (node (lf 10846892702916925472774) (lf 1026938369496236108) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 16040730823) (lf 120959030886412) (lf 16040730823) (lf 16040730823)) (node (lf 974899) (lf 14765506620) (lf 974899) (lf 974899)) (lf 98964972765236))) (node (node (node (lf 1646725) (lf 1135026961925505114) (lf 1646725) (lf 1646725)) (node (lf 7583703087) (lf 1144039658134208608) (lf 7583703087) (lf 7583703087)) (node (lf 14564384969) (lf 990893083023835156) (lf 14564384969) (lf 14564384969)) (lf 17249050865)) (node (node (lf 10403094675) (lf 8855419035764380090414) (lf 10403094675) (lf 10403094675)) (node (lf 12416622761) (lf 124809334964250) (lf 12416622761) (lf 12416622761)) (node (lf 8781695141208057757862) (lf 104463939895322) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3350935)) (node (node (lf 14832328853) (lf 1135009369000869946) (lf 14832328853) (lf 14832328853)) (node (lf 127008023060679) (lf 124809066823768) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 140750240383012) (lf 1957999) (lf 1957999)) (lf 3252619)) (node (node (lf 7046766629) (lf 1135032458745249868) (lf 7046766629) (lf 7046766629)) (node (lf 1071978771065127054) (lf 855768601125404686) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8389566565) (lf 127558113624124) (lf 8389566565) (lf 8389566565)) (lf 102263641767994)))) (node (node (node (node (lf 1335429) (lf 126452897726540) (lf 1335429) (lf 1335429)) (node (lf 1532075) (lf 125351037239380) (lf 1532075) (lf 1532075)) (node (lf 14698602707) (lf 120955809005582) (lf 14698602707) (lf 14698602707)) (node (lf 16443449529) (lf 990906280519008326) (lf 16443449529) (lf 16443449529))) (node (node (lf 7453250302387237781643) (lf 1135033558861054054) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824099) (lf 124809334849548) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029609626) (lf 6789122477532624715798) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260685)) (node (node (lf 10256777027746147745798) (lf 8412553066105004310580) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819325103) (lf 124805576097828) (lf 12819325103) (lf 12819325103)) (node (lf 15638241481) (lf 999895885037305888) (lf 15638241481) (lf 15638241481)) (lf 3424599)) (node (node (lf 270361) (lf 8855419042361449857082) (lf 270361) (lf 270361)) (node (lf 14027399365) (lf 124809469689944) (lf 14027399365) (lf 14027399365)) (node (lf 13577312605488510992464) (lf 120958090706992) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 139646903238663))) (node (node (node (lf 565253) (lf 131950321729620) (lf 565253) (lf 565253)) (node (lf 129754184630412) (lf 8486484176279750525014) (lf 129754184630412) (lf 129754184630412)) (node (lf 12618104419557713788998) (lf 140752387686414) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2056411)) (node (node (lf 1140973581) (lf 9297969756748374245422) (lf 1140973581) (lf 1140973581)) (node (lf 1098979476296319140) (lf 1022405086275698708) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 843875) (lf 122055857504278) (lf 843875) (lf 843875)) (lf 3490079)) (node (node (lf 10805780631) (lf 1144013269855010868) (lf 10805780631) (lf 10805780631)) (node (lf 4765294659) (lf 124806381404208) (lf 4765294659) (lf 4765294659)) (node (lf 1958125) (lf 891817190561988640) (lf 1958125) (lf 1958125)) (lf 3490145)) (node (node (lf 10773348927599102173188) (lf 9372026955618059157562) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 44535388921869) (lf 7674566187574735667212) (lf 44535388921869) (lf 44535388921869)) (node (lf 9445818464107210014928) (lf 120958627577912) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 1080959577141149742))) (node (node (node (lf 335889) (lf 1144031962157006934) (lf 335889) (lf 335889)) (node (lf 131403519221903) (lf 1135026961187078234) (lf 131403519221903) (lf 131403519221903)) (node (lf 999917878962077846) (lf 990879888884105236) (lf 999917878962077846) (lf 999917878962077846)) (lf 1720444884832141422)) (node (node (lf 14026940557) (lf 1135002771931103278) (lf 14026940557) (lf 14026940557)) (node (lf 101167016493206) (lf 124804636573718) (lf 101167016493206) (lf 101167016493206)) (node (lf 9003074085041039229092) (lf 140752387751958) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260721)) (node (node (lf 50031738707979) (lf 8855473082258443518004) (lf 50031738707979) (lf 50031738707979)) (node (lf 109964384813188) (lf 140752723574840) (lf 109964384813188) (lf 109964384813188)) (node (lf 7584194661) (lf 999917875270189088) (lf 7584194661) (lf 7584194661)) (lf 3457387)) (node (node (lf 11342766243) (lf 1144031961552699468) (lf 11342766243) (lf 11342766243)) (node (lf 16040730767) (lf 140752387670028) (lf 16040730767) (lf 16040730767)) (node (lf 111830139851395718072385586) (lf 122058944577596) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1035926879402246196))) (node (node (node (lf 1384601) (lf 125353386082400) (lf 1384601) (lf 1384601)) (node (lf 16174686377) (lf 1144046255204073568) (lf 16174686377) (lf 16174686377)) (node (lf 1558312547387064394) (lf 140747420958740) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3227907)) (node (node (lf 12013723795) (lf 1035923578652721198) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 1022413883174158368) (lf 32439015923739) (lf 32439015923739)) (node (lf 62129454243941) (lf 122058542628890) (lf 62129454243941) (lf 62129454243941)) (lf 3522881)) (node (node (lf 14832377997) (lf 102261024522298) (lf 14832377997) (lf 14832377997)) (node (lf 8486466154191170060422) (lf 16846143678) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735143) (lf 1153018272770555942) (lf 8523735143) (lf 8523735143)) (lf 3375485)) (node (node (lf 11342766245) (lf 1144040757645852748) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192781) (lf 1153006176531857422) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852564533) (lf 140750643249220) (lf 7852564533) (lf 7852564533)) (lf 1026922978548154426))))) (node (node (node (node (node (lf 90119) (lf 1144016568389681157) (lf 90119) (lf 90119)) (node (lf 12416524453) (lf 117654187327572) (lf 12416524453) (lf 12416524453)) (node (lf 12396716465226405969936) (lf 7305631307199385174030) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16980549861) (lf 14899970238) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812045835) (lf 138547525812320) (lf 1812045835) (lf 1812045835)) (node (lf 3557187619) (lf 9372081021903331885156) (lf 3557187619) (lf 3557187619)) (node (lf 122610379350227) (lf 122060555845652) (lf 122610379350227) (lf 122610379350227)) (lf 3547567)) (node (node (lf 1220629) (lf 8855464071760653877294) (lf 1220629) (lf 1220629)) (node (lf 11585104749883086422042) (lf 1022425977802244128) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 62129454227497) (lf 122060555894810) (lf 62129454227497) (lf 62129454227497)) (lf 3293511)) (node (node (lf 120957017735308) (lf 1144016568389894202) (lf 120957017735308) (lf 120957017735308)) (node (lf 7047028807) (lf 124809335308356) (lf 7047028807) (lf 7047028807)) (node (lf 1974511) (lf 140750240399398) (lf 1974511) (lf 1974511)) (lf 3506557))) (node (node (node (lf 1204363) (lf 138546787221511) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 1080989262411497556) (lf 12550758539) (lf 12550758539)) (node (lf 981902380672499858) (lf 122058542530574) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 140753864818904) (lf 140752388227152) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 9731940491) (lf 1135039055815114759) (lf 9731940491) (lf 9731940491)) (node (lf 33538930286613) (lf 1022405085873045518) (lf 33538930286613) (lf 33538930286613)) (node (lf 14967070935) (lf 990879889018322966) (lf 14967070935) (lf 14967070935)) (lf 3178773)) (node (node (lf 1677910037) (lf 963869282075770932) (lf 1677910037) (lf 1677910037)) (node (lf 4094107697) (lf 124809335046180) (lf 4094107697) (lf 4094107697)) (node (lf 909421) (lf 990893083829141536) (lf 909421) (lf 909421)) (lf 3359067)) (node (node (lf 2617548835) (lf 1080966172667281466) (lf 2617548835) (lf 2617548835)) (node (lf 15638143177) (lf 17181925596) (lf 15638143177) (lf 15638143177)) (node (lf 141303419363561) (lf 140750240481328) (lf 141303419363561) (lf 141303419363561)) (lf 95666437783598))) (node (node (node (lf 1105927) (lf 139646903238740) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 1144031961552781398) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441748119) (lf 999881590580625428) (lf 119311441748119) (lf 119311441748119)) (lf 1711436586065756220)) (node (node (lf 3288473613) (lf 8043618181331607306286) (lf 3288473613) (lf 3288473613)) (node (lf 12819308723) (lf 124804502355988) (lf 12819308723) (lf 12819308723)) (node (lf 1859747) (lf 1044939577221775382) (lf 1859747) (lf 1859747)) (lf 3227941)) (node (node (lf 14563877013) (lf 8486484157588052852788) (lf 14563877013) (lf 14563877013)) (node (lf 14161600707) (lf 124809469362224) (lf 14161600707) (lf 14161600707)) (node (lf 1958115) (lf 140750240350240) (lf 1958115) (lf 1958115)) (lf 3457381)) (node (node (lf 12148088997) (lf 125351037141068) (lf 12148088997) (lf 12148088997)) (node (lf 12248998395249496195084) (lf 792710504258076684) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9445818463007429755056) (lf 1044939579503476792) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 837768495663366196))) (node (node (node (lf 1187975) (lf 1080983764853276677) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 8855473103149164445786) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348761) (lf 1153011674492731412) (lf 53332287348761) (lf 53332287348761)) (lf 141304358887615)) (node (node (lf 1543675923) (lf 1135002771931168814) (lf 1543675923) (lf 1543675923)) (node (lf 3825639449) (lf 1022407285701640218) (lf 3825639449) (lf 3825639449)) (node (lf 108203214782563847118798918) (lf 990879889286758426) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309881)) (node (node (lf 14698373275) (lf 102260219150394) (lf 14698373275) (lf 14698373275)) (node (lf 56630687899719) (lf 15235514428) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389501005) (lf 1044957170078908448) (lf 8389501005) (lf 8389501005)) (lf 3457393)) (node (node (lf 8486285992611741450374) (lf 1135026961187029068) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966907023) (lf 1153002877996924942) (lf 14966907023) (lf 14966907023)) (node (lf 2056419) (lf 120960238354492) (lf 2056419) (lf 2056419)) (lf 1135006071204577332)))) (node (node (node (node (lf 155659) (lf 8926167116) (lf 155659) (lf 155659)) (node (lf 15637881001) (lf 1144031961552699476) (lf 15637881001) (lf 15637881001)) (node (lf 131955422724240) (lf 1153009475066789902) (lf 131955422724240) (lf 131955422724240)) (node (lf 8523800663) (lf 1153030369411907652) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403029131) (lf 1135032459349426276) (lf 10403029131) (lf 10403029131)) (node (lf 1482931) (lf 9372081028500401651824) (lf 1482931) (lf 1482931)) (node (lf 121510733439131) (lf 855768601662275606) (lf 121510733439131) (lf 121510733439131)) (lf 3227913)) (node (node (lf 10182981059645284720644) (lf 9298239972726016966702) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1126004372998013082) (lf 124809469231136) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 132506789404901) (lf 1153011675298037792) (lf 132506789404901) (lf 132506789404901)) (lf 3457357)) (node (node (lf 2214813711) (lf 8486466146488078221370) (lf 2214813711) (lf 2214813711)) (node (lf 5973352521) (lf 1022435876628267088) (lf 5973352521) (lf 5973352521)) (node (lf 16040911023) (lf 7674674293757002055728) (lf 16040911023) (lf 16040911023)) (lf 3408255))) (node (node (node (lf 1597587) (lf 139646433067015) (lf 1597587) (lf 1597587)) (node (lf 11879620749) (lf 1135033558256894036) (lf 11879620749) (lf 11879620749)) (node (lf 12544308436063486623812) (lf 999906878945787918) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 140753059381432) (lf 17181688028) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 3154255887) (lf 1144052852743716988) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025196665124454420) (lf 124807321600014) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 139652943790294) (lf 792716001816215574) (lf 139652943790294) (lf 139652943790294)) (lf 3293461)) (node (node (lf 2214797333) (lf 1135006070465986612) (lf 2214797333) (lf 2214797333)) (node (lf 1441184869865881632) (lf 1022413883576811558) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 909411) (lf 104464342548512) (lf 909411) (lf 909411)) (lf 3490139)) (node (node (lf 8338730055520019054755) (lf 8855464078357723643962) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107521091) (lf 7231790286609372577804) (lf 6107521091) (lf 6107521091)) (node (lf 141303419347153) (lf 1153040263674527792) (lf 141303419347153) (lf 141303419347153)) (lf 95666572099630))) (node (node (node (lf 581639) (lf 981902375571374166) (lf 581639) (lf 581639)) (node (lf 105015240155307) (lf 9298194958719975735382) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609976631495) (lf 1153006176934510612) (lf 122609976631495) (lf 122609976631495)) (lf 141304224653533)) (node (node (lf 5436219409) (lf 8855274920576303972398) (lf 5436219409) (lf 5436219409)) (node (lf 12416508055) (lf 1022431474555158548) (lf 12416508055) (lf 12416508055)) (node (lf 57731139018789) (lf 990906277297782806) (lf 57731139018789) (lf 57731139018789)) (lf 3309863)) (node (node (lf 7969822190145161576596) (lf 1026919677798645812) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 55530505150531) (lf 124806918275128) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859787) (lf 8560172043696106668064) (lf 1859787) (lf 1859787)) (lf 3457383)) (node (node (lf 1368103) (lf 139646433132620) (lf 1368103) (lf 1368103)) (node (lf 14966989003) (lf 104463000371212) (lf 14966989003) (lf 14966989003)) (node (lf 958515) (lf 122060556140600) (lf 958515) (lf 958515)) (lf 98965106819124))) (node (node (node (lf 1187973) (lf 1135026961187028997) (lf 1187973) (lf 1187973)) (node (lf 8781505959233624260750) (lf 9372026973210245202010) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12691760790363645214744) (lf 828743699323617300) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 1148555359906676926)) (node (node (lf 3422740499) (lf 9298122879135705120814) (lf 3422740499) (lf 3422740499)) (node (lf 1515701) (lf 1022424877887946778) (lf 1515701) (lf 1515701)) (node (lf 128108608413863) (lf 855780696558796826) (lf 128108608413863) (lf 128108608413863)) (lf 3473723)) (node (node (lf 10805797005) (lf 1026922976333365306) (lf 10805797005) (lf 10805797005)) (node (lf 98531217821732469624815622) (lf 17181925436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484325) (lf 7674674287159932289060) (lf 16980484325) (lf 16980484325)) (lf 3391859)) (node (node (lf 3825541159) (lf 131948912312396) (lf 3825541159) (lf 3825541159)) (node (lf 999913480043151502) (lf 7305586271203111387150) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1728691) (lf 122060286918716) (lf 1728691) (lf 1728691)) (lf 102259682131975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656804573260) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959775243) (lf 1080983764853276756) (lf 3959775243) (lf 3959775243)) (node (lf 5704933443) (lf 1153018271159943182) (lf 5704933443) (lf 5704933443)) (node (lf 17248985273) (lf 1153040265016705092) (lf 17248985273) (lf 17248985273))) (node (node (lf 13624270987) (lf 1144039658738401380) (lf 13624270987) (lf 13624270987)) (node (lf 1532083) (lf 1022424876948422668) (lf 1532083) (lf 1532083)) (node (lf 120410684874907) (lf 1153006177068728342) (lf 120410684874907) (lf 120410684874907)) (lf 3178765)) (node (node (lf 1237015) (lf 7896044232040197341236) (lf 1237015) (lf 1237015)) (node (lf 8389107771) (lf 1022408385884373028) (lf 8389107771) (lf 8389107771)) (node (lf 15638257865) (lf 855780696961450016) (lf 15638257865) (lf 15638257865)) (lf 3424597)) (node (node (lf 157232310468622) (lf 981886979791339578) (lf 157232310468622) (lf 157232310468622)) (node (lf 14027399367) (lf 1044959922079203408) (lf 14027399367) (lf 14027399367)) (node (lf 1974385) (lf 104465416290352) (lf 1974385) (lf 1974385)) (lf 3539327))) (node (node (node (lf 106501) (lf 8926265428) (lf 106501) (lf 106501)) (node (lf 96768433094796) (lf 1144052852273938516) (lf 96768433094796) (lf 96768433094796)) (node (lf 48934106587159) (lf 122060555796494) (lf 48934106587159) (lf 48934106587159)) (lf 1007675)) (node (node (lf 11745222795) (lf 810743595539005486) (lf 11745222795) (lf 11745222795)) (node (lf 101716973625493) (lf 124809334865934) (lf 101716973625493) (lf 101716973625493)) (node (lf 193520556703776) (lf 999900282412793878) (lf 193520556703776) (lf 193520556703776)) (lf 3277079)) (node (node (lf 5972959257) (lf 1026919677798547508) (lf 5972959257) (lf 5972959257)) (node (lf 175925618933792) (lf 124809335062566) (lf 175925618933792) (lf 175925618933792)) (node (lf 811051) (lf 1044923081459990560) (lf 811051) (lf 811051)) (lf 3408225)) (node (node (lf 10773132748219717271556) (lf 9298194943326812946490) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1663115) (lf 6789122472035066576908) (lf 1663115) (lf 1663115)) (node (lf 141303419314353) (lf 1153049059767681072) (lf 141303419314353) (lf 141303419314353)) (lf 1080959575597105157))) (node (node (node (lf 1630343) (lf 1080981567239487574) (lf 1630343) (lf 1630343)) (node (lf 131403519221927) (lf 1026940568519573594) (lf 131403519221927) (lf 131403519221927)) (node (lf 999917878962176198) (lf 7231844334202947633172) (lf 999917878962176198) (lf 999917878962176198)) (lf 1139548161054703836)) (node (node (lf 14026940559) (lf 963865983540887598) (lf 14026940559) (lf 14026940559)) (node (lf 12819161239) (lf 140752723279892) (lf 12819161239) (lf 12819161239)) (node (lf 134705812644005) (lf 122060555862038) (lf 134705812644005) (lf 134705812644005)) (lf 3457327)) (node (node (lf 6107127819) (lf 1144013269855109172) (lf 6107127819) (lf 6107127819)) (node (lf 97926090784102505085681668) (lf 1022435875017654328) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1663147) (lf 999913477223612448) (lf 1663147) (lf 1663147)) (lf 3309929)) (node (node (lf 88859811084653856798556166) (lf 1035945568885194828) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027382927) (lf 140750240186380) (lf 14027382927) (lf 14027382927)) (node (lf 811091) (lf 14899724348) (lf 811091) (lf 811091)) (lf 98965106982964))) (node (node (node (lf 1253521) (lf 1144034161046044762) (lf 1253521) (lf 1253521)) (node (lf 7583703057) (lf 1135033558256894048) (lf 7583703057) (lf 7583703057)) (node (lf 14564384921) (lf 936830091722719252) (lf 14564384921) (lf 14564384921)) (lf 141304291885296)) (node (node (lf 12013707411) (lf 9298140893534214635566) (lf 12013707411) (lf 12013707411)) (node (lf 12416622745) (lf 140752723329050) (lf 12416622745) (lf 12416622745)) (node (lf 1044962122311188646) (lf 122056125939738) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3375425)) (node (node (lf 14832328845) (lf 1144016568389828666) (lf 14832328845) (lf 14832328845)) (node (lf 14430036163) (lf 14765506659) (lf 14430036163) (lf 14430036163)) (node (lf 7584211047) (lf 1153029267752779812) (lf 7584211047) (lf 7584211047)) (lf 3449251)) (node (node (lf 3825606697) (lf 1144039658134208588) (lf 3825606697) (lf 3825606697)) (node (lf 1071978770662473870) (lf 7231817309306648477710) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8389566549) (lf 17181671484) (lf 8389566549) (lf 8389566549)) (lf 963872583764852794)))) (node (node (node (node (lf 1138823) (lf 131950321729612) (lf 1138823) (lf 1138823)) (node (lf 1400971) (lf 126450683084884) (lf 1400971) (lf 1400971)) (node (lf 14430134467) (lf 122055320633358) (lf 14430134467) (lf 14430134467)) (node (lf 17248887001) (lf 8560262142076933308496) (lf 17248887001) (lf 17248887001))) (node (node (lf 1155085) (lf 1135033558995271782) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 124809469067276) (lf 12550824083) (lf 12550824083)) (node (lf 9224362949183415074970) (lf 855771900197208086) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326221)) (node (node (lf 10268893331) (lf 8855274923874838855732) (lf 10268893331) (lf 10268893331)) (node (lf 17114325179) (lf 1022424878559035428) (lf 17114325179) (lf 17114325179)) (node (lf 15638241449) (lf 1153018272367902752) (lf 15638241449) (lf 15638241449)) (lf 3211609)) (node (node (lf 794657) (lf 9298140900131284402234) (lf 794657) (lf 794657)) (node (lf 14564270277) (lf 140752723837016) (lf 14564270277) (lf 14564270277)) (node (lf 13577312605488510992432) (lf 122057602334768) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 810743599364210734))) (node (node (node (lf 1155205) (lf 131950455947348) (lf 1155205) (lf 1155205)) (node (lf 129753781928076) (lf 8855419057754612645974) (lf 129753781928076) (lf 129753781928076)) (node (lf 12618104419557713788950) (lf 5682272796012252938260) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2056379)) (node (node (lf 2214731791) (lf 9371756733043346669614) (lf 2214731791) (lf 2214731791)) (node (lf 1098979476296319124) (lf 1022407285298987028) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 811043) (lf 140747555176470) (lf 811043) (lf 811043)) (lf 3522847)) (node (node (lf 12416393367) (lf 9298122882434240004148) (lf 12416393367) (lf 12416393367)) (node (lf 5570617411) (lf 1022424879364341808) (lf 5570617411) (lf 5570617411)) (node (lf 1941731) (lf 936853186835775520) (lf 1941731) (lf 1941731)) (lf 3514795)) (node (node (lf 11342749859) (lf 9372080998813587701818) (lf 11342749859) (lf 11342749859)) (node (lf 44535388872717) (lf 990879888347234316) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445818464107210014896) (lf 122058139205688) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 1135002772535476270))) (node (node (node (lf 598033) (lf 119855693693018) (lf 598033) (lf 598033)) (node (lf 105015105904783) (lf 1144034160576036954) (lf 105015105904783) (lf 105015105904783)) (node (lf 999917328870719638) (lf 999887088138846228) (lf 999917328870719638) (lf 999917328870719638)) (lf 210015244730486)) (node (node (lf 11879587985) (lf 1144009971320061998) (lf 11879587985) (lf 11879587985)) (node (lf 104465954029718) (lf 1022424877619511318) (lf 104465954029718) (lf 104465954029718)) (node (lf 9003074083391570215076) (lf 6125039693076896153626) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309873)) (node (node (lf 12550627475) (lf 9298194940028278063156) (lf 12550627475) (lf 12550627475)) (node (lf 1026930679425286276) (lf 15235268668) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389533805) (lf 1153040262600785952) (lf 8389533805) (lf 8389533805)) (lf 3285391)) (node (node (lf 15503532199) (lf 119853210615884) (lf 15503532199) (lf 15503532199)) (node (lf 14966939847) (lf 5534689832924518449166) (lf 14966939847) (lf 14966939847)) (node (lf 2056437) (lf 140750642249788) (lf 2056437) (lf 2056437)) (lf 1080962875676033076))) (node (node (node (lf 1646745) (lf 126452897726560) (lf 1646745) (lf 1646745)) (node (lf 16174686353) (lf 1144052852273938528) (lf 16174686353) (lf 16174686353)) (node (lf 1558312547387064346) (lf 140750240251924) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3260675)) (node (node (lf 14161207443) (lf 1080959575597514798) (lf 14161207443) (lf 14161207443)) (node (lf 11585104750433446281258) (lf 1022418281220735008) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 57731273498665) (lf 1044939577490210842) (lf 57731273498665) (lf 57731273498665)) (lf 3547567)) (node (node (lf 14832279693) (lf 1026922976333430842) (lf 14832279693) (lf 14832279693)) (node (lf 1646665) (lf 17181925566) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 8560118003799113007142) (lf 7449927727) (lf 7449927727)) (lf 3391869)) (node (node (lf 11879653543) (lf 1135039055815114828) (lf 11879653543) (lf 11879653543)) (node (lf 53331750395921) (lf 6125039686479826386958) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852433461) (lf 120960239255632) (lf 7852433461) (lf 7852433461)) (lf 1035930177802911802))))) (node (node (node (node (node (lf 155655) (lf 1144016568860000314) (lf 155655) (lf 155655)) (node (lf 15637749925) (lf 1026938369496236116) (lf 15637749925) (lf 15637749925)) (node (lf 12396716473473078722576) (lf 990879888481452046) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16980549813) (lf 17181671614) (lf 16980549813) (lf 16980549813))) (node (node (lf 2885787659) (lf 139647037456480) (lf 2885787659) (lf 2885787659)) (node (lf 3557187603) (lf 9298240003512342544486) (lf 3557187603) (lf 3557187603)) (node (lf 122610379350219) (lf 140752253517844) (lf 122610379350219) (lf 122610379350219)) (lf 3383707)) (node (node (lf 46732801155093) (lf 8855473078959908634670) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276699) (lf 1022431475360464928) (lf 105015911276699) (lf 105015911276699)) (node (lf 13282128667113555558440) (lf 140752253567002) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342663)) (node (node (lf 120956615032972) (lf 8043744288718243676218) (lf 120956615032972) (lf 120956615032972)) (node (lf 5436416069) (lf 124809469526084) (lf 5436416069) (lf 5436416069)) (node (lf 16175194287) (lf 1153029267886997542) (lf 16175194287) (lf 16175194287)) (lf 3539325))) (node (node (node (lf 1335435) (lf 138547525812300) (lf 1335435) (lf 1335435)) (node (lf 11879669925) (lf 1135032458745249876) (lf 11879669925) (lf 11879669925)) (node (lf 48933972369429) (lf 1044939576684904462) (lf 48933972369429) (lf 48933972369429)) (node (lf 140753864818872) (lf 122060556402776) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1155211) (lf 1135039056553410672) (lf 1155211) (lf 1155211)) (node (lf 31339638464533) (lf 1022407284896333838) (lf 31339638464533) (lf 31339638464533)) (node (lf 140202699612375) (lf 999887088273063958) (lf 140202699612375) (lf 140202699612375)) (lf 3195157)) (node (node (lf 2214797335) (lf 981883680853688372) (lf 2214797335) (lf 2214797335)) (node (lf 4094107681) (lf 124809469263908) (lf 4094107681) (lf 4094107681)) (node (lf 893027) (lf 999900283083882528) (lf 893027) (lf 893027)) (lf 3391835)) (node (node (lf 87650737709102135901454371) (lf 1135009369001033786) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8560262142083443769540) (lf 17181925598) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 141303419363537) (lf 1153029268558086192) (lf 141303419363537) (lf 141303419363537)) (lf 963865986695086126))) (node (node (node (lf 122887) (lf 139646433132551) (lf 122887) (lf 122887)) (node (lf 11142328842871013457958) (lf 9298185951520720978006) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 122610110881991) (lf 1153003977911222292) (lf 122610110881991) (lf 122610110881991)) (lf 1711436586065690684)) (node (node (lf 5435957261) (lf 837765194645454894) (lf 5435957261) (lf 5435957261)) (node (lf 12416606359) (lf 124807321649172) (lf 12416606359) (lf 12416606359)) (node (lf 1876069) (lf 140750240268310) (lf 1876069) (lf 1876069)) (lf 3260709)) (node (node (lf 12416458905) (lf 8855419039062914973748) (lf 12416458905) (lf 12416458905)) (node (lf 14161633475) (lf 1044959919931719728) (lf 14161633475) (lf 14161633475)) (node (lf 2056431) (lf 7674728328156437577760) (lf 2056431) (lf 2056431)) (lf 3506533)) (node (node (lf 15369314469) (lf 126450682986572) (lf 15369314469) (lf 15369314469)) (node (lf 12249124497688531386380) (lf 7674638245168773726220) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974965) (lf 140750240546872) (lf 974965) (lf 974965)) (lf 837768495797583924))) (node (node (node (lf 1253511) (lf 1080983766262743130) (lf 1253511) (lf 1253511)) (node (lf 8781442908838841073806) (lf 9298194960918998990938) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53332287332425) (lf 6789194534027151147028) (lf 53332287332425) (lf 53332287332425)) (lf 141304358756543)) (node (node (lf 1812111379) (lf 1144009971320127534) (lf 1812111379) (lf 1812111379)) (node (lf 1405154423310975000) (lf 1022408385213284378) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 108203214782563847118798886) (lf 999887088541499418) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359035)) (node (node (lf 120409073868947) (lf 963872580610654266) (lf 120409073868947) (lf 120409073868947)) (node (lf 56630687883331) (lf 15235530812) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175177957) (lf 140752387833888) (lf 16175177957) (lf 16175177957)) (lf 3482023)) (node (node (lf 1384489) (lf 1144034160575987788) (lf 1384489) (lf 1384489)) (node (lf 16040648847) (lf 6124994650483552600078) (lf 16040648847) (lf 16040648847)) (node (lf 2056371) (lf 122059749982268) (lf 2056371) (lf 2056371)) (lf 1144013270325116980)))) (node (node (node (node (lf 286731) (lf 9060384844) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 119853210615892) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1153012773601722382) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 7969930296323065118788) (lf 7986798679) (lf 7986798679))) (node (node (lf 13624254603) (lf 1135032459483644004) (lf 13624254603) (lf 13624254603)) (node (lf 12550840499) (lf 1022395190134030348) (lf 12550840499) (lf 12550840499)) (node (lf 121510733373595) (lf 7231817313704694988822) (lf 121510733373595) (lf 121510733373595)) (lf 3260681)) (node (node (lf 12147925139) (lf 9372080992216517935150) (lf 12147925139) (lf 12147925139)) (node (lf 1126002723126591642) (lf 1044959918857977888) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15638257893) (lf 1153012774809681952) (lf 15638257893) (lf 15638257893)) (lf 3490125)) (node (node (lf 2214780943) (lf 8855401027962940342330) (lf 2214780943) (lf 2214780943)) (node (lf 7047094345) (lf 124809335406672) (lf 7047094345) (lf 7047094345)) (node (lf 2089199) (lf 999900284157624368) (lf 2089199) (lf 2089199)) (lf 3441023))) (node (node (node (lf 1597603) (lf 139647037456460) (lf 1597603) (lf 1597603)) (node (lf 15906250917) (lf 1144040757645852756) (lf 15906250917) (lf 15906250917)) (node (lf 12544308436063486623764) (lf 990906276760911886) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1024123) (lf 140753059414120) (lf 1024123) (lf 1024123))) (node (node (lf 3154239499) (lf 1144052852273938439) (lf 3154239499) (lf 3154239499)) (node (lf 101716973740197) (lf 1022424877082640398) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287299617) (lf 855780696290361366) (lf 53332287299617) (lf 53332287299617)) (lf 3326229)) (node (node (lf 3825410069) (lf 1144013269854945332) (lf 3825410069) (lf 3825410069)) (node (lf 175925887434800) (lf 124805710315558) (lf 175925887434800) (lf 175925887434800)) (node (lf 909387) (lf 936836688792485920) (lf 909387) (lf 909387)) (lf 3539291)) (node (node (lf 1351717) (lf 9298185936127558189114) (lf 1351717) (lf 1351717)) (node (lf 6107521035) (lf 999881590043754508) (lf 6107521035) (lf 6107521035)) (node (lf 141303419347121) (lf 122060556075056) (lf 141303419347121) (lf 141303419347121)) (lf 1026916381478387758))) (node (node (node (lf 1171591) (lf 117656804655190) (lf 1171591) (lf 1171591)) (node (lf 97318524510351) (lf 9298239994716249522262) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609976631447) (lf 6493974571253223391252) (lf 122609976631447) (lf 122609976631447)) (lf 1153060609606975724)) (node (node (lf 9731956877) (lf 9297996778346138517550) (lf 9731956877) (lf 9731956877)) (node (lf 12819259559) (lf 1022435872601735188) (lf 12819259559) (lf 12819259559)) (node (lf 107598678076773038304280644) (lf 999913476552523798) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359023)) (node (node (lf 1269787) (lf 1035926877187604532) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 124807321944120) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859755) (lf 1153029267484344352) (lf 1859755) (lf 1859755)) (lf 3211625)) (node (node (lf 56628003282983) (lf 981902372551442508) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027415695) (lf 122055186415628) (lf 14027415695) (lf 14027415695)) (node (lf 974947) (lf 114361960628284) (lf 974947) (lf 974947)) (lf 98964972666932))) (node (node (node (lf 1253509) (lf 1135026961791287386) (lf 1253509) (lf 1253509)) (node (lf 1450033) (lf 9372081016405773746266) (lf 1450033) (lf 1450033)) (node (lf 12691792317210438467608) (lf 7674674278363839266836) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 17249067261)) (node (node (lf 5570256915) (lf 9371909855430677545006) (lf 5570256915) (lf 5570256915)) (node (lf 1515689) (lf 1022431474957811738) (lf 1515689) (lf 1515689)) (node (lf 1071984270166999238) (lf 999895884634652698) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3506491)) (node (node (lf 14832378011) (lf 1035930175722324026) (lf 14832378011) (lf 14832378011)) (node (lf 14430052551) (lf 124807724646468) (lf 14430052551) (lf 14430052551)) (node (lf 1941733) (lf 936838887815741476) (lf 1941733) (lf 1941733)) (lf 3424627)) (node (node (lf 7046766631) (lf 138546787385420) (lf 7046766631) (lf 7046766631)) (node (lf 1071971074081079438) (lf 999881590177972238) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1126034062429536434) (lf 140751984590908) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 102263641702458)))) (node (node (node (node (lf 1138821) (lf 119855827861580) (lf 1138821) (lf 1138821)) (node (lf 1433771) (lf 1135026961187029076) (lf 1433771) (lf 1433771)) (node (lf 6107619411) (lf 999900281875922958) (lf 6107619411) (lf 6107619411)) (node (lf 16443580633) (lf 122060556238916) (lf 16443580633) (lf 16443580633))) (node (node (lf 11476885643) (lf 1080990363332509798) (lf 11476885643) (lf 11476885643)) (node (lf 1466531) (lf 1022431474018287628) (lf 1466531) (lf 1466531)) (node (lf 9224371956933029675210) (lf 6125039690877872898070) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195149)) (node (node (lf 5838675991) (lf 8043618184630142189620) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860085) (lf 1022413883442593828) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257833) (lf 7674638256163890004000) (lf 15638257833) (lf 15638257833)) (lf 3473749)) (node (node (lf 157232310435854) (lf 8412697184591615311930) (lf 157232310435854) (lf 157232310435854)) (node (lf 14564270279) (lf 140752723771472) (lf 14564270279) (lf 14564270279)) (node (lf 62129856913489) (lf 882802288551755824) (lf 62129856913489) (lf 62129856913489)) (lf 138547525812229))) (node (node (node (lf 172037) (lf 9060483156) (lf 172037) (lf 172037)) (node (lf 129754184630436) (lf 981902372954128470) (lf 129754184630436) (lf 129754184630436)) (node (lf 48934106488855) (lf 140752253468686) (lf 48934106488855) (lf 48934106488855)) (lf 2072827)) (node (node (lf 783705509597364358) (lf 8043591159733843034158) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702591025301) (lf 1044959917650018318) (lf 134702591025301) (lf 134702591025301)) (node (lf 1585320401054597152) (lf 104463671459862) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326231)) (node (node (lf 5973155865) (lf 1080962874132299828) (lf 5973155865) (lf 5973155865)) (node (lf 1441184869865881632) (lf 1044959919260631078) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 614443) (lf 140748226265120) (lf 614443) (lf 614443)) (lf 3440993)) (node (node (lf 10773348921001831055364) (lf 9371981919621785370682) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698504387) (lf 720652910220017676) (lf 14698504387) (lf 14698504387)) (node (lf 132506789224625) (lf 104465953161272) (lf 132506789224625) (lf 132506789224625)) (lf 1080959577006932014))) (node (node (node (lf 204807) (lf 1135024762163740677) (lf 204807) (lf 204807)) (node (lf 105015240155279) (lf 1035947767908532314) (lf 105015240155279) (lf 105015240155279)) (node (lf 999917878962176150) (lf 7674566191972782178324) (lf 999917878962176150) (lf 999917878962176150)) (lf 2089087)) (node (node (lf 10805715085) (lf 981880382318805038) (lf 10805715085) (lf 10805715085)) (node (lf 104465954128038) (lf 1022401787874983958) (lf 104465954128038) (lf 104465954128038)) (node (lf 128108474179749) (lf 140752253534230) (lf 128108474179749) (lf 128108474179749)) (lf 3211569)) (node (node (lf 6107389979) (lf 9298185932829023305780) (lf 6107389979) (lf 6107389979)) (node (lf 97926681115941660810297348) (lf 124809335210040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9224444023323630321834) (lf 8560226086891635212320) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359083)) (node (node (lf 10847144904496058220550) (lf 1080981565829988428) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 16040845521) (lf 1153040261258608652) (lf 16040845521) (lf 16040845521)) (node (lf 811059) (lf 17181425724) (lf 811059) (lf 811059)) (lf 1026919680013271092))) (node (node (node (lf 1384593) (lf 1144034161180262490) (lf 1384593) (lf 1384593)) (node (lf 11216124826914795094032) (lf 1144040757645852768) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311374549144) (lf 120956211658772) (lf 119311374549144) (lf 119311374549144)) (lf 3162371)) (node (node (lf 14161191059) (lf 9371927869829187059758) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 1022407286104293408) (lf 1531963) (lf 1531963)) (node (lf 1071983720075411622) (lf 140747823611930) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408193)) (node (node (lf 10805747853) (lf 963872580610719802) (lf 10805747853) (lf 10805747853)) (node (lf 15503777987) (lf 15235514558) (lf 15503777987) (lf 15503777987)) (node (lf 8523751535) (lf 6789194543922755797030) (lf 8523751535) (lf 8523751535)) (lf 3187075)) (node (node (lf 7046832169) (lf 1080990361923141708) (lf 7046832169) (lf 7046832169)) (node (lf 1712209) (lf 7305604285601620901902) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 17181687868) (lf 8389566517) (lf 8389566517)) (lf 102263507648570)))) (node (node (node (node (lf 1204359) (lf 131950455947340) (lf 1204359) (lf 1204359)) (node (lf 12550791339) (lf 131948912312404) (lf 12550791339) (lf 12550791339)) (node (lf 14430134419) (lf 140747018305550) (lf 14430134419) (lf 14430134419)) (node (lf 17248886969) (lf 1153040265822011472) (lf 17248886969) (lf 17248886969))) (node (node (lf 1206973497100812292) (lf 1144040758115811430) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1482805) (lf 140752723214348) (lf 1482805) (lf 1482805)) (node (lf 9224371956382669815962) (lf 7231844335302459260950) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162383)) (node (node (lf 14429659287) (lf 9297996781644673400884) (lf 14429659287) (lf 14429659287)) (node (lf 140200551866543) (lf 1022425978070679588) (lf 140200551866543) (lf 140200551866543)) (node (lf 16175145161) (lf 855785095008026656) (lf 16175145161) (lf 16175145161)) (lf 3227993)) (node (node (lf 6509830169) (lf 9371927876426256826426) (lf 6509830169) (lf 6509830169)) (node (lf 15638012101) (lf 15235530972) (lf 15638012101) (lf 15638012101)) (node (lf 13577312605488510795824) (lf 1044931877553012784) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 837765197128482862))) (node (node (node (lf 1220741) (lf 138547391594580) (lf 1220741) (lf 1220741)) (node (lf 129754184581260) (lf 9298140915524447191126) (lf 129754184581260) (lf 129754184581260)) (node (lf 12618104419007622332438) (lf 5903633724897170210836) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2072701)) (node (node (lf 3288473615) (lf 837765193303277614) (lf 3288473615) (lf 3288473615)) (node (lf 9002839869819446395028) (lf 1022408384810631188) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1876195) (lf 936853186164686870) (lf 1876195) (lf 1876195)) (lf 3457315)) (node (node (lf 14563877015) (lf 9371909858729212428340) (lf 14563877015) (lf 14563877015)) (node (lf 13356277955) (lf 1022431476434206768) (lf 13356277955) (lf 13356277955)) (node (lf 2056429) (lf 972881983854805024) (lf 2056429) (lf 2056429)) (lf 3375461)) (node (node (lf 12148056227) (lf 117653516222540) (lf 12148056227) (lf 12148056227)) (node (lf 59928820162573) (lf 999887087601975308) (lf 59928820162573) (lf 59928820162573)) (node (lf 8892402629997261095088) (lf 1044936275599523896) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 1135002772669693998))) (node (node (node (lf 598057) (lf 119855827910746) (lf 598057) (lf 598057)) (node (lf 105015105872015) (lf 8855464095949909688410) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777753) (lf 8560009907512451268628) (lf 1777753) (lf 1777753)) (lf 210015244730478)) (node (node (lf 14027071633) (lf 981880382318870574) (lf 14027071633) (lf 14027071633)) (node (lf 104465551376534) (lf 1022425977131155478) (lf 104465551376534) (lf 104465551376534)) (node (lf 1892455) (lf 855771900465643546) (lf 1892455) (lf 1892455)) (lf 3424565)) (node (node (lf 14698111123) (lf 9298239976024551850036) (lf 14698111123) (lf 14698111123)) (node (lf 125357547602052) (lf 124807723647036) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584194637) (lf 122060555943968) (lf 7584194637) (lf 7584194637)) (lf 3375473)) (node (node (lf 11745419427) (lf 1026940568519524428) (lf 11745419427) (lf 11745419427)) (node (lf 13624729743) (lf 5682263785514463297550) (lf 13624729743) (lf 13624729743)) (node (lf 2007267) (lf 120959567183932) (lf 2007267) (lf 2007267)) (lf 1135006070465789957))) (node (node (node (lf 1646761) (lf 131950321729632) (lf 1646761) (lf 1646761)) (node (lf 1080961229026295952) (lf 9371981942711529554020) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1558312547386998810) (lf 1153029266679037972) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3293443)) (node (node (lf 12013756563) (lf 1135002771931267118) (lf 12013756563) (lf 12013756563)) (node (lf 11585104750433446281242) (lf 124805307662368) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 62129454243913) (lf 140750240301082) (lf 62129454243913) (lf 62129454243913)) (lf 3342661)) (node (node (lf 87971266199692) (lf 1035930175722389562) (lf 87971266199692) (lf 87971266199692)) (node (lf 4899528773) (lf 1022425980218163268) (lf 4899528773) (lf 4899528773)) (node (lf 8523735087) (lf 120957419618342) (lf 8523735087) (lf 8523735087)) (lf 3416479)) (node (node (lf 12416524455) (lf 1144046255204073548) (lf 12416524455) (lf 12416524455)) (node (lf 62127843418129) (lf 720654009731645454) (lf 62127843418129) (lf 62127843418129)) (node (lf 2072821) (lf 140751448555600) (lf 2072821) (lf 2072821)) (lf 1035930177937129530))))) (node (node (node (node (node (lf 286727) (lf 1144016568389681159) (lf 286727) (lf 286727)) (node (lf 12416589993) (lf 1080981565829988436) (lf 12416589993) (lf 12416589993)) (node (lf 16174948553) (lf 999887087736193038) (lf 16174948553) (lf 16174948553)) (node (lf 16443547829) (lf 17181687998) (lf 16443547829) (lf 16443547829))) (node (node (lf 2885902347) (lf 1035953267547095140) (lf 2885902347) (lf 2885902347)) (node (lf 3959840803) (lf 9372026979807314968678) (lf 3959840803) (lf 3959840803)) (node (lf 122610379350171) (lf 140752387735572) (lf 122610379350171) (lf 122610379350171)) (lf 3178761)) (node (node (lf 10182836929063844724740) (lf 9298194936729743179822) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126004372998078634) (lf 1022435873407041568) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13282160193960348811304) (lf 1044957169676255258) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375437)) (node (node (lf 120957017686156) (lf 963872581281824826) (lf 120957017686156) (lf 120957017686156)) (node (lf 5973286981) (lf 1044959921273897028) (lf 5973286981) (lf 5973286981)) (node (lf 17114718439) (lf 990906278371524646) (lf 17114718439) (lf 17114718439)) (lf 3359103))) (node (node (node (lf 1597579) (lf 139646433067013) (lf 1597579) (lf 1597579)) (node (lf 11879669901) (lf 1144039658134208596) (lf 11879669901) (lf 11879669901)) (node (lf 48933972254741) (lf 140750240202766) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753864687800) (lf 140752254074968) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 1187981) (lf 1144046255673950320) (lf 1187981) (lf 1187981)) (node (lf 33538661720085) (lf 1022408384407977998) (lf 33538661720085) (lf 33538661720085)) (node (lf 17114587355) (lf 8560009908611962896406) (lf 17114587355) (lf 17114587355)) (lf 3227925)) (node (node (lf 3825410071) (lf 98962489573428) (lf 3825410071) (lf 3825410071)) (node (lf 4094042145) (lf 1044959919126413348) (lf 4094042145) (lf 4094042145)) (node (lf 893003) (lf 8560118000500578123808) (lf 893003) (lf 893003)) (lf 3440987)) (node (node (lf 11208532131) (lf 1144016568389992506) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 140753059471464) (lf 1663051) (lf 1663051)) (node (lf 141303419363505) (lf 1153030368069730352) (lf 141303419363505) (lf 141303419363505)) (lf 981880385338818606))) (node (node (node (lf 188423) (lf 139647037456468) (lf 188423) (lf 188423)) (node (lf 11142328842871013457934) (lf 9371972927815693402198) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 122610110881943) (lf 5903651739295679725588) (lf 122610110881943) (lf 122610110881943)) (lf 14020088513050675347516)) (node (node (lf 3288604689) (lf 8412553062806469427246) (lf 3288604689) (lf 3288604689)) (node (lf 12819308711) (lf 1022424877485293588) (lf 12819308711) (lf 12819308711)) (node (lf 59930430971973) (lf 990899680227917846) (lf 59930430971973) (lf 59930430971973)) (lf 3162407)) (node (node (lf 14563942553) (lf 9298140896832749518900) (lf 14563942553) (lf 14563942553)) (node (lf 8338874188302428700867) (lf 140752723509296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958091) (lf 990899680899006496) (lf 1958091) (lf 1958091)) (lf 3408231)) (node (node (lf 15369412773) (lf 131948912214092) (lf 15369412773) (lf 15369412773)) (node (lf 12249124496039062568972) (lf 1153018271025725452) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 958563) (lf 990906279579484216) (lf 958563) (lf 958563)) (lf 98961147199493))) (node (node (node (lf 1384583) (lf 1080983764853276679) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715651726) (lf 9371981937213971415130) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53332287332377) (lf 792714902304587796) (lf 53332287332377) (lf 53332287332377)) (lf 1153061709118554334)) (node (node (lf 5570207763) (lf 8043744282121173909550) (lf 5570207763) (lf 5570207763)) (node (lf 12416622761) (lf 1022413882771505178) (lf 12416622761) (lf 12416622761)) (node (lf 108203214782563297027211302) (lf 8560009910810986151962) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391803)) (node (node (lf 981886983751221386) (lf 981886979388571706) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12027664485213765386246) (lf 127558583386172) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16980517101) (lf 1153049058693939232) (lf 16980517101) (lf 16980517101)) (lf 3539313)) (node (node (lf 2751782949) (lf 125351037239372) (lf 2751782949) (lf 2751782949)) (node (lf 16040845455) (lf 855766402102116366) (lf 16040845455) (lf 16040845455)) (node (lf 1859795) (lf 140751447654460) (lf 1859795) (lf 1859795)) (lf 1144013270459334708)))) (node (node (node (node (lf 286739) (lf 117653516156933) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 1026940568519524436) (lf 3959808043) (lf 3959808043)) (node (lf 5839167571) (lf 855780695753490446) (lf 5839167571) (lf 5839167571)) (node (lf 17248985321) (lf 8560226106682844512324) (lf 17248985321) (lf 17248985321))) (node (node (lf 10403045515) (lf 1144039658604183652) (lf 10403045515) (lf 10403045515)) (node (lf 12148170915) (lf 1022405085738827788) (lf 12148170915) (lf 12148170915)) (node (lf 122610245066907) (lf 7305604289999667413014) (lf 122610245066907) (lf 122610245066907)) (lf 3293449)) (node (node (lf 12147957909) (lf 837768491838160948) (lf 12147957909) (lf 12147957909)) (node (lf 9224227823600260169882) (lf 140752723378208) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16175145191) (lf 6789194540624220913696) (lf 16175145191) (lf 16175145191)) (lf 3244369)) (node (node (lf 1812127759) (lf 9298122885732774887482) (lf 1812127759) (lf 1812127759)) (node (lf 7047159881) (lf 138003474939984) (lf 7047159881) (lf 7047159881)) (node (lf 17114718383) (lf 8560118009296671146032) (lf 17114718383) (lf 17114718383)) (lf 3473791))) (node (node (node (lf 7158066364012550996100) (lf 119855693643860) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906250893) (lf 1135039055815114836) (lf 15906250893) (lf 15906250893)) (node (lf 12544308434414017740820) (lf 1153035863346249742) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1040507) (lf 140753059430504) (lf 1040507) (lf 1040507))) (node (node (lf 9961448974183116652550) (lf 1144052852877934716) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740181) (lf 1022425976594284558) (lf 101716973740181) (lf 101716973740181)) (node (lf 193520556769360) (lf 999895884366217238) (lf 193520556769360) (lf 193520556769360)) (lf 3162391)) (node (node (lf 5972893717) (lf 981883680853753908) (lf 5972893717) (lf 5972893717)) (node (lf 175925887434784) (lf 1022424878693253158) (lf 175925887434784) (lf 175925887434784)) (node (lf 909355) (lf 120957016965152) (lf 909355) (lf 909355)) (lf 3318163)) (node (node (lf 55528894275619) (lf 9371972912422530613306) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663171) (lf 855768600991186956) (lf 1663171) (lf 1663171)) (node (lf 132507057660081) (lf 140752253747248) (lf 132507057660081) (lf 132507057660081)) (lf 1035923580733145134))) (node (node (node (lf 1237127) (lf 1035945570965700694) (lf 1237127) (lf 1237127)) (node (lf 105015240155303) (lf 9372026971011221946454) (lf 105015240155303) (lf 105015240155303)) (node (lf 118211661586583) (lf 6789122476433113088020) (lf 118211661586583) (lf 118211661586583)) (lf 1153060609606975708)) (node (node (lf 10805715087) (lf 9371783754641110941742) (lf 10805715087) (lf 10805715087)) (node (lf 12819259543) (lf 124809334915092) (lf 12819259543) (lf 12819259543)) (node (lf 107598678076773038304280612) (lf 1153035863883120662) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408175)) (node (node (lf 3959644179) (lf 1080962874132398132) (lf 3959644179) (lf 3959644179)) (node (lf 55531042054213) (lf 1022424879901212728) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056395) (lf 990900780410650656) (lf 2056395) (lf 2056395)) (lf 3228009)) (node (node (lf 56628003266595) (lf 117654187327564) (lf 56628003266595) (lf 56628003266595)) (node (lf 14966988999) (lf 140746884087820) (lf 14966988999) (lf 14966988999)) (node (lf 974931) (lf 118760007204924) (lf 974931) (lf 974931)) (lf 98965106884660))) (node (node (node (lf 1384581) (lf 1135026961187028999) (lf 1384581) (lf 1384581)) (node (lf 3288719401) (lf 1135032458745249888) (lf 3288719401) (lf 3288719401)) (node (lf 12691792317210304249880) (lf 7969822183543728963604) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 17249067249)) (node (node (lf 10134659219) (lf 981880382721572910) (lf 10134659219) (lf 10134659219)) (node (lf 1515673) (lf 1022435873004388378) (lf 1515673) (lf 1515673)) (node (lf 1071984270166999206) (lf 1153018271965249562) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3522875)) (node (node (lf 10403094669) (lf 1080966172667117626) (lf 10403094669) (lf 10403094669)) (node (lf 15503794375) (lf 124808529952848) (lf 15503794375) (lf 15503794375)) (node (lf 2072813) (lf 140748494700580) (lf 2072813) (lf 2072813)) (lf 3539315)) (node (node (lf 3825541157) (lf 139646433230924) (lf 3825541157) (lf 3825541157)) (node (lf 1071978771065159822) (lf 1153003977508569102) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2007157) (lf 14899970108) (lf 2007157) (lf 2007157)) (lf 102263507550266)))) (node (node (node (node (lf 1204357) (lf 9060483148) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 1144034160575987796) (lf 1400995) (lf 1400995)) (node (lf 6107586627) (lf 104463134588942) (lf 6107586627) (lf 6107586627)) (node (lf 16443580601) (lf 140752253911108) (lf 16443580601) (lf 16443580601))) (node (node (lf 13624369291) (lf 1080990363466727526) (lf 13624369291) (lf 13624369291)) (node (lf 1466515) (lf 1022435872064864268) (lf 1466515) (lf 1466515)) (node (lf 9224371956933029675162) (lf 6493974572352735019030) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244301)) (node (node (lf 5838659603) (lf 837768493180338228) (lf 5838659603) (lf 5838659603)) (node (lf 8389107765) (lf 1022418281489170468) (lf 8389107765) (lf 8389107765)) (node (lf 16175145189) (lf 990888685782564896) (lf 16175145189) (lf 16175145189)) (lf 3490133)) (node (node (lf 1318945) (lf 8486484160886587736122) (lf 1318945) (lf 1318945)) (node (lf 15638012103) (lf 124809335472216) (lf 15638012103) (lf 15638012103)) (node (lf 62129454063665) (lf 936845484885508144) (lf 62129454063665) (lf 62129454063665)) (lf 139647037456389))) (node (node (node (lf 303109) (lf 126452897726548) (lf 303109) (lf 303109)) (node (lf 1062946280492531852) (lf 8412697199984778100822) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 65426915254295) (lf 1044957168870948878) (lf 65426915254295) (lf 65426915254295)) (lf 2089211)) (node (node (lf 1187857) (lf 810743596881182766) (lf 1187857) (lf 1187857)) (node (lf 828761849185206420) (lf 140752723230734) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 827491) (lf 120956345876502) (lf 827491) (lf 827491)) (lf 3359007)) (node (node (lf 10268893333) (lf 1135006070466052148) (lf 10268893333) (lf 10268893333)) (node (lf 1597507) (lf 1022418282294476848) (lf 1597507) (lf 1597507)) (node (lf 109412288176133264657432618) (lf 882809991307231264) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473761)) (node (node (lf 10773348927598900822020) (lf 9298239979323086733370) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14698504331) (lf 855771899526119436) (lf 14698504331) (lf 14698504331)) (node (lf 141303419117745) (lf 936849882932019256) (lf 141303419117745) (lf 141303419117745)) (lf 1080959575597105159))) (node (node (node (lf 204817) (lf 1135024762902249558) (lf 204817) (lf 204817)) (node (lf 131404458762415) (lf 1080983764853325914) (lf 131404458762415) (lf 131404458762415)) (node (lf 972895731106496662) (lf 7969714097152671875092) (lf 972895731106496662) (lf 972895731106496662)) (lf 1720444884832141422)) (node (node (lf 11879456909) (lf 1080959575597350958) (lf 11879456909) (lf 11879456909)) (node (lf 104465954128022) (lf 1022405086409916438) (lf 104465954128022) (lf 104465954128022)) (node (lf 9003074085041039229124) (lf 1044957169407819798) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244337)) (node (node (lf 50031738707987) (lf 9371972909123995729972) (lf 50031738707987) (lf 50031738707987)) (node (lf 97926681115943860034904068) (lf 1044959920468590648) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1941613) (lf 1153035864554209312) (lf 1941613) (lf 1941613)) (lf 3391851)) (node (node (lf 10847144907794660253702) (lf 1135024762163740748) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14966988943) (lf 140752253452300) (lf 14966988943) (lf 14966988943)) (node (lf 679987) (lf 120959432949820) (lf 679987) (lf 679987)) (lf 1026919680147488820))) (node (node (node (lf 1646737) (lf 125353251864672) (lf 1646737) (lf 1646737)) (node (lf 16174686383) (lf 1135039055815114848) (lf 16174686383) (lf 16174686383)) (node (lf 1794139) (lf 122055723286548) (lf 1794139) (lf 1794139)) (lf 3195139)) (node (node (lf 10403111059) (lf 1026916379263762478) (lf 10403111059) (lf 10403111059)) (node (lf 33539064487963) (lf 1022408385615937568) (lf 33539064487963) (lf 33539064487963)) (node (lf 1908841) (lf 936853186433122330) (lf 1908841) (lf 1908841)) (lf 3473729)) (node (node (lf 14832378005) (lf 981886979388637242) (lf 14832378005) (lf 14832378005)) (node (lf 15503909063) (lf 15235530942) (lf 15503909063) (lf 15503909063)) (node (lf 7584210991) (lf 8560081975002093977638) (lf 7584210991) (lf 7584210991)) (lf 3219847)) (node (node (lf 7046897705) (lf 1135033558256894028) (lf 7046897705) (lf 7046897705)) (node (lf 53331750395977) (lf 999883789201260558) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852564565) (lf 140753058463804) (lf 7852564565) (lf 7852564565)) (lf 102263641866298)))) (node (node (node (node (lf 1335431) (lf 138546787221509) (lf 1335431) (lf 1335431)) (node (lf 11745452171) (lf 138546787385428) (lf 11745452171) (lf 11745452171)) (node (lf 14698569923) (lf 936853185627815950) (lf 14698569923) (lf 14698569923)) (node (lf 17248755897) (lf 122060556337232) (lf 17248755897) (lf 17248755897))) (node (node (lf 9887797105876965343236) (lf 1144040758250029158) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 29140480991253) (lf 1022399588314824718) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980353243) (lf 7305631311597431685142) (lf 16980353243) (lf 16980353243)) (lf 3211535)) (node (node (lf 14429642899) (lf 9371783757939645825076) (lf 14429642899) (lf 14429642899)) (node (lf 17114325167) (lf 1022431475628900388) (lf 17114325167) (lf 17114325167)) (node (lf 16175145129) (lf 7674674284960909033504) (lf 16175145129) (lf 16175145129)) (lf 3277145)) (node (node (lf 6509830161) (lf 1026922976333529146) (lf 6509830161) (lf 6509830161)) (node (lf 14564335817) (lf 127558584336488) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488242360368) (lf 140749300006960) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 95666437718062))) (node (node (node (lf 1351813) (lf 138547525812308) (lf 1351813) (lf 1351813)) (node (lf 1433647) (lf 9371927891819419615318) (lf 1433647) (lf 1433647)) (node (lf 122610110882003) (lf 6789077440436839301140) (lf 122610110882003) (lf 122610110882003)) (lf 1711436586065756268)) (node (node (lf 5435957263) (lf 837765193840148526) (lf 5435957263) (lf 5435957263)) (node (lf 1098977826827436180) (lf 1022413882368851988) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1892579) (lf 120959030968342) (lf 1892579) (lf 1892579)) (lf 3178789)) (node (node (lf 10805780629) (lf 981883681256456244) (lf 10805780629) (lf 10805780629)) (node (lf 13624713411) (lf 1022435874480783408) (lf 13624713411) (lf 13624713411)) (node (lf 1941707) (lf 120959031050272) (lf 1941707) (lf 1941707)) (lf 3391845)) (node (node (lf 15369281699) (lf 119852807913548) (lf 15369281699) (lf 15369281699)) (node (lf 59928551661581) (lf 1153011673955860492) (lf 59928551661581) (lf 59928551661581)) (node (lf 9445818464107209818288) (lf 140749836877880) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 1144009971790233646))) (node (node (node (lf 79791760605869320014184452) (lf 1026940570868416602) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131404458746023) (lf 9298185953719744233562) (lf 131404458746023) (lf 131404458746023)) (node (lf 53332287348821) (lf 1153009475469443092) (lf 53332287348821) (lf 53332287348821)) (lf 1720444884832141422)) (node (node (lf 14027202705) (lf 95663954755630) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 124809334931478) (lf 1515577) (lf 1515577)) (node (lf 65428391796839) (lf 7231844337501482516506) (lf 65428391796839) (lf 65428391796839)) (lf 3178809)) (node (node (lf 12550627467) (lf 9372026952319524274228) (lf 12550627467) (lf 12550627467)) (node (lf 125357748953220) (lf 124808529051708) (lf 125357748953220) (lf 125357748953220)) (node (lf 8389501029) (lf 1044956070567280672) (lf 8389501029) (lf 8389501029)) (lf 3408241)) (node (node (lf 15503515811) (lf 1035947767908483148) (lf 15503515811) (lf 15503515811)) (node (lf 14966939791) (lf 5903624714399380570126) (lf 14966939791) (lf 14966939791)) (node (lf 2007251) (lf 140750776483900) (lf 2007251) (lf 2007251)) (lf 1135006071070359604))) (node (node (node (lf 7379454317793767374980) (lf 131950455947360) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1466419) (lf 9298240002412830916708) (lf 1466419) (lf 1466419)) (node (lf 12765696388194831515674) (lf 990906277163565076) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3416479)) (node (node (lf 14161240211) (lf 1144009971320225838) (lf 14161240211) (lf 14161240211)) (node (lf 11585104750433446215706) (lf 124807321747488) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 62129454243881) (lf 990899680496353306) (lf 62129454243881) (lf 62129454243881)) (lf 3211591)) (node (node (lf 990879889287708812) (lf 1080966172667183162) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 5436416071) (lf 1022431477776384068) (lf 5436416071) (lf 5436416071)) (node (lf 16175194343) (lf 1044926379994873894) (lf 16175194343) (lf 16175194343)) (lf 3441021)) (node (node (lf 15637749927) (lf 1144052852273938508) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192777) (lf 855771899660337166) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007269) (lf 120960776126552) (lf 2007269) (lf 2007269)) (lf 1135009369605242938))))))
set_option maxRecDepth 524288 in
private def p27094 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5147a9476b8efa1dac2ec468d8d1a017a7b1cf6302121c6c352c7770d493d8e1c3846e9ec3017c04e8f5f8d2a1a225d1c63917451a8636d872f0d413d761bc83f29eb712840c3476d8ee61db42ec471d8ee21c7234ec7750d393d6612a83ec9eaf18dc31c84aa8d2b1ddc34a4f55828e3d4e06d807e9ea3013402983ec9e9f081c28f85ba9e9b0e7c3114f4b81ba01fa7a4c0a704713d1e18b831312312e8e2508ba29e8b21dc43c807e9e87017c0da8f418d821a22346c68d02121d6c3544f3f88de3a9e02f8ea70e3d3cf634587710e1d3cee13d807e8d871dc43614f39911e224c03f4f3781a601fa79ac14900fd3cce72485f30a4e18fa240c2ff1e521202798c2dd05aa03dc09d81209e5f18e42c6866a9e5b18e424c85470cd53cae787849b0aaa108420f821b042e00ba76ec6370b1e3b72794c6ef0df61cb273bc4b30e4739dc3914f2781b6068238cc7730e313c960a4820701be01fa791c6fb0ddd1d2e3b2874a9e430ddc27647878f0e1b9432cc62f0cb2174417d4f1f8e6612c278ece7b0ef13c6e2cd826d04c53a1e31981551c8a0bf429a8e869e33105423c4f178c66055423e46858e46066c342873109653c562f485549e271df43994f118e663bca787c54b0bce126a786c7391d953c2e27c859a9dab18ec71a830d1c7a0a6414d8ed49e133a9c02f4e358c76154c11082231c691b8e39786e28eb315d477b45378eb214da783c5810ccd3c162b48f0387623ba2780c62d0c16196a769c63b0bd60a6414d8ed309393bfe31d84970bd60c3a33fc67f0ef53afe31883a90ac63afa77ec21d0aa93bde31887391dee3b2a77dc63b063a163c3354ef98de60cc277bc7230cae1a142e287790c7d3bd63c487229d9718c423e847b0a5a3b2a32ec62f0cb93bce0cd84b29de30ddc7184eef8b063a6a39cc62d0f0e1e2c342867f0ef21c9477746818d021ce2777c47d08f6149c2e4863e8877117c21d4eed81520fba775c5631dc93ba62c185549dcf0ecc1d7802e9dcb18bc31f8ee39d723b8631786090af21962273c4b909cd3b7e25f858906ee13d276ec31d0cd13b6e18f86689db312fc26181e28eab1a143aa85368e571a0439546538c76194a76bc77d0e493b561db8ed3876a00ba768c6571ceb39d43924ecf812e0d1407f802e9d9b1d243c64ecb8b9e195a764c4c1098600ba385c7650e153b1e1fa83ee9d8b166c761c77b0efa1d7a760ce430eb93afe3c5867f0e4a1e1c34287790c7e172423c4ebd8aea195a75dc4bd0c0615ac26c4eb99d5a1e1a3a4c7730e911d5e3ab85369d6f035c13e46578c5e195a75ac479078a3ace39187890e0d3ac6107827104893abe3918ead8f121de2755c7650da53aa607781109d4f1d6c34644e9852e17b407d82d684a70144274825303c50b0601f81f9034e072215bc2b70bc20b02079c0f501e617b2752c28d060d3a8e14582d69d4310fc2f64e9f807a050403f4e9d8c020aea6aac051042a085c0f14d4b83f607e411a4d459a8a352c1c28d549a8b0e341c48d449d3718ec10c855483fb01440fe807e9d33112c2f64e978b62102a74ac053072e01fa6b3cd630cca359a749cc5f0cca316a748c601057d1b063bb86c09d1f05140d04e8d8d0a3a2e3bc86469d1318b437286ed0d0a1a043bc872b08f611f42e485270c8d3a1e2eb847e9d0b086411d817306193a0e31a856b0c061932740c3a100fd149629286470ef21a14372876905f614cc2ec45258a4a14a42ec82fb1cff1db43b986e89cfb01cc23a4439881e117c21c4e7b8f121b9273cce6f095d39de3c487309ceb19fc3c54e339c661272739c28d057d39ae391841106a21a14388842a9c83026c0d6823a9c7f18d42b785fd0c992a1e22f84ae93eb12f426b4959950e256454289f50e561a043768e4093eb2a1c7398a6312b22a142fe86350c5e38fc4fa86529c7f38fc73549f5950e39cc5318959150a18d4317854113ea0ea423e814d02aa26c4149830c9ce725645428e618bfa38ea37cc79306621a0e34186f89c8317f471d8791150e39045314e518736188a720c6350c5e390432d865d120a17442978e7113620a4c7308e509ce305541814e6f9c861cc2730c62f1cc139ae24f8a6313ea0ea423c4a498bfa38e24acc62f12b226c452486850ef239ac2f98a289cdb191429482fa9cd70c4c3214e69838601fa733c6390832128c1d88494949318bc37287870cb619742e8860b0a5e2924181814d02aa298c732c6390832128c1d8849c92b318bc72f89590ef21a143c38e618cba15f418c890492b318bc4ac862f1cc6053473085c50b92196c3c581630cfe298c392847a9cc718ec10c830c9cc318bc0a6863f0a46149c32e878b02c619fc531872508f9256614689590bea0c5c3214e5f8432397631d8293060d396e3178e5a9cab18bc72a86850ef2393c373867f0f16396e32d865d0b8a148c3204e4f85fa172c7274e598f16395e3be86e69cab18bc372878705fa174432d4e5385020bea728c21d060d393e17f85290c81393631787230e4a1a1433f87790f1618fc2918656861708641854e4b8a6e1e2c3abc77d0ead3926318841108f1391e19e83910bfe0d6a722c63102aa0bfa721c7890f0d39062be865c9c7f10445144e3d893617ac1864e3b893e38e62b78e378c6a194a71ac49b1c67107c210802e9c6312fc2c581e109e9) (q (ReplayFast.packedGroup 6 0x1bc438246cb8e5e1d4a363c72f0db51af639786ca8cef1ddc33b46758eea19d2348c7750d8d17663b785d88d1f1da42ec41a58d7a069202fc69100bd1a26347805e8d0f1a2402f467b8d0e017a009c67b002519f633e80128cf319e400946778cee004a7cbc3510ac217dc1e3809b047606b4268472582aa0bf42eb862f05fe14d42e8852f0cae1e2c3be872508fd0bee31982fa860718cc18142fd8c660bf2180c633060118fe316863e8c8b18b4322447d8c6211f223cc63108f111ee318847a88ff18c423f44cf896e133a268c4b709a1394e2b48e529f0318dc7c04f79897e3de25d1c63517450c2e31d830a9e0f18dc7834f2f894e3cba129c1fb04a53aa601e8ea89d4b18ec75241e380a2078a1bcc05306f119a631b86688ccf18dc333466b8c6e19aa24cc6390931125e31c8496861f18ec187449d8c72127224ac6390929126e31c849a8c9f18d432741ab898606aa1a3c4c1068d13d625f84f48243013c09040b5809a02d2088c03d0221136625e84d889e712fc27944f1897e13c2277c4bf09dd13b625f84ec839300fc0e4435980820d621aec04106b90d6e020835a86bf01041af43078c760c1a184c63b06110c3631d830c89b712f426d46518c6a1942326c6350c99007e01f801e9ee715947b94f938ad23e4a787c6391e1d3b660288ed89c8f01047234f878abe17c477246758cea004a049c37f0809024605a8091012615527c2c05f020e1a943444f7f86f213041a185ec9efb153411182210bda3d8e20d841d005d3d7669a8de7095a37b2789c54d1e252b165b88b6d158a3c8609780391ec53c4e2a580991d91377669a8dbf0652367a6becddd09c235f2756c57909c93a4e2ee86228da712fc0f086d29d1b17fc28b86229d17160c25f850f1e41197e2bd86090cbd39ce261854d039208da729c27b110d3826304860b149537e661382411b05318e1778c629ae70bbc08e82d889af17fc72884d698fb047463e4d0d88aa342e2ef862699c715f42bc890699bf009c1d98f5c993b08640b58238991304f409d862698fb11cc22c4c6385da01fa602c51f05da189200fc067003e0722600c04f00a20b725f1cc01193a063c66f4bbf99c6328c0c78c04910f160c20485be8ff3160c28e84070b711dee789877a8f0f18b43c347a98be2157c3168e8a8dcf17c42af86418c5a1902323c4bf0da500667c9801880c335bc63c82a51b7d00667bf80411ee601847c28647097e01b40358f8d0faa157c2f881a10031191e030806d00d6191c0d087a903362c3a323c0610a9a00fc01d8f851efe0c5c11b826d0bea18b40208f73007a2b4c59482a5065a1bd43be877b0dce1904372855f0ff101867bf80411ee62e8c32380611f0a3e3431687d50f361f0c2af85f10afa0c4c6fc47d18b0616ea377c6011ce501860208f731f1a1f543f2855f0be21d0c0308f87003101862c08f070a1e13b41e785b880331f0c189801500d6018405a879b0c5a006403781e30fa2066c3208c0b0ef61df437a8d0d04820cc2321c62d0c851b961078e528da7143c7bc46479f0e3dfc31680411ee62e8c32387ad062e1b9444786d31f0a1fe2369c57d00823dcc107828105f61bac37787650df61b4c3c98ee1110e143c7bc874f10ef072c13682448dcb0c5c316803d007e3e043a187f9041e0a0417d86e50f121bcc43b819b1d260cbc1528d0a8e9f143c2bf85ba8e870c6c7c046479efe191c5f1855f096e17d4316803d007600c401f80410b260c5c7718d0b1ae6318c5df8641025603043c0877b0eca1df43a186f5099e13dc1c48f7d04da0cb417085070e9e1d4c3b8872f0d2e1a3c04e800300bd2f8e5d18f7f1f0a0c5c6448fa11e0d191e7bf8ba30c8e2f8a625c41508f52f8e7c0855f0bea18b418b8c4b17c631f4287889d0f5e1fec2be8df9841e1e1e3208ead0f0d31f60208e09099637e2625c3171f02157c2fa8be31dc632225f1c29304320c1a323cf7f0abe17d43168c7d0a1e191c3d783171f0a3a343fd464780c23dfc2af85f50c5a01ac01e801517460c5c7718f8519123c1c05a8fa30c8e1de43bd87890efa1b9437a8f9717c6312c0c58e929f2f0c5c31682a5053e3e5c0cd832e9f47005c00a84a702cd3e5e3fa8f970f513e8601e803b002e00540c3817d090e059a644c55f0bea18b44028e8d0f7d31f67bf8c7d09963df4136855f007a0c5c2fa862d1f423222746c20f05020bec74686e498fb3df4136855f007a010418b85f50c5a31f47d0c641054a3e7e3c2868306593b8e3168ee30c813d8e2138f629f3b11042f64f9b807600fc11d4f8d8c023e327ccc6331f2f083c17d4f958aa608ea7c9c03b007e09dc10a82369f2315242df4f8f9d561baa73fce7f0bb13e3601e803f05163e32366c7890d993e3617582bc9f17079c59a4f5f9ebe017a7bfcf871efd3e2602f8f5f01413e1e036806b03413e1601d803f043208ea7c1c3cd0aa93e062c086689eff20f40208f731116208444083510082066c6a64f7d807600fc2dd8549046d3dee2c282770b753de62bf84ee9eef39ec3794eb39d660f027b9c4bd1ee53dd614982d49ee717fc28b84d69ee31d943a14f6f8c6e18ec12a83209edb15e4271468b8ee21a2c02f4405880a3cf679e805e9e83017c7a081b29ed71d043b9877e9ed304ec03f4f67849e078a7b2c2ef00fd1abe3ba86ae9ea7) (ReplayFast.packedGroup 6 0x104485950bb87b6115a85cc07304f942ae18c821d061d404e1a18422a0130ea41e34905a15e423c31a84770956241476d814d0bfa0a4c186854d0bda103423c83a9103a206c8264edb88fa11ec1d48411138d241631a87290e563dc438587911db6192c32490090cba3b8432d85710afa173c14990a921561ed43dc904d120a053425f837709ea404c2f681df1d9d402651889fd075222a44538293209a3df40af815b1d9217b47b189fd18963e5c0df8a809db71cac3c887291ee23a0c7fc865d1dc2148c2b8857d21523b6c8048904a16b3c2485a50ab852621f443f8a792156197418c857d11f542de32d85cf202542d638f846aa16715842fb83511e321334858c45d09ee17f431150afa11e42b63368e3ea1573df41834edb9206238476d88d6a1530a4c853c3191fa542560aa9094a14b158c32250a381ee0482850c2930636407284fc14d1cc542762e7852d08f1426e1759076a1331e443c1865d0cb6148c84bc5c50c7d1dbe0aa876ea12b0c4c81950938a920c3a3b7c3130edd42461078e44a11f11dc250508d852617b2835c60120d541fe396872b1e461e4483f508b86ee422671888caa0bf1044727905f08f53fe64fe8a810ac217f47fc50878b120ddc2764ff9946227f454084110bee3c641a8845d1ff21332842c15520b9420e3c58e570ec942060aa907f8cba41f632d852f0ba20c0a83dc3150dc941e62be865ca0ef0a2c74e507586ee38c448550738be6190a838c6050c991d6e2c7875aa0df17f4313506d852a078a835c2eb0c4d41a630381c720cf0a2c17582b8a0cb085411c5063842a099a830c1550601417e0aa896ea0970c6c149904b0cd14176208847aa0b70d442685059838e0afa82bc17102da314282ac28d1efa3a92829cfa90c860c5c494505184de0cca827cee70aa93f363038fcc9d7318fc75c865aa0130ddc804504d9efa0c32806c589201914c62988478a09715241835049811200ba823c4d50a4141162fa85f31269410e0aa897ea083158c7e3503f838e136281ec53508f940ee27b84eea07317d432150378d1e1de221dc40f087540d62a98238a0673a2417e50318a6a11fa817ceaf08f940b6039840a99a30a3415d4c3199a20634618502b838e40a62b684daa04f17cc7d48eaf1c9d3b560b18ed4a04b16442aa5023881e10aa810c60b08be407e32d8e6f0961407610c8306a0370a342f650198be6117c80bc6430ef612c279ecf3d080540562af85f10c7d404e0cd847b0e5a1cac77a86bb0f221cc40c98ee10cba12cc05489590ae20fd41bb83eca0230864752500f837a08d27fec4111ff940361bb83e8a00317cc305845f200212c2805c34106b1402627b84eca00f182c32d4e4d9c9a11e4293852d0c7e3ae432b50058e561e4432d50038bf61db27fec5f30ee6393423c878b1ff9400639987310cfe390c31f85230cad3ffe72184791ffb14b432b4ffb8a5a19727fcc4f70c453fde395847a9feb3ae43204ff38ef23fc6721865c8e2f1c5c3c14fef85020c547f74fa39f461e0a7f7c6411fdb3c7417e4feb8ac2117c2fb840f1fd30d4421583c10e161c527f3ced708f13f962f98fa889af146426b4fe38c5e0a0432b8fe18ed61e2a7dec56b1f793c661a88f189fbf023c05a4fdd841614827edc1631fb30a347314fd78ade19327eac45f1e3f1dcc78f4fd3843a0c1a7e8cfc708f93f3e14082fc9d6b158475a4f199e32393a7e6c1c705713f2e3c58fc99dae393a7e3ceaf0c813f160fb81eb0ec51dce76b867f0ee53f0e01380b49f830d4422f840f0bee10aa7dfc1190d5e19ea7dec60313e93eee10a85549f73163c3334fb7833635827dac4bd042a3ece2b685549f6317f43264faf899a3eb62158fab8e2e1d127d4c5630c7d3e9e2b18f6d1f4b3abc31f4fa38d0212ba7c4c5f30c12393477285271c913db620a8f67875211e27a9c4a91ce53cce0cd84b09e6317f43124f2b8412148278cc42b0e261c9a76dc5f71d6b0d442664ead841e0c0a736c0ab1cd90fae2a383ea9d0b0cf41bc4e738b1a199a738c72b08f139b633a867a9c9f0ea472440938096024a71ec0331f1138ce31c8f2a890318cc2404cdf8c623ad2625c63b1d09149631685248f1318b47364091809a02423bec4bd1ce51dde00d8cde8eeb300479847738c5a3cca3b8c6391c651dbe3168e4e89af12f426b47698c7638f23b2c6331ce11d8e25c8eac8cbf18bc32f47438c6e1d0a3adc6371db51b9631986e48ea712e47b6475180a23d9a3a0c2071ea51cfe3178c4a8e7718c478c42ff8c660bfa266c4b70999041e01a810689c712e427141b7806e06da0dac037036906ce01b81b286a700e41a9435580720d5204ec0330139027e019809e814300cc0504119808e0462057c045015d074e02481d283ab01240ea41d180920742085c03502150d5e01c8356837300dc0dc41d78092075a084c03502110da6025836886d7012c1b5436780960d9a32dc62f0cb5139625c84e48e131df4384472f8efa1cfa347c7890d1d1ade3c486b680271d6c00946c58eb61b1234cc75b0d311c063ad87508db31d6c36c46798ee219e2353c7710d4d1bee3b887008d771bec35d47178e761c5a386c73b0e191ae639d86b88a6f1d9429b41a58eca0692390c7650ec51b763b986dc8e271dcc38946fd8ee61d02378c6f10df91c1637887208db7))) (q (q (ReplayFast.packedGroup 6 0x46b60728f20a2db01ac8b651ab897a130c8bb51a989962c0256ec04b008e2b728d3c13b234b179c22b83cf08a9468e5848b8d095a2e5a8d0c4bd098608140e44faf8ac20d447d7519f87f20d445bf519d9602109c583519b882a11ea8ccc27b0b7d465e25e84c106b51df6035807501b2037c3be5195897a12fc7ee8f2b22e9463e8c78af6a3271b2c3445191897e13042228378a31f1384581518d81b216fa8c5c2410d8d2e6e5cd8b95095a2c3a8c4c4f9174d45ce01e9172a30f12f425f8a27146213e451642fd8f16395c17e5185897a12fc03480670a41460e5ab83291689460658b84cb169d45fe06c840a846f052403f8207040608da8bec1e305b145ee0598ec89e9b17741d08f4ca2f30e4c1f95177840607228bacb0f16b20ca45a3517381e2022c7645171897a12fc8b7c07b00f214828b6c07501b603543be516b8e5a3c8c17e51698c0638da8b3c16102ba00ba81fc607207d30360238c0d17dd3a9e7538468a2cb15b44fa5163867a0d6a8b0c3b107dd30360248c0d05a6309a8afc44f0bd9457627586229d5304dc754515b8532088418351598c2617b28abc0cf1fbd3b4e2f58ed28447154c11082230ee1455620a847ea2a70c6c335515186a213328a7c029039145362bf850f0b7141062b390709c9b182c20a8e4c8b8741047b645c18b8614e42e0514b827204828a4c5eb0906123c71a830ea28f1e0439085989da712741db8ed2a28b182c32b51438ada08e28a0c3b107d11b560fa80c3013a09d434a86d4a27f195c29782faa27b402c1ac833d08a51d167b88728899b13341e0870d0e8939461af839d1ca144ee1ce835ea2730d241e051378e561e0c322513582aa42ca899cf77065944c631b912f851617b2896c5750aba0fe42cc512b89ee09b42cd5129838e15b411a472f8e5e1d7a893c147224b03740d051238522043415d5121847a08e40de821b005d447e1758ea2a23b17d488dc3150c8144660a18474a07f15b481f50558c764152889c5f30c7d03e607c813d0242110c1679112a22f147c00c807ea22b102c06983f281f303e407d91138c2a17b2888c2a50365443e07d80f90bd9437e09e90dea21b0a64110830c83a713840e9510b85660442378c60709b50fc636d86b487d70fac1f846c78d121b1c13a435386a61a6e378869aa213037c205510780fa01e423a50b980f242e2882c1470341440e13e8207041218aa880c20704f943fe03d81a0a1fb39ec379832e9c5f165c71750fb81b609f487cc07903413b162ad8ec4a1ef01f413e50f58ab617d4879c3170c8143c614582d4a1df162c0f084ee8def1c8437b50ed8a7e154c11a50eb8ade43a63028e36a1cf04bc0718435023103f607e85eca1cb038c08450e383520722870c1070016027286fc449024143762ff84d8a1b70b142f642d185a217b286cc6970139435e0728108a1ab0cf4742850d06b5434e2b6855504521362868c081015d19667218e7b0cb1433e37a86f31cae390c32c50cd8bd20b62865c5cd0baa432632b90c79cb20bea862c2191cc60a3414c82390476430e10081c89d8b3b1431f50c181b63a3a202c38b095a032420250bf89aa0d7a73fce7f0dc942de7b584cca163174417d41d783d2075a857c57d041e1e1a855c6890d961422847cf6308a942363048ee11d9a1d4a845c20f048d417e04480b49d0b0e447425053834606ca822c2a7163e2c8457a8b1b095a3c82821cad1054e2c9a76dc5f5128124160cd833281d73b6c075849f120a29dc53c8a1d13d617cc2b1863f0ef2390c4d5d079215223ea482c0eb093e120c243890520be410c4d58a2f211229324d5d04520a61de472190a9135542260cd9020a0bf128c07550578336414632e8e6f9cde12ca482c0eb093e3b6c5458a310336241434084b108be128c5274f158c7608742c88f150619410e31d828d0c020c342a685ec9f8b18ec8464c5f94c623ea4d5d0791355298e14990aa93573c04474464b881e10b2075cedb0c76192c432886710c621a4535862f18be295c25584312086192450989e11356066c3c7878d0f221e4c3a586b90d021a0c25884b30716119c1fd829321524134478814d02be056c0b881911d92426c74c85ed128a10347b185fb2096298c25c86090eda03ac08c86b31e123f14828504b8b12077c27a504398be3b6c3394c5f8c963b6c62f8a691d06295c4d58a1313c229740cd878f0f2217dc2b083511ee21a0426690b10961317e3258edb120a1a0435c8a570956066c21884b10526398c0a6816d02e2064469a8c5f0252038c18b8119020e1a943584bff831e2ffa7fcc68109613b6e82586651cbd312610e8ea4935729ac2558ee10cba298c2be83771c6223c2482c783213228c47f289fc8c9724143258edb20be410a325c90508ee1cac3c8864b02aa26ac25589b91dc219744d8857d211526ae84789050c9605543948f710cda3a0c4d54baf88be12c2325c72b0f221cb479186bb211e24148578c4921663fe4325907f14f2257c0cd8191175e044c190909b05160bac10a817b05b2093c11c4ff99d061ca47b8907f1ff1312623b84ab134626e485b8ee10cba0f6c4d8857d21112ede2b0905a975f064c0c88baf19ba05cc82b90bf176d2ebe0bb816d02f231245d790bf81c6048c05c8081020e027485ec6990d5142ce140831105f926ae4bf896f1356) (ReplayFast.packedGroup 6 0x129424a51e58bc20b5a8f1c21b0131439609190e4a3c3114409051df86b20cf419f83e881fb03fc07e51dd80f2476603a81a0a3af0ce47a151cd834607428e4c039070a3c228dfc39500fd1c7e784871f08d946de36d805ea363184488751a7872a051c2228474a33f0e6c1ac5199810603147af8b36847b0e741ac42338466150411e517b845215521f8c11907e20daa870c2970bd941160bd82389f1745940e444d38c02134a19ec33d07220d627c0c39b08e92cde0628b36813f020c04f4f5989522c927a1c37f06cd3a5e105807e9d03051c06781a09cfb145c2b285ba9a97443c0904b91859e17b25b8c66f1f012d96077812096af0b0c2f64b518d2a43821adc33f06b50ad61d08e96855b0ab40e442af82220abc15a85ec969b16242774b4b888e2cb259fc39f027a111c23a468d806a1a3259cc035025e0e2c3464b378776027a59ac56923312cb609e90a296570e7c2054b258b1a19aa58cc59120bd2c5e18886e487cb0d041ae43dd9d06128212cc3dd07ca1552126c24d04b21552576c0e5054a041a573c02d06ea078a269c4d305812b9609e844702410e0e024838309c21a24571c6bd03a92b6601681c895a3113407d8120959b01dc73e4acb81be3a02564cabd16b52b166a5875105ad2afe55f8b3906522d2a560ca95095a2a5a55fc325064e2cda55ec32516992aee5b884ad16dd1f6e0478ec88faf2bbc2568aec823715348bd410b85d646aa00fc10b0ade1774326866d0ce215347cd8e370bd212f4260849f06ba007c08d823b2186080484d8171056604341358f130f9f013c02890cc84d7034413e825504a20b520e9c04d00c609ac13e411b897a13041ae801f0a9a3e6c2f385e90bba05cc05380a502f608ac73182bf03a62af43e78ec901c2040408d861f0592066c56247cf897a13041ae80690f9e1f5c3ed87d30f9645fc8cf411b957612f4260835d02351aae5a884ad16a5046e0278ec901c217a42a1854b097a12fc16a811b0d560c8479582091d2a0e847ac4abd8bd212f4260835d0a9a3e6c2f384bf098601446a587511d92038408082cb0236047c03f84ab15761aac30d83a117222b1255dcf8b15851aae09581070d521aac36286e315762c641928b1695772aec0f782e495772d5c8c081f10371074e115854d1f36179c2f482370c3a074c02882cb1e8508de8e68b1716960a9c56041d395ce08ac8e691b70a9a3e6c5938abf15a22b1c55e8ac11576132c02481a3040e187c0da827d159a1afc360823f0d221a1c0e980c9159208dc5654abf8bd2179c55f917f00d23b24080811f09562c941538b64957f47340cb8b2d054e2b8c58b80e50c3e411200fc54d1f36179c2f484bd0986177411c823502e602940bd91d7157e46ac8d081c9003e18a403e80791d9245fc23a81010892111c8d34ab181762ac255fc5e90bba0a7415d82df0c3a187c56c8b35159a2b9c55f8ae516762bac59780c701ca01248d84ae786f645fc5c94ae5959a46dc55f8b2b15de2b9457384270092031c8df4b2b81ca0c9c5958b3f009246b40cf91b0821715bc2ee8e370a9a042c0bc82390216036c2b785dd1c6e47642f48177239147662a6817922f708ec8618238821715bc2ee864d0ce215347cd8e37097a12fc26184c106ba2c0401c917b0d2e1a54085817102f608ec11c8a8f0402430c159810d15f62bfc3a88af7009207ac8ec861b161a0e248ee8687024e2b5c02791b51e25477605b80b904fa095455151d995f600e425e84bf0bba2c1c3148387026a3cac34583a1018a2c12085d17b0d2e1a9c25e84c106ba15342f485dd157247640b9823b0472430c14e82bb0c3e2c1c8ce812f021545ee25e84c106ba2c042a6917b23b205cc11d82392136430a8eccab9097a13041ae8b0115fa17a42ee8ae102fa039405291dd15ea0afc15391df15f6187430f8b0d233a47628efcafd054e04b40f781070d561b8c17251dd95fa08ac8eb8af915ee01240f491dd23560c8c57d51dd95722b8407284bd09820d7458085e90bba0a7415d861d0c3e2c345838389025e46c406580bd160a2a8c1eb8b0aa2f715347cd817102f62b8411d8239151e0804861808323b6043404e8b05016e02e4884827d154601a48bd51db8776031405051d9899624ca8e4ce8f05754716151812d020d3e2e1928ac09e8704047644b93a38a2e1c1c28b92964f47247c58b2696bf0a9c8294b2da36e2d9c58c8ac316ba2cb45af91c9238a04ac2658049034603247a14acd826604ac5664abf864e2afa8ebc54d1f36179c2f484bd0bba01441608ec905760b2c0804ad9a36e2d9c59c8b4b15d22b0c5ae81f5018e46ac09580e507120a7408386a91e1201240238b2d05962b628eac6a90211474e066905ea3a303048e7c0830139430e25e84c3218547368e68ac305422aea8e6c2a3054a2c628e5cb5f095a2d828e4c1f103da2c4a8e3c039006e2c6a8e2c38d07122dfa8e1c1a31e8147061dd8e3ca37f46e434351bd8182032454a51bb8d161a1c34b90e18d4a43828dcc6a5021546de01a8039158d46d606891b384aa09f28d8c0351f09469e2a1854b07d1462e15991aa846f014c2a684bf09820e4c1bc917f047608e401f820301be08dc8d3807e968b165c8c54b35a3622d140f48b34a36307d40f68b2aa3230e548c84b9996162e465c884ad173146be56684ad1595)) (q (ReplayFast.packedGroup 6 0x85491d52d786a2351a96ac3e925a7034c7ef52d1a2760d7c1cc85bca59f154c1da83b71f3600ba966c49f21d5070611e81c0a5970e641f452c982c63992963c03f007a0afa962c49f1ccd1816302912e9c9715e47254fcb9f96196a90dc57f24353b467688e4ea5871044960521b8a16486c4fa52c182aa41fc23d505ba4fe254a7d5c5611f56416a95ec72b1c9d389e95e8917062e2692642cc851c4e109c70b45318eda3b5c29845d98c5e17623b5c6331cae1daa89fd0050e7d1ba62be86568a671ba429945d98a5617643b68f230a671e3489f452b8a6614aa95fd2230dc94af6189831112a14aee6f68ddb084e31e2919c58524654ae61cb84589dfb18dc2c78efca56f129c37850f780ee43da95ac4a71ce54ace0b18e348ed74a743b54f299e52417218ec28d06394ac66108cbf031a34fa957c39906bd4ab677a92a6a2a716348a952ab83360cc27e9c0fd2402059a18ec31d1fa50ba6145810f05d20aea2c3c58709d942168428f329f7715bc00f8fbaa10b1ccc76b9084996f09c465b476787360d7a39bc7210e6d1b363af875d0ece395c36692a98d0649ca26dc27109b54a9e0aa8d8889b715dc2ce423d808200fc26d41c1838208f278cc4111e314a960a08110a547058c10e9294a543152c2f64f7d8c020a347be9294a53f16242764b658c020a2c175911f057a043c5b2526b8be618b4207926aa53b14cc2ea82faa53313dc94c529b8c020bac314529985be18a294bc5df0c514a56146830ca5270e1c38f52918bc218a2947c3130be6190c3bc928d9cf63bd41898e8689eb014402984f4a4e709c42bb927b24e6422a945c3a907894a260d382d8a50f069c0f143fd87fa03042ce92858a5a0f12941c3291a7d4a0601a8039085d424e149831b2126454a935c4b924d51af673d90608cfb1af433e527f82aa362493ecf292165493e2fb855d249e3ad22cac3510bee12dc1d4855d1ee21c2c29b8eb50b2a0f02833c60120cd47b68f6875ca4f7083c17f5279883217b293bcef51cf63a1a93ac297005d49ce0c58330a4e316441d88554a4df078416c526d86460ca46994fab9f5610ba397c72f0b310c061808d88a4d718343b6503b9d561c84122859b039640ea934c58709dd12060aa84809f2b0fbc29f8f94a4cf0d0492f433f897a15b4815833f24bd49069208166a4cb00fc01d8232a4c7059c07881868de3163c18f866a89b30fbc1d38536847b1bc411e84d8a4c30d0411e525fa05608f481f525d8aba15644f8525b8056059a82cc60720b149661938d3ea4af05bc11d4cb3837a08ea60dccb9031a306a60acd25182a32ca92ac0731fbd494e1118ed3061949362fb8351249a36262088d88a4a33dc43858f969b130ea423f4d1d9b6a36241938d1ca49f1cbc2cd524d8e8a134219fc33f0aa9492e19f835c996f15dc2cd4c19983234bc0c68cb6838307040175249867e0d62923c14302212a2627c8a88a48b04f40905243882211fa77fc3450845126677f85530931490601384229fcf451420a8fe70f153de62b485be90ef15fc2de88771ef1403e10b900ea47f04ec090523d9a6a33d40c58c1ca477161413b85690b7608d427b81ad2473157c2f884ce84d315dc1344497a46e459c24b849908420edc0175237883e0ed424a502f875240bc80a5235a46a17ac24a5235893212542ef841f057206f48b34f1b8ad2086411a458b8b1643bc0f084f71e3548863bc852f244148ce10a85690aa948c60aa865d0cb614bc29685cf09013c2e1388f0a9ddf15a41d88eeea45f058c916c29306193f461d48fd0a45715842ac89c69feb3fd432b516da23a3c7483d51338526398a88bc51d222d413631d904c9c9718bc72540978a9e025a1c1c1ed07050abe0a082ae83a7019c0e950d3897a434a202c13308093df631d8f7c9eff014c7bf4cdf8752337a870c31122650d5e1c28356a04717cc81142698ab609a2865ced921c114ae29590ca9e3317dc78c40e9825203a27a5c04f1e952bb60968aec96bf079c5af4f4f8ad23d3a888c12b021143560f7911089770e7486a41a589760692156c2030559458e09b8b64a0a7079c829510b8a7645b23bec53b0ef9046e29d811aa1e3050488550d185d643c258cc0b921a11d8e30487628ea718243a9475183f61d42066c0cd163130360228c0c87230e448b151978736465a815c6072055392e25c8e4b1dc1025e07e809702cd30560c68c14a3fb0a448fe5225a44a28742ae89c0a44b48649125133a2662c5a914c27720c9489e13d8c62a44b287c2b189c0a4473c8c3c28642a44339ec17d521f893e45a290ec26d0669486e19e84eca43319c471f43019e520c0290bc5230a52432290ac517207d3cd61038f3489e3162c2784357818a0eec1ab869b014103a621a80e90231484e02381290d1548460f684cb036b068c0da520f8b0609f2906c53f07dd482e2c883eca17f0e7485f5209826a1a2a903c5690b7948160688fdea40714e42a48234959708245655201812e02542aa51ff81ba102a8fec28f005d05960b2802ea3f7158c1d483c09e9704e47a54f078cde3c1a80dc63b203547e614782911dcd47de7318e9b23eb057c0ad8ec8a3e709348f8c0d1012109a6138859a84c309a42a48260a3df15dc12351ed897215cc3aa51eb8a1a43ba327c5fd0c9d45a62b59168a3d31e4c32e51e78832) (ReplayFast.packedGroup 6 0x5cc0bd810105922d6a9d4cb2309962e0a9d3c2eb274d4e9618993a4a74f153429d91ab04694e9600f8a8aa747189c1d18f2a8fb703dc3ed53a187461482963c5410a9216ea82ac601258e415279bc39f1e6d483629c920ca73f17dc75a864110414e762b6850d21b94e6e1898644a73349d42f653978a3a147c03f5395986a33540c68d60a727106422d52fb87624bea98fd38f263d4e4677087fca71f3b5c33f8f670b923ea29c6c06900ca11d29c5c58909e94e262c1853f079616e29c3c395073e0fa29c2c50f09d9116e027805308b54e0e14a85ec849b09340484ead8cb639647565381864e37528dfc053237d0da66eb8c75084e37a202fc36900bd1e1e2be8786a623062c61152fb8b1a0fca181c41526224bec181878b0a5e195a766cee11d9a1d8a9b2d3650f1d4b861c98378a5430a042fa8f1ca00718e4950849c8bab103c30585d88ba7104480145cd896e4b82292c0d104f90f262e985c70b9a175429242b581b20ad21e1c3c90a4e0f0a9bfcb17264a32da9bec5632515431e7f28f6b176d1e1e3c3937d0b96431a9bec6570b8a1e1a9bdc55b0c814de639587910e5a3c8c8585377853208841875375821e06829b9cc171a56063465a53719976063460e4ecb9dea390c765536f811600ba802d00508f949e631c9278a443485c98292210c81098671881e107c609829b6c3f90aba136a37bc6f706610156353867900aa041a901c1ad24054dae00381b2a38701248e1509582aa42529b4c0cb0d8d4d9e6b086651ab9480e136920289c715ec27152298ad248a285bc55f216e4052937d26f0641408e9b38eb48e2f0d447f2871720454d9e7b58fe49fff3bd47ff53659ee23ad29b1c37307d14d862ba857d11c14d7e87788eaa6bb157c889464b88be192a825d30d06ee4034825811f1dcd4d6e724872b213142c632e865b0a5e42c284ac47b0bae42529acc6810dd94d5e2088351085d4d561d484110ac20d4431784b72696393c78c87290e4e3dc438585370e263ad41e383c10af210bc0f8838d018a04bc2834eb38ab20d441d48e4f07f23aca9a9c60b1ff94d462ba865ca69f444c9a6c77b175d4d263408ef2950f1dec5434ec39d863ea29a3c4f91d694cf675a8f6b0c814cde27c931ca5c7129c8c950af862642ba962c3130e49464e1d8849ca03f1e0c3b750178ab6444a6a6c19b0626405a4dac04b0092139a4d9d2e3222526c60cd8bae93531b3413449a1819e02d24cbc7810e4209a24c5c55b196e0c4c366497d882a055423f496d8bfe160473e4507a326141a3fec7fd134123260cd901e8ffb066c4b689a9136a4cf44d9897d0ff61ff49a3845d0bfa262c83c88c90cba16442ba89b10ace4cdc3388e7d0c4e1fe472882ef18c635347938886931725f49a3845f13164cf44d9878b1dae393c9628996a68f12c439a87310e26390c4d489b512fa196c32e85cf0b8a15d42159337136126a699e89b30cda26a495a8996935325b499e89b30bfa4d1c4c5897d1342117c9a4858d0ff61ff47278f191dea26a43988e7d095e0fe44d8534b9c9e1d145db5349a67a19b44d95347a67a26cc9a2c66d1ea54d0e2c683e8a67b25b44be8fe50ef23bd499e8e4f132d4d061f4933f872a0de299ec97d1fca1e0c34083b11342066c5d7898b1cce128c73292ed02e612cc5de83f507f20eec4d88d490b060cf41f44fa58ac6173c2e28fa51ecd3c9675f90990cb61cac2e78f669d1b1ccc3988ed71c863d9c2e7865a9cfb159428b8e7d1d1a135c2dc8f250c493d262b48f48a1cb42f48724ec39d86136a99dc0f72673023c0b34e9787423a5a61ccc39031a336299bc34906a23dcc4d453358cda39ca999c60b1d794cc61388330a65f19743b9878aa65b0db41f551c383ce470a907c0d1241e47c2995cdab18d2109c6d252b3a642127c9595025843a4092942d2850b314ca627b9239a4723dac80a53278a5a138a992c7210dd53d3e13c8f4e8c0b18d430252718c7249c25dbc5f7176d139e30484e69d6b17dc75a525d8ab64972156c1a905594c8624f8163061a1784990876887fb031c1fe53238ad608f2990c53f1c6d4c7e39984aea63b15cc2cc531b869213dc7de4fed86263fb4321531984ee481a97dce571dae4bea7bdc5691ef54c5e2c183eca62b174c7b3531387f215742ce512b8aea1662827c583209d0da636d8368a25340fc89591289f7718d47dd52318ade41c2831c59120c51c963928e5924614c4679187930dda1cac20a86570a5a11fa987c55304c94c361bb845aa61708541325309844a08b42aa53078566061a288c0f1248d0dc6288857f06e213b28a1c2192285181e2b281c18c0e0702982d2171fe94c0e1078f1c9f7716447dd53018ad216ea78ec2fb1e3a190297fc55b0c7d4bf61b98346a36f46dc7a14f4f8406480c7a752fba0620c0a97ccf9714a54bde2b189da8e7f1cfc73ace75228914c631886570f1a14c43c550c98afa083c86452f588323f12979c57d1da1099e2a98266a5df055472286ed1e461cac3c292eea5e3163433452ef8c82149c92152ed9cce05b473252eb8a9208e2974c1dd05a94b9e0b083b709394b962b4823889cf15e427352bf862a4afa81bc281206e4472848c1551d124242971ceaf20b94b862ac8536a5bf06040c3808b02cd4b7614992db82c6398a96cc4a50de149d614a9274a477)))) (q (q (ReplayFast.packedGroup 6 0x1afe06d86bf047e08245c485b304f90036006809c9cd32dfc602c37f16f911262248b7c974f17a42ee82bb21852c760718f848d7f07ac58e8b1b03461afc34881d08d7f1afc58e8b1b20a60a845ae4b9b864a2d725b3c25520bd2c7658e8b3b166b0c8c5ae4b1d85be17a42ee90c316ba0aec1928b01162b04fc7934b13841216cc2904ad586522cea37cc6f91dc12aa605d80c715512a7e56a818903162a7a586c5731d892aee55d8afe95f312f425f85dd2746189257ac1471e4d2b5656b818f15452afe01e84c30982023c078802e957305548194aa1a65216f2523ca47160529f6260835c948f2bdc2708b0c8e3f10d438f488fa33a2ae23becba71712132c59445bb8a9a14ec11d443b8bee223a14fc32716d100c600f803081470c9c5ae40318efa22bc21d80a3053e150c29d80310c3a16ec06b918c80631df405182eb12c2042c0188a4720862d9a523c77d01460bac4b088af087600c48b9854d0bd22d9c1868a27862226ea3f3c3170626247a3bec77d087600ec051803116ce0c5c18982eb0a86152c2f4853b123e1f9c8fb477d8876289c06b877c944f4e9c051488f8abe4cf23bec0a3053e150c2a5853b0b7616d47a845bb85de187488b450781ba16fa21dc54d014614ec085823a866b2b54550818d15c1078e0ff81e281470a7c25f84c3014610ec3e785430a9615342f4853b05aa0cd41908f9b23ed0cd614f8277014714ec0518334836b051c31340a38bba06d431491a10146177417440a3853e17740da86270c5216cc28e91a1007e1f3c2f482bb021a028a0dac1b5007e1f3c14f85430a76141c2de8f0f2185141e01f87cf0a8614ec2ee851d0a3e186c59a85bf00fe32249d641b5853e0e0c89381b48707177431485b10c4d06d614f8031070617740da86250b6e460a1c1cb0d036b16d42d8917480630a7c25f85dd09ee16ec01886290c4a11740da838307ea16dc283888f0efa29d48938afb15f20c8c37387830d0212d23bec29f0bba13dc314888f007e1f3c787839f0bd212f426181c905821df403c82d9089206848c7488f89ee177414f86250b6e2afa283c5dd09ee00c41c18629224e0a7c2ee84f7006218941c185b7036a18a48cb918122160ca458a84cb16750e0e0da829f0bba13dc01886290f9e150c29d85bd275a04f428384490f32465c1c14799807e080479d43838a8614ec27b829f0b7a164c25f84c3070610ee0fd843a8707460427b8b931e4e0e0a224c4bf098211241bc450789ee00c42ee86290a8614ec14f85bd275a04f40da8593097e130c03b807d06f611c41cd83950f321d440d0850707064602283d3ad0bd21774861916305750e0e0fb91c7221604c4447804907062c7c58e80c909c2141a1c1c4cb03462dfc5be80c90705223e58984cb165d1e662a1853b09ee0a7c2de85e9097e130c44741b58bba13dc01886290b7612f43cc8471073e289c0da8a46911f0b5421dc27703c506d62a1853b09ee0a7c2de93ad022612fc25e8a7d0c1a29c40da90730efe1c6421d4799806212f414f85dd09ee18a42a1853b0f3216f49d6813d04f209ec79c4799853e00c427b85dd0c5218942db8799081206849d54799828e4eaa051cec90a76130489080a31cd100c601893a689f714ec19ac54d046906d625e8893111e150c2a585e90a760c4c8fb89ae806309b416f85bb053e164c25e853b097e0bac57a81b5008200c43cc87e50032223c44e83170c3e16dc27d86e70f0a210c414868306a20cd45c0840516fd2bd625e87e711260c5c7cf86e6836b042c14f84f7040e164c25e8b9b00ee0dec13b8ed9164e3014284874d0d824ed47478af5036a2bda602c5bb05d60b7c2a1854b0bd214ec2af85f123ee0a7c13b826d180a254c4d390e111fd30161368f4d123e0c5c6024f4d84da0c4c602c6410f0a1a0c0cd83349737489c14f45bb89ee0a7c2a1853b0bba22bc4558b9b0b7216ec60286251e9a037c7b24b9b853e13dc5cd8961115e22ac787510ba3522bd2787d29b05d617742f482bb0572050c7878201275a09ec03f847122c53c3e2f485dd05764eac740912302ea05a47894b9b89ee153429d829d1e1e46ac177861f046a29ec14f85b71e4e2e6c4dd831115fb472c57e4f0f853a17743148f0f218608dc0a18a7b1e4e2e6c4dd831103362bf2787c29f0a8614ec2de912727552e6e45588af27492a265448a82953b183427249098986130478748918aee15cc484429fa75e465425e84bf053e45c47ee862127720e8444881a1173522468ca82eb12a6007c53d831716d10a7e8ec84bd097e0a7c538918914e90a7e8ca8ba71d26476425f84bd276629f427e82eb12ae224c447810b165207c422e801f150643d42fa877f0e2622446318471148e461c207926b053e10b2448c4bd112202dc885877d161e2e540ce83f91c7a029c54e53b382162ca42659197171146562ee93b322e24ee49d78627074606848ca53b9897a12fc9dbc07700ea1482787d1671e1d4ed60cd8a70a767177400f93b18ce618929d6c54d0bd214ec25f84c327594eae55f8afd15f60c8c57c51d9914e47644dc88a9274b150c2a585e90a7647da8ecc4bd097e17749d293af275645c431383a30a4247648ca53af803e19ca9d6cac521994eae2ee8624a74b4e94175895ea74b4e9414e811b1152229c2f385e909861304052802f16c6) (q (ReplayFast.packedGroup 6 0x229c27c889c8e0718041459278847b15b411e46c18c064c8a282c281062a4c121f8c2150ade3e6a195c32b1eee42ca1b5c1ff072e13ac29042bb84a207ec29240bf8336406202dc56122a1003e044800f00b62b5c0bc8ade80b7003c044805b02ea05ec584405b801e022402d816b02e62c2202dc00f0112179c2f4810100ae016c2f385e90202003c0bc80bf031e2bc205fc17900ae2aca02dca9f15c1015e01d84c309822afa007c54d0a7608e43a680bf0172022405b800f166a3a3c551400f8e9a1b045498505234a0aec044805700b6016405b80a3151a3a3c5838af7148e2c0c19c843506d60fc4381800f15c52a363a68089016e3a3c56b474d8d822a4c2828ad48d8302fc06180c5011202dc5828b3d1d1e4eb2282c6c1017e03140448b05028e1412360c0b7220a02fc05c808915460f5c0448b0a817f022454780bf152a032c54886c1028a4eb2360c0890a0a2a3a05fca9b017e0f5c54640bf81122a3c05b80bf017a2a5454881a1152617740a28f0e8a0b02dc0d040898112030405d8a8d237a0f5c54d4089819202245548ab1016e2d9c5b7408989862aa405d84bf011214143a88aaa8a0b02ec0448ab7155e028c5548a93156a08ac55284cb00b6016455384e10a0a1d343609210956f2aa405d8089072645fc2db8ab6811302241eb8b309677095405a4b31955202dc5984a9387422a4a598c0b504aa2dda554c0c71552032459e83d716852cbe85e809e964f03445af4add96260b2c56e4b1b81ca1a321c1c4bd097e0e0c29044cd809e1332589c04b00922cc2580c13116a52ac60648ab08e3b0224047818481471c740514aeb897a12fc5894adb84163a7a56ac5dd0c512a4e25e84bf15252b1e1c09208952716d47954a7d8b26148238ec4bd14f911b62af85f11dc510162f890b683fb013c07b87da8147028c5638b8515aa10c456d8b81080a11445be804b07022e0c0b8817702f62bac5808a93026600cc06091d10d2e1c74345846d095a2dfc5c481fd169e462c165861d164d2b6e56a8b85088e101256ac0a3158e458c202cadb1706028c5638177080a2c0255fc04d20912ab61cf84748d7f16dc884440581462b1c0c4818d15d6101455644cd81de3b22224c0ef15c910160268abe857712fc26092e083671a548e740a38366028c5a7810303e607bc59d8ba7163506ce2028b7f01462d3c09681b315b6038c5a881070576032c9d68b3a8577038c0238b7f01462d3c0968035097e130435186a90d5e3c241bd837f16fa0de42188118836710145bf80a3169e04b401a844915aa1aa435f84cd155a011434386c105762c6c1528107001e06ca3edc4c3098200ec9b742bb880a2dfc35f84490146133455681030bd2177415d80a302062e9c59d8045169e04b401a84bd058246845978b45170d133656a86a9009e028c5a7812d16da2c6c01f87db15d60394266810696db2b54354840516fe1afc22480a3169e04b401a82a5020e00140078f408d7f028c5a780b7019602fc06280c916762ab45498b010d7e0224597825101692b562028b7f0d8a2b5406580bf1cd22cec5568b2f166b07ec1288ed895ab00d42028b7f0892028c5a7812d1e12001c00186c50d32040c5c190d5013a2c6c5498ba702f24eaa224c37b07160dfc2248b80880b028c5a78b3516022b542028aeb01ca028c5a7812d16a2041c35486c502062e9c58d84bf09862db43a89053165d2cd605180dd166a4eb45aec13903412cd659d80a3166a2d3a5a8c0a3169e13361518b5c880b028c08185e90bba101426682bd0235133620280a30206153429d8ba704711016202816b160110160518b9b169d07f625e84bf03ca07dc0f98b87167616d41d0852083af158426640a383ae07f458080a3167507f67a881fc83af07f40eb86a5080a2a4c01d808b04562c6c5ae82a702d62c04095810701c2038c764804f15b51016602840503ae4304580812b16a130160608f3a96bf09547ef4405853a46ac58d82a716b907f62028b0103ae1a5457581fd152609048608b3a8483030c8e741fd95d630140fe8b5d01ca075c3528107053a0a9c8d58b1a83fb051412080d90076075c360812f02462e0456d839f03fa3d2c597820316bd3016580840595d63e7c12083d7170909067a68b3b180a2cbc01a804903d23e145808b7f048210145c0861f17113e7e0c58aac848309045c44f8583ae1b046028b2f1cd21a547c28a9302f22e0a7c2d1cf15d63d460b68b829e9b075c3608c05165e39a434a8f51155a3d345498f65810202727a6c22b1e993d466028b2f03ae1b047348b5f009a075c34a803f235608ac14e8a9316a2473c0918aeb0fb62b6a7a6c1d70d8230145af8b2e9cd32dfc06580c516762a4c1158b5f96ba2d7c58d41d783ae30161638b6c8483165c30e8b8683af09040eb45e3818a1a1a120c2c916d9075e59780490d921ac401a85e90bc612fc2ee8adb05ba048c071811908623d3459d81e9170a3d446028077016e39a47bf8687155a2df4120836303ad301660281a1155a06345804f518246038c08c84310bd2178c25f85dd00f605247bf8b8121ce2df2734c5e90bc612fc2ee8077016e034c7bf8e690d0d30160d08b01018e1a1c1eb8b7f07c630127a6cf4d155a034412a8fdf15d606247478b009e9b063479dd0c116011afe35f8f2705be1774787c1470c51) (ReplayFast.packedGroup 6 0x45c026805310da399c418881510e621c42f98eeb2716218208bce67022a0134029886d003a006c08b8167039e1ad4010806906b221cc1b246b58752409c12187f086cb0ea4400883f02aa3c5c67f8ecb0e561de43c88364822f045c08a804d00a621b403280630ca61b6c0d086b48db7203436d8ffd1049194e2fe86528db701443048edf10311ad6010806906b220a4218804d00a6013c3cb819b1aa22efc6a78ca302de475c62c86db01c6048c35a81188f2f20a40cd8d5107762eea1b2c3511fca22347b9881b1d7a22921b1ccd5031e30d2121c15520fe3c5a0e7c7ed039b0554960907f207a1f9208bce67022a217440b811710fe160c27a887b0c1215e40e641179cce21742ba81170b2213d443d8609039b3b4441a41179cce217402887ab022e3b7c43d41178c124bcc41a4115905a21dc2c4889f0b0622a42c887c10f2e22141fc82431cce2164021c05300a2010c026804f1996361c70c8c2d022a045c0e781cd06c60d940568e6c848721dc2c188a90aba22141fc8589113e16443e08571009a014c02888750c620ea46c38e19185a138412191ed0b3121de026805310da0fb41d8882d10ea21cc4579027108d21ce2fe8e3690db14e429f83ec9087177c22b4839809a013c6658c2d031a12ca414c04d009e351c614818d198d206e02980510c12226c28684f29017019403181a08e8b393c3a28eb482cb00541108164900b0f9c1ef8554857b180415e47ff819e3a3a3fdc13b15a2436a3f2c5cf0bae420c32d437d802a3a5a1aac33906fa0d523efc2030566453c87847d5870a00e406481310d0d1f0e01980b90cf51efe97884aa8f77012c233845f236d0b6e16d906d05ad1ed60cd8e6f26a11eb630980fc8d7f0e7c35f409f8182027a3bbc08f0eed116e2b48239046615240d68aa08573180415c42bf802a17ac22d92fd005d0a463008291057d087e8548e6702cd026610f80b301311e9600a807f1e6a082431247a3802a037c5658f350c491e7e2b2851721b91e6e16b875105b101c600a804f1ed101be015837880db17cc7e3924280d714e42a4823a802b3e3400a4019932e43d200ac7a5003200543d187e480830c6c7ba40158f36006400a879f1155005600c87a3108620a418b801900de01b4035807100823dcc79c855f002a1efc01885f50c821de473d8b17100a409c77788728f471e6c3cfc66f0fa9191e323850f0cde2dc416386248f3b0ea478b479b802a01ac0379265243209f200cc01500d601bc00c888a8dd315642be8f0b1d823b82360c28121910066374921924ca15a400c8f9b0b6616dc36082190ffd1b0690c86e90d823e343ef46c18d82083c2be86e905020c4458b90c90dd61824755887711311b0637480150f761b0411e87a48d831ba400a87bb0f361f0c3da85670d8200547cd821906221e72360c0150f861ed437487bb0d821eb402087a30ce2376c1a8879e8f9b0c543c346e98dd21f0e2c987a48f5f0c4c3c347a5802a2252374c7af1f1a1fec2b187a510161f3485785690dd23e6c10c83170f851ba63d287cd10161fec2b186410ef221b437447cd8bea1f32405c7a5002a1e8a3fdc7a510151fce2bf93848fab15a400c4787841e1e1a3d7c8390f4b206c4368f8d0faa1de472185f3002a3b84374879d0f361ebc18982810baa3a2c3d246e99c863b842be86e90c161fcc10783130cb11fce3fd8e8b0fe51f560208f730faa0c5c83947d5a6ba1f5240dc0150f6a15f47f98fe510352256035806f111709f4932486d843215a47cd48538be6158c7e38e4e907b3bc44ac47ef9cf6390c85843f18f1e1c8489540159f1a005211ec6712081005641e823d1f2621b41f8801526a2214c3c7878b1ee219fc2ac87ef14c64e7a41ec23d202a3e4c3bc8e43002a20f4770888b1de22252445d351002921262ba859a8ca3159c328423d909208f43ea4849847a212454883f111152a4600a85751fe643d2531c4f709f243bc44c48539f1a1f7c85483110ffd213e8778e3103c2188486f82d8907b00543bc8e431dc220f49a886d3002a401c429483d802a213c7c9933311291fbe1f8883d0fde3e343e685f5002a3e4c41c85750ab63fcc32047ef9f1a1f3418a90a90fdd291e0e586469143143c31148898be23ea2440c4271c2921f60238fbe8eeb298c1498ef103c21dd2436c3f1114121962e78ebc90b70fe48a348499f262222419ce771ed920be2ad8644807f158c7e8403b831e329200bccdd17fe326a00ac03f00764adc41788491dba1fbc0aa8017002a059c036806b0342291c419484980764adc417866f0cda20e441e855b21521fbc410d0951d5e4e6a01dd2b700751fd60aa874c807700ec7dc8edd00da01ac0d08fa08e9b45ac23d403b8cde19b401d885b10fa22042f992ff0ef23bd494687f520ba00f60a68a62807701b403581a10cda19bc01e804100762194450819b1e3e3f543a68852807719b4036806b034200f4020803b10da405c0cd87830d022ebc25888490e9b12a462d84271a9100ee01d819b0e9a1ccc76b8e4f10411d3625983f9104100ee036806b034200f401d855b136605340be403f87e2210c455806d00d600fc020806f00e21d3479c85ff20511d367c9874d204620a23a6c4f721de1d32546c13118dd291e0cd8ce8914f0e9c7dd423d8bfe08f244ec5f71f5d194633886508e9b))) (q (q (ReplayFast.packedGroup 6 0x38d618d8b709c670a2c7484e19905a22a41fc88849be315741fc85a09b0f0d447d68bb69afb17ec14085d49a9f01ec81642bd840a082c15e4d4790da16fa67fc973135e17c47d34ce38aba0fe498e40558ac644dc7b6400994b23d9c4f640078cae39648594005840e080c11940038012001c002800300aa4362668c0e32389332e05c91ce998f00cc0618f08994b0c3488685e905362d4a08bc315022d2cde20c84a310510d4e59b83bb06a5328e02881a7092d241e25e85ff0bd9240e7fb824291d34af412147b78486196c32e872b21391ece2b690dc8e9f0a2c15c465182863e0231fc1731ccd090e3c8865b0f22197429686510f223b849a88655213218fc4ac857d0c161dd41218cfe8ca31e4477093510caa426431f89590afa14bc30585c511d21edc3d990870a1a240c9b0935511ad18fe328863f0f22328a328c6510e9e18fc3c88ee1120e42a43fe4ca38cb619743058d7c8e9f1e4437690808ca31e4483c463f8c7e194227ac5fd0a1e1d3c8a684f51e62188c1cf81490f4518fe31f8ca30f22486477093510caa256432d865d0c164d847788a068c7f1e449a88783194a331c32d865d0b8a148c2be863f199635f47788a4c998f1e448034ca58f2219743c887830a46329484b865a994b1e4432d879119c614bc37685d10eca32946634ca38f221e0c6518d4f19a2196c32e860b1a8e35f46718ca502aa331a6bec57d0a1e3a2c9af4d47a43233463c88ca30f06353c6be93511dc219544ac865b0cba182c2be8cd102aa351a6becee126a219544ac865b0cba182c2be90751499353e9978523222533fe67f88ca998f3b843fe93511af9328e65187911a9e331a6bec6d3136d353e9a8865b0cba182c291857d136633446a3898f1de223326a3cd472432232a6a3d21919ff3bc44c64cd18afa11dc25090a9243223a40758b6c999723ac745890a998f1e4477084770caa19742ba895924321282652d0a919c5328e3c886ed20fa1e4432e445387220f943b3845298fb083c189857704e2156c81d86eb0f023e642e5937a985b0c4c61641f983f24a1a637c3311eee1b92631c3a108152db62c484f51dbe0ddc84381df03fe20a455b83b3201a0fcc1d080d318fa01fa414d0871dbe07fc0ef83770b1213d45b68453261a047c09e8aa7170a0fca33ec0490cfa20a261acfd904320a3482c856d038e495a616c55b0c8a1e043bc87851d5639ec9544c298aca145c2de4c059afa37c25ffc3130cae1e2c72b87898cfe190c2e58788977f4c3c9054bbb81e6491a5cdc7071dea393a5c4c41125012e1e2af86e71ed600dc01c85f109a1133618b8313121d09067af8240802b00542664b85802a3cda5c1c01523e92e0600a93a4921300544844b7f802a4e5a5bec015237d2dde00a939896df005476a4b6d802a412a4b6c01512d92d9e00a8e7c96bf00549594b53802a413a5a8c01524a52d3e00a9274968b00547be4497802a125a5a1c01524692cf600a91f8967700548fe4223802a088a598c01522cd2b2e00a8aca961700548a44ae3802a448256bc0151da52b1e00a904c957f00548474ab7802a3d8a55ac0151e252ace00a8ece956300546314741802a1d02555c0151c692aa600a8e32954f00547734aa5802a3b223b8c0150ee12a8e00a8e94805f0054017407f802a01fa550c57d0e7d2a6e0b4909a952b00542f2829b053208648274055806a0152548c5631d850ff62ae83fc8ba718c42e94a6380962b1a4cbc28d20a922ae18a92a08607182c1814795806e470a0b2c5590f29025604a8164913318ec812438387420e0a44ac4c32705222e2fb935690ff158492642d182460b4243bc0e5238902661d980989073034459d477586321dd2414c1e72399206e20d92fc8fe3129c97d42e98c020ba23f2c60119a11f2e300901a8f7b180489147b98c0244c22edc5db0bba177c15747b18282050c31547978be64bba3cac5731e151da62fa92be8db714fc96746b58aca486a2cac6310b29197e9418da0812f152c04b41d380a2074a1b2c015074608247aa42d181c6041a10fc0f1026e04840b8821e839f2b44168409f8776027a08bc67f1cae0a0488e852905f5045616e82d501f648fa021c04d00a60fac4368115022e12ac1d883ed2416160c2c480430f72256432f878b0cfe073c43988a4839f073c2f9883a839f3ea440e4043822a045c029804d07d612ac1d883ed0b1215c42a4920b00ca018c03380690086073c3d5887b0cbe1e3c7b8872106ca220c2ad86b51e8a13e4267920310911ad62ad86b50fee45b489487d286cb197c3c78f7106ca45a443c436589f2205c75a8834839f0134029886d022a0fac08b84ab07620fb42a4857100860d94770878b0cfe1b6c3c886810c1212e40e78813104a203499090e9081e1fb47f187ca8db7405c7d4880c8d6b058c3b44365822a014c02683eb022e12ac1d883ed0b122144999878f0e42482c3d8936d1031010e08a811700a601341f584ab07620fb42c4886d0bde17140218ebd0f1619fc1b28e3711350d9680b88368087014c026886d00860d9444185f310690d962f78e368087171408a81171d7a1e443408043039e204a021c053009a0fac08a811709560ec490585c51d7a1e44340878b0cfe010c80b880d039f0fe441c40438bde010c71c87bc808717bc71c88250f2a0fe40214117822a) (ReplayFast.packedGroup 6 0x8bc0e98db71009074e308861f1a2a0fb45dd8b3d0571049e9c68593159a2cac88386110c3e186c00186370cbe2c9433181271e7632345ad8173178a18dc9d580fd072a3f7c12e8efb24d2074a1cac3ef072a14fc8768aa724d2403c1604b5b800619b42c98acd1656197c5928663191a441c5c191b30cc6186c88386370c22049c79d861f2756345c3788b5a97074584250818096b7474c6b690ed07dd2c7648783f9122d197e2c98acd165619b4308861f0c36000c3328637271a441c2c98b1d02e605ac253865f045e3adc5ad8db718852d6e5c1815b22b62a9c77e4b1d959a129c250910503012a967ef83ee83a7335c96f933f2281049e3b38d5121a5000e2c981d3159a441c00186f104f9000e0e98acd0006050c23a839f0c36184430f8d2d1a2e0684093817118d62f944f485971b59049e5f28ccd195a3462001cacd0b262cac00140c7976a2ec41918bb28007074c2c98acd220e2a94335866d0c22187c30d8637191a05f40c384a109162cb40938b5b1e762eac8b091b31fbe08cc063825d177235d414e8be5163a2f9c4f4838d0b2e000c5e04b1d9a8a313464b804716392d6e0e98593159a441c552839b23bd2bfe127827c954b163c13e853883a7164c3328661159a441c30f866d1b2e17a42a68d2d0236074c13e8e9d02861ef40d08aa51b3a058404c4abd96b62af457f4db795922c226cbcd9702862b34308863717761994336861f0342129c6cec4a103062d2c7514d978cda2b346cb84a11b2e121c882817c9b2f44140c34d8f8de245f26a8c39b2491335e91b8d1e9203128432fc65f18d5140628084fd120133366668cd70b2e33b6657818919d932365669104978b09f4127825524d20e5232fc65f178a371a635cc8d1aa12f9e5f38329064e31aa6c5c20917bd2f261948bc89a2b464476a4be597ca34526b6d09b21c635ae16082d89abf089c117855493d327a46de83271b1d34b629d854d0471344668885971a59167e29f90348a7314e497541278b3e049a68bc13d1ea931ce55383ec98c324ac1fc8950846308c48bd4c5d84e231ba39bc7370b392f166d0859717890a966308c5d18e60a946b64c6198ba0a8c1508c60963704ac58d4c6d8bea4dea62ecd6b18da0a9c6db4c4f804a345a5d5c035007200cc5d54bb99f16438c62e40c7818e2ee25e1c18d183d049e5e18c3d024e313a5e2c3291b85031e0638bc497732f1406580c31771347e013925a9a0f0c142f64cd79a0e062466b439587d60e546944d178052059a680c6f123a5333668081891999325e64b8597194d323668b85971abd0126023804897e72fcc0c68c8c995b165c9368cac97cb2f946db83271b15345668a8f4b1a3d34a62c68c5587de0fac1d78378989b313462a4d27831233e22cfc12b0b3d343e053807e999f48040174c5d898617b2626cc4d0b2e3172656cd0f0b2e349a5f2c3250652365a4f4d26d064a36723e1c7c30d3a2c62024c049008a2f924f3c9e913cd32a60678b5c993333ac0c78cac98cf346c609818d1961319668d818919612f766138d43031a33125edcbdb17b9310e2c68fd2951b3b645464bc3825a04ac0918c9897832f041928bc297cf31941928c6697bf01347614bdb97be062c0c48bda97bf30f40c78bde802f005c5f34c3f9a36367c1928d90978b30fc06080c9178930fe5d880c51a29302e6748c0b031e32a2617cf7f07d930460c68c1097c330bc0c68cce8b43316c6218be08b3f04c40928c3e8a471684291859e994309b46ee8c47864e0c8c6944c3b825632825eecbdd188e063461d4f558c6e352a001c00309a93d4607181189e9b063466b4c43831a310a5d6c18d17593286097812319413106092813318813d2e1918d2c9e8b46c40904f4181a602d23eac6a50fa93cee2b689f58bfe27d279cc1471f013cde0ba82389e6b0e148cc4f31870a0ce41a94f2b803e1282794cd251a320c8c6984bed9d5218045f64d7b8c020ac42f64d7781aa2d726bacd771aea07d40f48d7a9aeb35dc6ba81ed1b1d35de0f581f703e635da672c5b3049e42e2603c13d16f92fc6208890289030ea42404be7991633740c68bf0802f005c0c5818917cd2fb62218b908077004401d818917d90046672803b180d002e7908427001600441a941b59d1e06d40d04f13a1ca0272787d2610bd92f5e7108bd70776385a709cc1319de063c6584bd597aa0eec7094f0b8b1a12a49b14ee78732102a722c1551dea39ec8188e4496cf17fc5b34edd8aba1c8438583c1263616624b6c66f12d92e1630084bf225d0df60a280dd06f906e625e8fb2836f18c41fc83a90b3a1d7c76b93150ead01660268b84801b0b4435486990d8a06e40db805900193b660978133026a313a76ac54b0a860fb226ac0352375094e0d38253073a13541ad93089da7443c8a54ecf8c5a40da764cf1702aa49f2637c31118dd00ee0c5803a9cf3117c73c93329d87034403f49e989f227a2760c1551e5241820ffc05103fe01fa75ac44305b13abe1c892cb06bd32466488d0c9cd717dc7358d889d3f39e49a849578bee17ec4ab4c9188b2324431183771fb93a5e2fb84ce98ef376463b84271bd5324695c862297ef32440c68bf69d2b132c1c490aa9cfb096c7c14e778a4e172423c4e6f8b064582736d0fd216539a630082eb0c4938e6140831105f51dee259877b0c89)) (q (ReplayFast.packedGroup 6 0x16dc7734bc9979234ea63fcc7f1b8e0a8c6f143998732402a76ac399249133e629f85470b79330606e8e8e9847308c67c818f198138b628781e2992717ac6494d8d8c4e178416c424b84960c82193c327064a3632693c8730ce5322e7168d2719153b0e06f85b518c53a5630b85ec9cfb14e49034e778a8215242de42b1846615b41584e75926e117c49d4d139a2634aa09dc6130276352a726d3811b452f2667b818919792f065e08327179138de2db86729c5f37d41938db09c5b06246604bad837606aa5d4cbbd175a2ea2711cc23198206346a04e1f8c56189c2ff913a9bff0e848bf4ad986be0d7403e8ad89bf7179416b4cff8b223ed2499c60f0bd90fc61f89350921317d42f989388edb18048974531852a0b62018c5f30be217d449940098eda2e0448480310eda177429d8e3700122d8a018c76d17021db42ee853b1c6e24245b18cff097e00c47048531133625c47e58980921324243b64de98aea39d423f4ddd8bfa3f123b5c28106221daa524c5750e7d1db6524876c9b734edc6314c05a2c6447a3b6cc0516de36e43b686731be641ac7134dbd9bea0f3c6ef4db98eda19cc7db476d980a2dbc3b64da1837e1e7a3b6cc051bba36e46028e271b7a49647028da10b664a6a17cc2f90ed934be6f48d2f095a378a6cccd991ab936e66028b6f180a36e46eecdbd1ba1370e0f88e949b7330146dc8e051b7b0c8410a8ca49b73301431c83b124660c8492c8d3f1bfe368425685b71bf536de10b802e9b33387c2568e249ad74a4494d8d6a9b2f436c3144d139a3a0c8c6894ca58c723c12602cc050ce6354a602cd97180a12ac2b48a95203a18ec10c8ca51aba0c9c1928dad1b962c9c1648bf6980b30146cc899b131e26ec4b88d9d9eda1cac1214d999b3a30146cb85318a6228f450a845f09563892298c53114a2282447489d68a63354c33983110a62258490a8a331506117c78c89fe8a631054188860b0486240c39582f70e763db42968531125627242fb921513e130166ce8db719fe37a46978df3095a19cc6f78de3079e16c42db87f31b321ff41948c051ba20b1c6dc4cff9b6e0c5c6a9867319fe26144ce89150c1648544ca85f10abe3ae267fcdb71aa619cc18b8dbd1322247c90a8cfe9b7b0c5c6de8913242a262480a87791c861eda6dec3171c9a4d4c2f88dbd242a25ea6ded353122136de1898d969b3b00246cbc4ab1bdd00260048987134e26944c9935312f100261898a4114b229ec20a860b0cb61e2c76b80089aa712ac71545a58b4a354a6bfc5691dd135d629f85470b7d358e2c08f789aa716ac2aa4ccf989e347c07b8cce997f0e8c1cf85bc984332fc0c68c209a8b160c1f94879906a21e41a888168eb31d6402c85be9a67121c9c94d19894a3c1a68bcf2323d13456026805307d534460ef802e9a07066c6a04c339866062c6814d05954e0fba676ce8b0ff9339e13c827b00fd33860cd87ef1df133663378f5299a70c7c88f4c9985021d32508c19b19311dd6508877511b9327e3b9935b0f163fea64cc4b10d024262647c6451cee190a607c62f0c123f84770483d907a23c2601d37908f12eae9888cf88eb301345d542578ab61d62125c24b04ae15525fbcd5d19a606346194bf5984e33140c78cfc97d732646074b2b81a62caa01dc03b1806327c0c78ce0807700ec5fa818d191d00ee0c5818917d5004601d8bf700211d360aa874c987330e46b24a958bd22a5208ac5eb0229306e60d8d3095ff07ec57f4a8d82562a3201dc14d007518fe31f8e6489eb159c27a454b9a2a152a657c1231ea132b61d78f0a988304ac620451b82723c9a0e2c51b0389206e1d7881a994f15dc81d47a3873e1e8a650c55d250914162fa850486570c441954c978ffa13e44d64c9383b20b622a2c5450a9e0fca638c3eb1f3a152e2a5854307dd2cbe0628b2e98d7388c7178db098cb154c0d58aa684cf1644133920a8e5f1cbc2674c4d9ac634642cb8d52988f058c2554bb5825631c23d9c3b323c507160e287b28007000c5da8e72967b2cf46ae4c3f9aca34240c48cd8986f0e8c23a4395872a358a046c08d22c9307e73e80908e9b10443a64c0b98163462608c3a900d9302e6088cae98133e3c8454bf999da34625f9d3711a690ac6158820521c52fbe59d8e9086b70e441ad83ec97c3052423a4a9f891e490202fc3ff00bd19f65f08d5686830d042114335953e0cd20d1c1a30cf92fa60f58d7e97cf33dc60f818f19792ed65668bb5220e164c13e80030eb52f8e6048ce7031e329a5dac0031c7e129c2c98acd1656441400184a1176a18846f98c471b5d0d8e1b18d04978b328461f47a581ae1e92126c3df04992ee60c58c26976b38846d785971c592ece5f18bf3031606245f44bb198162ec45fc818d19252ec60c5818917dd2eae06887a4970710543fa4b5b98ca33ba59ecd030312334a480d161012e0fba330c3b10941197e6dc8d99065234ba1cacf4d186d08be24384a0844f344469941d396763a72093c313122102366a881b88007000c31b85930c36187c566910716564e34093817503a6089c331814316fa18441f483eb0a7e152c04683af23662eec079900f005d089e336817b02de164c3358f2d0b1e3adc48041d3800619b4093817b159a05d4883814316fa4e342c98b2b0c3e186c31b86650cc2129c480822b044e) (ReplayFast.packedGroup 6 0x3447a89163053e01c49d64015801e05ec08d400f8016005414f86bf00e20a7c5d382370bd2002c00a861b01460d242a6853b097e130c5c9801f0302061c0fe8ac516462ed4599800f0f29007e00f84a1053e002c2f485dd0bce130c2608b3120062e0400a8071013e19bc55e832104aa152a04fc4a70ce5005614f85dd00e21894549800b002a01342a54015853e1774038862500160e8c57c809f002a2e8204fc5e91d3a0ae40a18798802b0a7c86185dd00e21894549853b0c9a002c25f84c30982027c239814309424cfc5988014813f0a7c2ee80710c4a082400583a315f214ec32685430eb21e9408081711d520cd2038c00b0c3e2e84085829f0bd201c4748822b030e14ec2ee800b0c3e193414f85e900e23a44115809f056a2f8204fc069020101c619c829f2186002c30f82070c4205242dd80d716fa2b74193839f00e22c3c00791090b26027a193c29f218616ec00586210c3e150c29d85b9053e430c1038eb721520c9a19cc29f0016187c31090c30a7617a462583278a76177432680a3069212f45b48ad316521df47a382a712a90a7e005829f0c3e4eaa15ac4a1020234cc0be429f853e2c3a080c4c309821284598817c813f028c01c8b23159e0c9c5cf40898336287200ac38701462c3c5ca8b2915a62bcc5ac81ef0faa2bb2005c00b00ae02240b880148113002c56a8089013e468c54993aa813f002c56a85e91d3a468400a81730b7502260058ad5014617a425e8e9d234208dc4a5893106a2249a00ac0150016015e5848b55064a2d8a00ac00b15aa1774313854d0a76005454982b50471005600a800b15aa17743138101041216cc5759185072e022402b8ac101460e1404f8b07160a2b8458191db01060ce434b83530df6117c7a1409f8236043404f8ab4870f0e1c59a8b128113002c00a810102f62b542ee86270b664614104811b021a2ad459a80891532027e8da8ac88113002c56a85dd0c4e040457583970b66461400a817b0236043455a8b3516260e1454b80a301122c1454780c5238102260058ad50bba189c08085b3230a00542f4817b0236007c0868ab5166a179c250900322e2022404f410180164eaa02bc17b002b002c56a85dd0c4e005415a817c802b002c9d585dd0016189c56a85b304da17a474e91a1046e153418684f7152e007c00a8afd00ae223c093893680af0e140518039011246bc3eb805701ca041c35486a50d8a04040f786aa82034dac3434015897a12fc4a5894d1262253c4a885f71619002e005918b020212b40c184ad00162c2457880a5002a2b7a256c00b021705ec5744057964212b458f400b8fb62c243ed81870216002c02b87db10f207f406c853b10e613ec1038e370b6e09f418f86f107ae308243ccba10fb7015c0b9810b0b750a7e14f8b4680af060400f800b0bce17a42ee84a120064e9c5498e93094e38da005c38500ae468c557800b014612f443c87db01c22b0c5cb4aaf9616015e02b8aaf1732007c1174aaf80ae028c25e84c3098221e45988f2a80af2abc0be805705922aea560cac1151d2abe9d3854d0bd20c34557817d04563a4400f8e2695df08ac0be40578bd2179c02b410182de16ea02bc10100ae0cd2574d18b0b752b0e7908ace955f028c5b08ac3235a2ba254ccaf703d62bea04fca97070a028c01c90cd01de458c8f084311626027a54bcdf916022c1a1c3c04b008a2aba04fd293013e2c1a1c2c0a3070a0e1c5c5409f814600e434392930d2a2e2c577809f152d002e0518b97171a2b3c0058a98911f028c1a4888e9c1f08149d04e0d840a0ae256fc18915bd37e609a813315f52efe2c88bbe978301a4031840a818f2f040634d759aea4c5a2dfc3df0b060f5c8f985be9bd73d5c78184aa9bcb160c2aa83cb0b7d348e1e585a499e3009400d802304362d4a65acd2b196a06246784c17982e32d40c78cf09a4314e42cf83ec9a17165c6fb4c839bf2368a62ccd0b08ad315e2a08f909883160c90685be97d307dc5f441e389d6078a5dacc4102622ed2620cd23025a316261ecde51bd504a66208128957f11640298abe8def09c437b4c3b8bbe1152440cc8311023892585c0a3159e2bc48d68b96825330ec585812918790e2662b8e0f1c360e24706487d81c621f262bc38b1c212a365468ed91a4204b40988c569c230e141c68e109c1f0e1c1c78e0e9ea311cc238807e9e9b14344fa4f4b803e08642b785390b3e1552419c3f910651cde1fc87369e5b395c71c47378e6e12ca27ac6710afe13d26f2cde5095a34c2794cd171f313c2e6c583ee8e5f15643974d45809a014c6a24ce389f2338a6f4c4151bd13c167dd915b154d3bf601683789a234a7c5a683751a21303e25c8c0e95ff4c9426d451595fe08249344513a1722b2a1b7c58906de144c27640fb81f63bfa0edc51503b53abe9258eae95cf2b9c1bc4ca78b12329a73fc633050217ec73f4efb8bfe188a77cc1c727393ba62f985f112f53b3e2fa803e9bc7103c3b5430385020c0a6e1c5f51d9d2a8e9db852115460e841f5476b8bf61daa193c12b1b850a662af916c84430c9c79441ab84420a640d547c3808a1f0a0edc1db1699151e29f85470b7136561dd8d949af74e2498b4c8b99163502193c3271b760ca46cd4b0b988230ec62b449b9616126a54fcd4f224903fe07f8a9e9a5b34b46bd82329b8f))))) (q (q (q (ReplayFast.packedGroup 6 0x45c3bc878b1cb500f6408831d065a276433489d7137a4b344e6841117e24b0401e466993b219a44e692a312ca0c4c3f78779162919a64ec92c50f6e1ce401ec03d12c90cb618e89d91022234c83c878b1dae0cb44b2866913ae3f6c7ec89cd029a3c32334c811139e0c744ec832d12ca234c83c87910d021e3c755819b102648645af89d5139a12ac13889bd17e212cc0a683f515d64a5218ec8110c020c744eb866d1fad0c7618e863d148e0c7c334431d90220c7440788d2902320444e889d92142248c4eb831712ca291c1408ab9256e27324e8c9231022275c2fa831713a2259452382812442045c304878b13a61b4c9a889d493a320444eb8219052642a418692db11a605344e6873920f120464918813102225945af89cd215a27644de8bf11367053489948118bfa0c441408b130e9a26f2407c80f047e26ca407c23f139e275485689d7148e2744491880f102127464ea8271062e43d43c28683255526ce71a832d12c9204614689d70ab6204c5b789bd139a427c4d9480f9fb61282196c2f5148e234c196921913a90cb62fe8271065a2764336800320d6189c49182df21c10cb64e785fd1022203c4e8832d0a4e38ec4de89cd0822300a196c2710aee083c8678331033e0cb409886590eba32dc2ce81f707fe3c2419386e105020b924e8c271041e0c44491828b05d64b347e689cd13a21edc2ac86e90f1e329c4e94a4792ca275c1898a4713a22c7c37387850d062c8c1984b1f91a6157c136827113aa2c7c8b68922963f0bac300855f06261b9c3c3877913b239ec31b866f16e23c1c93d86271cd2358c0a680f907ae449c5d84a4793ae259418988d3102617fc58f8a4704e2275481f896d1246276436086090d6a274a523cb1f0626291c16f82eb21c2248a58fc31309ee145c4d489d4948f17fc1078629163e27643c3855b207e2754523907b1245291e2be86eb1e463aac3c98ee1048a291c4e94b1f902625b400189d48cd3163458f8923214225941408b210cd619a433689d71572129c4e64b238336273a590c317215a275a58fcb1f2022259418989d70cda48c258fcdd50cda374479784a0962b41cc4de4b139c762732587c5fd156e16ea586c1bd15a52c2e30588c895db1054722428f851e2bb2584c5a70a952c1e673856904323c6c11c82051a1d2c1610d8db69607160c1f74b01a52a044257ec1f921a12bee86881f920cd2be62f082d495ef1804547911e824f0c5c0934af38ff62f722a6c5690a99170e2e1803f02aa25d2578c31712492bb60de82b895d708342a485531dda47ba574c313062e246a51bc9cd204628da21dc43b14c12b8696081550752173c8024099814a026256ecadd1c9d2b7e1d4935a8d7b05542f98281062a190403687790a6a1af256ec72b0f224d4256ac14d04ad2b4e55b864c95430c446be48d794922a8446b4acf91e609c453445bfa5a630e20ffc2d9029607fa005c00b0b7d2b260058cf0958b002c6914ac3801637aa560c00b1bc92afe0058f9c957b002c74a4abb80162e42125c00b049504ee005813a9267002c49946058016181255ac00b1abd169600585a4955f002c6524a99801635fa3b6c00b0ed92a5e0059158952b002c6ee4a938016333a547c00b1a9527a60058c1e849b002c1264231801608c24a6c00b1885252e0058bec9133002c7a2488f80163c3a43cc00b1da5094e0058252900b002c5dd41cf8016073a3fdc00b0ff51eb600587ac8fb7002c40247d7801622623eac00b26111f3e00590da8e07002c38147cb801647ca3ddc00b16ed1ee600592788f4b002c907479980163f4a3bec00b16a51d6600592f48df7002c90046c5801647c235fc00b24e11aae00592328d4b002c777464d80161f2a07ec00b01f9096600582588bdb002c5ab42af80160aba2f4c00b22bd179e005910e8bbb002c3dc40f9801603e22ddc00b1f890246005809081e7002c07944e9801613a22dac00b1d3115560058ea08a9b002c74d454b801615522a1c00b0bd9047e08f8abe8a7749dc4c145158ef2144e721935089f715042a485b88987163468244c18b0a4c6225fd03f038e187415b44bd804e00b41da8770895b002c31b8d0689370a2c16c449997b6109c5d94387986235621c2c011236a333462643838016365a1a9cbab1a810ce62f08626866b01d428a43278afa3ca215acd7b07d50a8624d8498853f16d4289423781be371a0fec3131ca906de2bb8eb0834715a454a411b9d7e3e9475e405f8802017a085c37f0f7504062ae81b681af30ec64840a3806a3cd2038c19713d1015e2fb8d86803f00dc0d1401582724492007c9c308da2712005c00f1016002a007c0150016449c00740158016003c06e801515aa43e41c1401580163304007c00b00ae007c0078b15174d003e005800f00ae0d9400f80150a7621cc5c085e90572028c1a484bd16c62d545cf8b2327520a847a3895480af005400f8056802b002c00781470029003e00585dd003e189c56a8071001e2baa038c53b15aa002c2a685e900e23a748d0823480e3153429d8f3680af2d8c5aa83231681007e0058145003e015c793861d0a76150c2de8d2716ea19945ce40579742007e0058145002b3c9c29d800b0a9a05e411c400f80f63c9a005c0710f9e002c03880568017002c0078071053e17a40b8817b002a0ae43de8201156a) (q (ReplayFast.packedGroup 6 0x5b41908d02815b2abc10b820d0c720ec435585830ad2399c3e2891d11721f743f087e312762aa424b8e27029a2cc42538321066e25840cd857d0c164514756879105120a1c35c8193015602b433c8697013a34fc0b58bd08f8b0ec431683130ac61f144588aa9092e389c253832103361f9c83c8b731a7e15f43c7853702d641441dc8bd091a72ba44ae47378aba1cda459c41107523fa239bc57704e21cda446c6eb0f1e42c2432c7290f1e219423c4739829a1ce243bc15510bf3a24743872b203d1f1e6a48c2b031a3322354c94b22c51a9e69d8bc319791a66661818f184917a669d86651aad176e1fc87b489d7350c5dc8cfc830b06040c2845781aa06821f0c3e108ad0f7665c81891a610b76815903f073a186c89e40f98c0218dc5b88f0705d60a2c734906b0a3a03e42aa82d90f8e11d2168c3a91bd107b62b18c1083cf17a416e410786460032074c27d001902861c581350d110036050800d1a3603a40838e13019e04fc0d040e998d2003468d81070142384c65887ff1b22367c66886a30d5e003468d8107196202846778db11c263a046d580e91165028600680a11a35078e06a91048263458c75484430ed904ae1cb81e309d63bf2083c107014233ba083cca916ba304c06a8bc7020e1a5c6654107825631a46d186a7020e367a095c1771b5d041e43b82c91b2102860b68dae801b065c0988b5b001a05c46d7400d90be2f1c0cb813116b6319c46b8cb11b620f5c6d488d3111a011c0958c69001a1a2c78486970d520b4414e8daf090e367c1538d6923b636941ee8ad8801b04c46588c6901c6217c5e385db032e319c6d883d71b5222346d1812b03da36cc00691110d5202844938d6903ce248a006c1ed1b6631a40718bc711be041c35480a10776249c6d28d69073a0d7c262800c81431a640504927877642fc6d248df91be36cc0f6c1ed12470b1c6bc48df9b3e31a41538d690c4242fc995485f8262065c42f8b5a91af00d40198c6902de2f1a469c37f11670f8c6d348a78eda3aa2446c0c907ae36a2098c1310bb7065c5e241318592368a095cb49026604c4092812b1b5636446588c6901de458c16285db0886150a42fc1731b5d20d62b48ac882b70a6c0ad8e628a7714ec50b4831942e24e418b803e90272ac408e8c588063158c01886409023217c430883126ca3b82407c88d107e21c43a288248f9b20b442388750e8a224a3c3c76d05163ad239fc48717611cee0a68bb08a0f4b7c2488180836b06d406d85068d9b3224547464fa0d639a470790668b2b0ea42ca820d24a118166048f98847b08f44bc8e5f0c0a288411e831b12f118163028a1f0b0e237c2be823d12f24894899814d02c63bdc5064605847a25e441a8b5f141a18143c58ed713820ea4899814d08f9181630293511439181677084f51435166e693864e8b0f08f48548978888343ac2b79044847b1cec4988441047a166c3398605081a288496085868b371104510873b12621e1c9188a1e888308f450e873b12621774220843f20d619b439f443f887e000a220c441266a287a2c3d2cd1419110637888df047a287413885770e7624c42ee828b244a0c4c366859b09ee0bac94d80030882110c83382d90b0e07e211ec23d144219bc11e8a211ea61cec49887c99cd2426c835851d22311f1e0a181f91c651ede337875a847b08f43c3c313244a1e1a11ec73b126208f450f473b8f6e1f24510873b1c7e287a39dc7c7143a489487a87cd0ef21cec46f47c98f8e287418887b7050242b450f90f50ef239ec7cc875b11bd1f1e90c8a1f244a44743bc8281062239ec7cc88df0f6e1d6c39d8a208f6f1edc39fc73f143d1ede7308a0d02aa48941888725216628847918785223a19b450f473b9c863b84780873b14351cfe18992250e7e28843c3c78703fa1c9446f814d141a399431c83b114063c043c5867f0dce33fc50c473f862620d43db8a1d0cde25b47a992b51432280c50685f115da1de439f47b78f6e4894253882114191ede378858d0626489446f916d0d9a09a463e893114360a2c17584f91f9a286239fd2250c811cee7188377140519a694f80531a21017e21c86690b26017c01e8541052642a44ed8e63029a235a21cc56f0e76017c2a0803d0c1619a475e878f1d5615d432a8a491fce05341d384ab08723c543da88d107ea09c4575922c8e77017c2a0803d0c1610e44df4541a642127c2a0865280bf017c334c03d048a486484489ea8873117c4644245a432271a02fc66900be00f430585751d7a1e3c755824509ee10e4966903f137e270c7f384f9074e27145a68fbb039606dc468443980be00f421c92cd0aea276c0aa873e8873422401e4245807a19a402f860b1d7a1e2c76b92cd048a10e44df88a70e7510e63c58ed7081e42244ed88a708f109163058ebd0f1e1c842ba8245196e149c2ac8fe720d22772122c8d1101e235202fc03d0c161edc90c89291d7a1e3c3c587211dae17f402f8e3b124a1cec29383a7196e3eec459405f8f6e00f490c89290bfa182c75e878b1dae1e3438c878f1d5615d43e387c91c76248449289270e760eac810819d1cf210e429a83a70b2e3eec459824503da138402f480f881e4b023dbc03d0622182c3608d7d11a217f471d9219137e271c2ba88a71fcd19a601e8969033640844b1432d829a2fc218ec3150fde) (ReplayFast.packedGroup 6 0x20041fa9057033615e425988611d1a2062021c14d009a013c4058bf70086013c00e801b07ea014c21c845901d2182c033865b0f224d2442e4439809e013461c801b003a195421c848da4322f0221cce370c3e0882074c01d00360fd44258ecb0e623bcc42640438036123402140678c1644fa00ec067003a006c0748671115e22141fa8f11105a158c33f938f273621d4352880880cf019c00e406982de4b92033c66f01d100862b088b2803b019c21c8053003a00840268f530fe203a4250938d084618dc2fe87e30bda2dc2033c43900ce12840338875110a006c1fa805300a20084034882d17820d6442383a90ace41c4741889312ae0d447f5805b1b0a382c42c84e11dbe227a033c065003a00840348067094603a424c88af0ace127c8388359108e4e340888c848933006c41680670946216444283f5108e2a1c7f24439809a006c032804f224a4e52074cbc10035019e1d8801b0087018c0348d450815006e00d843901d2010c03384990f820134032805300a2013c5df8e191e4e19f224cc4990e7e10e4074801b00861ce43d08053009a21b490583a726a21e3c390873b0aba13c239dcfb1104913c6136857500a601442ce884909ee13c439d881907f221ea39dc6091c7e1cea3d0c73f003618f440e47398e72126639f843901d2006c021857500ce1eac3d387a107f20ea424c88648e7f10e4074801b00861cfc0338053009a1e841d8920a8e7f10e4074801b0086019c029804d0762482c2ed87aa8e73014c028804d177d010e026805310da010c7d888a4808722a4032806300a201340278d1500863b7c2518897034221a477087391761010e68a806500c6013402781a100861cfc255401b8872019403181a10f9a007400d804d009e3454253816717611f3618d883e893705b470242b580a2013c24d40e9887220340268053262e0ec415a84f70a2e1f3402680530872203c31e85831a8e3454032804f1e4e03a41179394901f0134029931707620ad427b85172432203a39dc87100ca01340278f270e764012406c0530fe610e402682b5262e13dc28b83b124322032408cee10cb6182c428480d901e204440c88151f122032408c8111d7e409c77088368873345421c863d107619cc40e8053009a010c2429316907f0a4c600483b9a2a199421c806500c6068431e804d009e005c11792b0903b12840214439907e215c33684391152234c434881d11d220ea21cc66d08722214469885d102e1fb656e823c887319b421c87b51a2a234c25587ed1059234e24f80428fdb128c42388750d0a393a24cc55d00a601343858721078a4c4c04d826d1a4110e63368d1507f201940318053003a0084026804f00d220b421c935109461e2c3c8880d06b220540d08ed70d0210445f884791e664b040a683a70fda126446983ec90af20fc68a88a5110619cc332885700ca018c026804f03421a9a42bc3f9104920fe68a86710cde20fc45780530fe6226c46b885700a61fcc44d85790c12209476884a310e1235e2bc8053009a4c5c1d383b11fce21c2469c5491601126e175849a90033b7c255403b80a60134027803a81d30134027866f1761019e2c9806300ce08fc13880e8892b0ec424a816d23251f9e2cf83ee8c8b3e8c32247e38cda41ba38bc4190c72241a288c1830a22061a375d267205518ce1b083f52685136613884d8811b186c04645cb9c720b9226cc3130ab618cc2bb820f09b219042e385cb0c0a3e6405486eb0e4214dc26d83a71d8d136610785770c661e043bc8eab0e4239ec8f784db253a02a41fa84d8866b0cd413e45738c022cec2a14557a10e000c31444bd8aba0fe4143caff162d02b67138599050e02b438b8573097a155c2ba872f87ea415a2b9c4a7015a16641438717062224ac0cd87370de222e2056c28706221f8405645578b320a1c2ab872f0ae61c5a397c31118c11c5e188895c8aaf0a1c2b98599097a0a1c1d886390ce637f419082150d7e33fc2ab831111a625541f884f909ee43bc4ad4573862202b225ec7dd12c10a1e2cc89710b32389c0cd891d097a0a1c4dd84a7130215cc7338f2f131e117c9b38c8d1c4915ce4c0858d094e05740b0819b07622004245817102da15cc4c7845f18b635641518acd270e2ac46924573930217ec2c684a70762200431c8b370ffa1c5c4db83f90ae61f8c7da8eaf135a325c1a8872f054e314a3f1cb370ffa15cc4008639119a0dcc1388b4f120e26b464b924e8e2f0ec431c8aaf0d560dcc58242879c4e12f42cc819b076218e432a89812042176c4c789b71cce1aac14344bd8b32066c48e8e65131e12f43ee9021130112f6732898f0762200431c84a70b1a12f48c9898108422ebc582873503721c4c7e089ac8b330c4c18b890f0b321f9c18983171c4e176c056891a8b330c4c18b85990e2e244a2ccc3170fc2234c2ad8313122217cc2c683b10c722cdc58e84cd0ffa405c54885730f0222c43908fb50b3213e47a34717862e0c4c488858d076218e43f188b11f6a13347a3871708be389a3f1c3170fc2234c713819b0e6e13323f0c4a71e0d0dce656837325a61fc23eec7e7144d1f163f38960815b02b4144c4cd125502b631c83b10d5602b43e28289062622c23e2c0ad0512158c09387e7222615f47f942899c4e18e41d886ab12c20a1c732893b1cea2c2a143ce27090e))) (q (q (ReplayFast.packedGroup 6 0x64c0c884b30152044c1fa82dd041a15242a9876507de0fb413f85b485bb4944540833f0dd60f8416e44f3856a10442b78219215a194c899814d02be05cc11d81ad0666362443f8ef50e6223a4540819b037e2ebc3f18a4e8667240c4fe42b58ade21cc15a897f04320ccc0b6922c86670ad44bf8219245a003c1d482b512fe03ac10c815b011215bc31a814d02e611f47a58bbd04763bd4100873109660fd41dd8d49067a0fac8da87cd0f490ad60aa800f0f3a41fc8568a30843b03cc08841b78e4a1dd2007c6cf139609149a8800f13921b3c4e5821d11a2091413885930f1e1c840db89c324561ba442484f3138906de0db8963001e272412286cf13960ccc11e41b78d9e272c00781b71391087600789c90d9e272c85481b712c5003e12286cf139615d42ad800f12c60ad449090f5062e17d43c087210dce234410e83190b163b8c4e246e7848a0ad449090f50ef2390c367907913950ad636789cb001e258c7ed82450d9e18f42c982b5095619cc2508e2a856b1b3c4e5800f12c609143ba828d0c022b5415a46cf8d9e42b44e446cf848a156c2c990a112c60c4c367882110251b3e8508963048a30b495b88d08d6b058c25386da8ad712a437844f581a627a2122c2450ad623444e384f5124219bc3a18963162e3c8c3c286cf06221b9c35a44f5848a271c33782450ad613d407c89c6848b13d42b588d1139609144e2857b0c12272432b878b0cfe1dbc490800f12c630d480a89c28edf272418b90388ad715ac3eb89c90f5e1dba3ebc7af1396003c85489628f5f1edc4e3476f80be272a35ac73b138515ae2b589cb19b2271a2b5c9c72152258c00786ce89eb271c2b589cb1e0e19bc27a89c90fe60cf47b989c30a1e1ad44b1876f1242157c8b68f7b11a11dbe3f9850f0c0222843128445220e2b341798b7c8d6b15ac4e58f070cde143c2bf93890a9915ae27a89c90fe60cf47b989c30abe17c474588150079003e3b7878b1dc2271400789c70ad61ad44e1400f8ede1e2c77089c50ebe003c1348ebd11a2182c778803c8edf0c4c33f81170dce24844e19215105e271a0dbc5fd1c7607343ba400f89ee06dc4e28609001e271c27c8ebd13861e2c2ff8ed71cae19fc81f892121ea38e44e485351c763c5c3ba400f836e15ac00786cfa4322722007c313001d06de0db89c30d9e271c27a89c90d6b157c3d786b48d9f06dc4e184f70ab213cc3b789c889e713dc843805e836f13dc2b589c70fae27247de833d21de13cc46881cb036e1b3c72b8b17207e24823ebc56b138e156c3b7c7af21de234235ac6d311a115ae2ff856b0d6a27122b5c56b0eea3b843c58e570cfe48643b789c88ad715ac3c58ee1138a17fc35a456ba43e272408b921512410cce19985410ee90cce2b586030aea066c32e82430f1e1e4c39586810e421a0c799882508ba149c1d387d711a209c465b92990665209630184791e2e10342dd8962902f0ea41fc8edc9023066c19781170de91dd64128a17102e209450b877512ee486440848179426205c11e48258eea25dc8568a15062620943378812904b42b450a877512ee0c4c31b88251e0e1cec50785f10abe1b9c3c08f71247623743b49303125e09fc83586010aaa1f22412c77512ee0c4c409481d842a0cfa3bac775243220663ba8819215a285a40cd0a911ba284c1388577047a26fc989875d1c8641e23baca1521421dd450b437d98ae0df496348178bb626fa409c23d033608f4509855b0ef60fe44df47758c7a204c49783170ee9204e3009069141e17c42af88130626419c4bb81bd0b763f640af81fd140220563058eb8902718f43bac8130ef2390c408907912ee3b843ba481390262852408ca1510221fbc3bc8813a14a26fa408c3131429203e0fe8740901b04f444c432785020c44193457381e64a9200dc01b0ae5202e00d88129013006c582480180362b4a3fbc01b160d1fc600d8b0c8fc7006c58744c38036130a1bec01b06f91f6600d8c728fa7006c7a847cd80363c1214fc01b053d0a8600d82a08013006c00447c180362a4a3ddc01b19cd1eae00d8c6483a7006c0e947a780362fba3d1c01b16cd068e00d81a2812b006c04a436580360d923d0c01b0f451df600d8ada8ee3006c5bf474180361eea39fc01b16dd1cee00d896c8e73006c3be46078036181a36dc01b16a119f600d8b4e8383006c0e044f180361b6a270c01b1689125e00d84968933006c5a142238036088a246c01b1595118e00d8ae28873006c56b42b580362b1a0fec01b156d03a600d8ab280ff006c558406780361d02032c01b1555018e00d8aa680a3006c3b8402f803600ba027c01b00fd013600d8996808703f4211403b88c60674258401d8ab24cda00dc01d091a006a00ed38b0076220c00d80651136449400e403b80364e2c031806700860194892801d22661fda00ec01d0086195400d8051009a013c5d8803b033619cc2d88be309c232545fd818f19b5019e02191330ff9018e9c582b5003a006c1fa831d0fa61f642bc905680a738bc6b2404380ca018c0d08043029a007432a8053009a013c033848702c64ac41908e3101d2007400d83f5033612cc39884a31c862042074c01d0fee21ec0fe8ee111061e2c72b90b3259a1f4a033c043029a007432a80511002019c42e887b0c1240141d4881680cf007432a801b00a2) (ReplayFast.packedGroup 6 0x1e4300817b021a08ec11980051012082481f862906be206c23a41bf84360ecc2a54101858e1d3a02dd0ad0ade21cc02d810102e644ca080c28500b608640ad854100d6164c2b786351e9608ec87b90b9040204445ef804f01b6037c0be815f020206fc0178a9503fa0d0c25583ea820338fc2fe805b02b601ac2c982850c6a3d2c85c811121ee08642b7823b0402013c06d817d029a037c05b8bdf04da04042a082c115b2438c0e4901d005a2a54206842306660c8c1dc83890c3e3ad2191c55d06462fc400743b98aea21247f8875c871313dc314838905920ef42ae83b8877b04a4024935117521e2c71e8ed70a0611ec4ee43b9843215d49a88ba90f1e1e2c7b8870b0e423b5c2ce931308f60ee497c823c866710340d685750b2611349a88d6d0f1e1e2c3c982df1ee21c8476b868308f620641998bb72626294a199c90513b50c8e2ae855913b90b766058c150646306a152c0631f750a16854805a82a7206c017410180b644cc0a68293215204040ad854100d615bc31a8873152a312c0b9840d035a0b047a5826d0402072401684231dbe22440a9828508f61ca4390931313e627e40b288da850b08f4538887f13dd054e2c9881913ca298492784f914cd040602d815b0a8201ac2c9856f0c6a45a40e28a9521520a4c8998c4b02e6057c0df8f4b005e07f487b87a5068612ac88483ea81e71a147b3408da4c6060a02dd0ad0202054c035859305ba127c4f2899d1292296c25e88f500b62984741860300d6164c16e849f133a296c4f284bd11ea085418883f90eea18d47dd859107660ebc1de82a5037e203c51f845f011a378202dc21500d6164c16e849f0eea25242fd8a5b13ca0fe42b780f30e2a3f0451f8fbb074e016c14284f7210e299a080c15300d642b40808a21001e0a0e1d58982820342b40a9806b0202247c4a983ab12590406856810102a601ac199828312e63acc4d7433386223262080d0ad02a60f0c080828312a649fc4f74101820242b40a983c512e624b41998fba878b0f0c080806b07f2157420883c50136337a1e2c06b07f215741d4856f20ca0f147de834917360f021e2c26d09ee37c47e4875e877b01ac2c9856f07790f0e8568153001e24e44c183a91d910ef676a8fbd1d8637fc83242a58ade21cc71f8ebb047618740bd82a487570fe4779833f8e461e72199c3a71d9104060808153066642b449688db001e0a04188820f1d810cce0808153215a25ca080c15300d6040414190ad119e0a1e0cd8736850742b44d3410182a601ac8568283020222ec93f88e4850b13e402d41018aee09c410781008507416c11e415380d639840a9828306660a14143819f8aba15d47f383f911d2067a199c3a90509067e1218e9f20a2067c1f841b39ce2090a0cfc72b0e1a04cc1c7846b033e11f494581b30e350a1e961823c850b4b0c00742838bfa01ac2b786350eea0a14143805f13b624942fd82831f760ecc1d79351062208543c7878b0f263dc472b86831c7214a4955826d0b2e08d40d684cf13ba06fc4074283850e0a0c4ed428780d6176c14285fd127e1dd41888d7d146a0a042fd86351f760ecc1d78ef10e82295420686090bb10a160358287050a0fe449f832711dd0a1e492832711a90a16035855d0f6a24fc14388ee85071ed403541539cc201ac0a989670bb6264a0a9c56f00d615d40a9800f047a0ea42ae83f910ca1c2c39083c52626136c04d826d20ca22fa0a9c333082201ac2ba833f0ffa12e43048ee11da23ffc3c6878b0fd225a43f5890f0eba174c76b87b511922fc4141828508f20ffc200846702a6149c1d383ab1f7619d445e867b09fe32da19fc575210e0ddc27b850d15ba25ac32e85590f1e38c43908cb711790cce2b7806b0aea017c1d48e4f1fce1ca44c38595102e2622035c06b243228742fe90ad1c7629e44f58a571c9e104439592c10f2226ac4d1430583fa1db217bcd5503f208ea173c217052a4a2411a42b58c022a3a035d21900d508de17381c30e9d03ce1a88f710e162edc72083c280d742b471f82dd093e0ad453589e10eea066c8108a3b10c6219c2b786350c920ccc182899900d614bc10790570cba23c41fd83f70f221e4c2c886810d062074258894508ce0c44198832f03e61b1a035ca6b033627843ba902114760ccc182899900d62a7c0bb817901e612fc4a28311064e37345e588f107720ef48f58e4b12b101ae535819b0eea408451d8333060a0cfc4cc81c500d6029c0bd87d301e634ac6288cdd1a7a0c4421482f7084a25146078ef912b103ce4cc8a6b064247ac84d8959128a3b8472c8e3880d72664535819b02fa03cc0358321042a47ac832823b12b209b40e386f906222512035c19b1a560c444a2902b207e1bac0e3925f021e34b419e82370a32362c035802d0fb10cfe4cc80971a3e05b40b9879924be14e44a2824b062234aa182c21901d644cc0af816d02e6350411d8305037e07f4483433394d627843ba819b204228ec52e835106660cfc4cc80eb08a635240b6817921890cfe535902114760cfc770907910790cfe3c7878b1ee2395c5db8e39035a419c4a24333841a14bc29a865d24a21e3a16ec56f0b350ad627982b5082215bc31a85fd1c7e42b416e896f02aa0cca16ec8e9075226e40cd927f254e42140aa895f0e521cb477a845d08be1aec7918731149e)) (q (ReplayFast.packedGroup 6 0xc6018800f006e260c14182930bf211dc0028a33213e20c201fc569047500c6042815b0432001403683a9082200fc27b8283098a0a4c731814d02be3624394803124a215a43348a89151502160368283000a00dc4dd803f1006201c082403186a217e426287290e4e1cac7b887130f062edc21782a7006101b601b803f050625cc04284c7000a27fc0ad82190c7613dc18b82931cc605340af806d074e19a454c89f909f227f2042c03712e600fc14185f9010a1c4c3bf80e5000a43cc4ff40e58abe0bc2042c5f9000a27fc2af808509a21bf43bf90f2810b001420885f9085e086431d84f708ee0a9c04283a7153227f427c89f90b1213b419e84a11bad021600289ff0abe19043bc8ef51c9100de01f82830bf2039426480e70ef200dc002911b13fd00de07387790e221c1c01f80e509960a0c0d884c9006e0a042fc84c507520c8c15284112012222c142842b07820314153838f02ae1a1c34a91cf013a02141804157800a22b2073c03f01ca132c14181af099200dc2628ef501ce0ea40d28845054a0c541918ecf1ece1e040ab8159082e1c2c33c83c1078e1a5c062809c834b0a0c01f80e5255a039e00289cb0992075a072c283034a14a40728241139503960f68ef5034a084410985350a520a0c14085f9098a4d2c4228841054a0c5419187810efe3dc436e84d105560aa41a5812d0666039c072847e8667004c8ea41a5834a10440078561050622ac15241a585060a042fc84b70c6207b40d2868e83db0a0c262873d0ef207b45db82a506470c5401841ed85e20c543d441a5850607b477a803f096e18c41d485610eaa137c0d292a7054b001451941a58ac218c425b83a90eaa15c41418ef5050200fc27b85f9098a0c54018847f170e1e043bf815702b23dc436e8bb709a20aac1548845145a0d2c096810909de1a8c0e581a50ce907b64e5800513fe157c35e410586a215841d485f9062e19040f687810efe3dc43858713176e0f1c8fd82850362020c1c680c51ec100fe0828283007e0a944b98293214e236c002801913fd0a964e58559048300140ebc6bd13fd04163a2803f050600145198841108a28841d485f907f2075c97f9239263e40bc9c7834d0f0206c4399875f0e1612cc2918ca107fa04cc120403f850617e4082800f0ac2001451983170c821de400784770a7644cc0a6803e820b1d144fe8105054a109c20282f1800a27fa152c005050611dc4ff84a10abe1af44b985690c7608640ad831718ea37bc75481110fb604fc60c41058e8a27bc413882b08220a0c2fc800513fe405491c84051e3e1dcc3bf81b1069e1ccc38984af085a03240828f3c850b10441a8888b025e10aa141c939125a254c141845d0e8a3acc27b895f204e25842fe86710c450a0e4968411098a255c010889d07ea0a0c27b902712be25842b385830ce216e2141c95307f224b20cfc3a9033d09ae4db8f07094e26944cd897104d63d4c4c789b70e7626b47b687270e263f044c042099ff2090a093c6f1024e1d6c104826b8cde19b44db4209894e1d6c336812713360824254898e84130824093875b0cda2692093c6f104d6049c254898684d71d6c33781270de2129c254898d130a091e1fc8ef3271e1cca093c58f0c6e091c02a8fa7204e3ba440e8126848f163c31b82471fca22243ba897b07623ed2123c75b0cde091c3c1868104d626c44bf426b8f061a0412383f91de5091e12392b71325091e81385868207040c46782471182001446688c50336400445f42478206233c12384a3118609ac45f424782060c845bc88bf0506106412342838206233c461826b91d222f2123c76d116217ec08188cf10521ff430484b91dc21e343c5867f048e230c733849f119a02b432142478206233c2e98ffd04fe23342fe85428207040c4618247268a233445f90271179091e45e82471196040c46188c504122302123c73b118e040c46188c5118222fc22f8f191179040e2538f071196040c4609335118a23340cd88bf03b34d3480b41038c6e129420c8d1911962cdc7978f53268a464c3fe88cd118a0dcc0cd8703116243d43c087831ee21a0445f810308aa117430884b501fa1d0444a83f5011e130a081cabb0bfe231c9a388bc80d707645d6405f8642350a02dc01706a62b443e740058ade18d4035859300b643a485680050646040c0b8817b021a3f64199828b20d20a0c00782eb0eda017c4b989f313de17dc15288db0aee09c41078285015209ac12380a50da207f4389864b13b10a1602f90ad0506016c191856f21d205ec199800f259a27944f781711fb225cc31a876d0f6607f4142908480bf016c31a806b0b2615bc874876d05d60a0c002828b064605ec199817100be07f4052826b0f650a0e035856f00b643a4856906907120c8c0b88fd902064b3431a8283068629c41788a6085071dd41418a20871301ac2ba862f0aba15bc02d90e9064605ec19992cd0c6a0e243ba823d07520fe47f388650e4216741368441014a08342e6830514090e26035805b0ade43a419181711fb24b3431a83890eda176c2068a532582267a1c4c05b0646040c31a834386a217dc833876d035a10347d54333842e32ca191d09b00b50bc61d589ae814b009c01180a508c50a16007805f08be2762104c19b1065001602d81c3000a0bc415b400580b615bc874807d0386) (ReplayFast.packedGroup 6 0xa9c6b8419d8f763de20abc4b90af2182417c853681af3dbc8da82550ad21e92064c29525d1014e899816b00a500b6016917680a7086406492e52142035c2cf85390ce6014c8938e8107dd035e2cf853901ae055c0ce87ff07dd067610c91430466055c156830d0192058c0acc7df1eb5055e10c92e502ae428406486731789055e06b90a104324b940649143046619cc19c830d02d205b43f28ad902ad035e10c92e5153e067406b82190c56428497280c90ce5035e850821925ca450c119863b055a0c1c18682c902b2035c3d690f1030d035e06b800882b308648a18233055a0c340648158833b428410c92e50192167c29c9143046618ec10283a10a420674339911506ee00240d382ad157a062418641a786720564186419d874247fa0c5c1710011062624584a082b3058c2504157990a2f5c00741458f764c0208fc0230052047a09bc005147904ce69e8c9b086a34e2096d163214605f2091d099193e1cac0078f670ac617242e78eb8821718042f690768123160c04841099aaa086c33e82d881eb107c1a340ef86222042072c3731cc9038e18990b081470f9c05140e18bee0a12068c63d0b31032631d8f4a80d7085c03540c58c6e253205dd16f154502e62aa8c7081470344126409380c60afa041c611100901860be805d845e061a020c3d909e900d601a80411a6a02ec6fa4041806a010465d805d183a02e40c78137179d01766fa80e1006a2f3c0628158806b00d460e804119762fcc0c78060806b37d40498ded0316017404983e31bbe0f5c6f38f5d1be605b40678cf502f22f3c051808300ba024c6f680ef18f2010465d80c901c6048c01a80470d1a0d6419b810a819307940ce8145009d028e06790fe8107024c0208cbb01de31e40918ddb25760eec0ab405d812637b40418ddf01de31e40208cbb00ba34d40c48cf517e63754593800d0146039202ecdf301ea020c6ef80931bda03bc63c805d01924aec0208cbb01ca063c0ce87ff1839020e02e80ef0126020c064c041197603bc63c80e30246042435186af195d01760498ded008232ec0778c7901c6011c6fa84351bbe032402e8b39035d01760208cbb01de31e40718123019204243568705012637b402e846e8193024c6f68041197610d46ef843101de04b495d40a383d207cc6c082c71b7d024e0998de7008232ec0778c79024600d40518d3517e606240648cf51bea3754593800d01262b3421884451bbe0dfc43e81f503e6069c6fb4093808232ec69a8dd517e6062467a8b27001a3f7c12e8d8103d237d41f18ddf019203bc63c8123006a066c5e280930c42342a0d3c6211b7d028e6f981470266379c0208cbb01de31e40918035008e05b40bc8cf5179e063c0628df5183a469c79387ff1bbe00346df837f03e63c2405186b3086232ba099d12700822fcc1eb8df481df03bc099418b8716056209bc16b19e904ce0208cbb1a6a37cc0b8818919e904b67428e47097645745a640ef82ee37ca030c13319e901066fa804103a636fc0c58cf500c2111c2248ae518f204b48d38ddf00962cfc6f380ef0146078c5e740ef9b7e07ac0f981f703de06746c08d9f1bee35bc0778dda8147028c79c8dda80c301040308137179e031400a8de682b30f5c6f3406180c22f3c09bc04101c305e46f9406183a636fc6f68135031633d4020813900c2377c22881b123c2458c0708c79079e379c04181570776376c0ac819d0d19020e19e92ba80c3062c67a803303a636fc6f6806114c61a5c8e74061831633d404181d31b7e010409c81f303ee04dc0ce8d9f1bee01842468de683170104099c16d1be501866ed92bb1e6101060e9804119ea36fc69a806103163d746f681a70266073c05d916318f20f5c60683291b3e07b4761845f1bee07dc58d404180c2062c6f98f5d039e2dac85184870f7e12ac5e282d307aa01043ad90b90b5e1f020c5cb4b031611240e98dbf1a6a2dac0be80cd07be0ca455a8d9e83172d2c91e406183a6075c6ef83e303ae377c0c58ded036234d40e780bb181a458c030418b83ae377c5a58cf51a6a062c1f18c1c83af34d40eb8b4b19ea074c6df818b15ca30746ea802310720ca400641d7839e458c6f683811a6a012c05d81d300c331e46f681d7257601840cecdbf03de0672030cded18f2075c95d8dbf006a34d40998f090dc20b9403090bf0c55075e69a803502663cfc6df81eb1b020b4c6ea41cf9a6a02ec218844708a237b46ef813300960e040e78c79006a074c6df823b03ae3a9c234871b05c246e20cec19d1add08ee6f68381009634d40998f5d178a07b66df8c79006a37b476180df1bee07dc34490b50d964aec9578ee7098a164c28441d79c3e4aea0e9c2c91ba9073e2268b6b114d04de09b8b6b03d607dc0f78d811bee35bc26981ce83630e2c0d7c3cf1bcd069e1c08dbc834b093c3a881f900520404923419d9b7e2dac0f581f303ee36046cf82531bed05660258c0d07c6377a05dc0c90176379c1eb8c1c81eb05b467a40ef81de05646df82c71ba903be269820116d603bc07880f5219609441278bf482b30d9416f802300560d2410081d3257608ac0ac8ec31bcd05665e781a7039213141ab412f825e00d41c585e282af2cbc86b41058b26353a073c251240903960918035008e0e0438f408585c60674197406d884200ba01bc7dd0f89)))) (q (q (ReplayFast.packedGroup 6 0x18a221dc5690672431c21d8a61098227d41fa9138846b26741f2820f11ea09dc2b4820d04690f964ce8e3906720c5c2fa922287331dd44f28a5b0336160c224899d0732252432684e1083a106c0af8607153629841f292d68733279419c8449133a18ec7f287850d061e0418b843b0526118c53085ff0aca3dcc483862907320b7c90e85bc88c715a410c854d074e4942224c3391fca1e1434187791cf61e0438585630b260c4c21d832f06620b7c31486010bfe252453087691f9e22ac811835102a214d436a83c688770ce427b85170875111e0ba8264887300d419c843906260c5c0b8899d12921bbc61a81ad14c21dd4220d0c713c910e61898317133a3f644a4402ba48a2a3c015854f2681074e5f58be70b2e1a640e944358386016e175805a87bb169c55a428987ba33ca036c7c317f9006e31c806d00350016002828882b300140ac4189800a0622217c00527610186002806084d700141354037800a00da056c005015910b60028660885700145674429800a38da212c0051c4d10860028c60882f00149af440d800a4972202c0051c1110060028a6e87ff001443743fd800a21aa1f8c00515050fae002882287cf001447943e3800a22e21f0c00511d50f7e002885487b3001453b43c5800a29621e1c005131d0f06002891c877b00144cd43b9800a29921dbc00512b90e7e00288e2871b00144a84389800a29ca1c0c00514f50dfe00289a486ef00145204373800a27b21b2c00511f90d66002890c86af00145254353800a29421a7c00513750d360028a4c8697001453f4347800a242a1a2c00515150d0e00289b6867300145364333800a29a2191c00515090c5600288a2861f00144b0430b800a24ea184c005128d0c1e002895a860700144fd4301800a236217cc00513c50b16002892a857f00144b842bd800a27da15ac005103d0ab60028a5e855700144f842a7800a2552150c00514890a6e00289ac850b0014512424b800a28ba111c005145506a60028a08813f001449b4095800a2602032c06526ee0a8418783b5076e0a6c017405b800a016c04f8095015a37ba02dc0050c2618e402d8095015a06a424386650ff632d43ff8c168353016c31c861304960bbc0d4822302f23c9c11942238916106402d86130c7215cc0be8d010276004202dc00500b619ca0d4c00500b619cc31c8613044606a4245824b8bda3cba0d4c6390c26088c07e90f1094e184c11186390c3a125c65181a924d22a5c3dc84930496330474787ff00ee34a2125c1870b1a08c2111c09f00b6088c00286730cc6092c8c9842121e205f466087ff22c1092e31c83b10461088e002809f012a02b46e9409f800a016c04f4095800a016c33981630db61994185405b800a016c2d685a70cde18e4309861f2182088c04a80ad055a184c30f866f0b4e16b411190c10c720a1412582c50cfa0a9c1da87ca854f43049b9424b8c72184c30f8a970f72122c0044095852616ec72e8309083e0252111d0c10c720b0c2f687b90012122424584830a96088c125405b800a0a9c33786390c3a39dc67c922f015a0aac02d86ab0641016e309863900b61ffc156ccb50ff6374a02dc2ef0c72016c60b8879058a1ee2155c005054e187473b922f015a0bbc15584571cf90aae337861f0556399c00442ab8c2618e424584870bda374a154cd2f090e30f2153c2a7081201fa153c66f000a101c3394265800a19ca12fc3210b0a08541638264837b001410c80530cca19cc22b92e482f70a2c83b916324de3a8a0bac2eb20ee419c0de82eb051618040ba817b2452097c3148e2d22c60b6212fc17502f60bac83387bd05d21f240de861b155a39f42d381c30c7213c43ea41c3800a12820bac2eb20ce0ba40de81c30ad20a2c0ba8acd08ea2df43f9916305ae0b643cd81f904be32fa0bac2eb0f7a0ba43e4866f0ad20a2c3008629001214742d987f7229605d416b90650641060e14a928880d70a5403540f18306061c07f80f0850b169c2d686fa83bb0774298428382be398a07cc75b01f1094e6ce87748097012c023843c84a312ac6b241eb9a2634740f583291b2509360f6896884832c2411c423b8e7e4b6c0b18485087103e6300864701f108be09e8a8e844b0cf47a641e7803e13920bfc31102aa39b206cc07301b205fa0ccc19905c60cba08ac28b170a38c40f081e7022905fe851916302fd00a6014802301fa0142101c5fb1fc507de0aa830283df36ec3328db483db049c08141eb85be0c9468941e98716484a0f2c16d19ad078e2c990f681e303c415741d78e060ad20e9ccfb19ee165c67541cf8f1e3af20d2c1550626217a034c3f90ef5017603e8075057a013c3be8e0c809b013483580690b82147431087e5021e1fda026c28d1cc6069402e804d02c605c46a941a580ba01340b180f10c0216045b884ad08460d142a6404d809a1804146863b20d62afc3f981a505d61e1a02ec1cf0b020a340e986671d2208ac820805c83a70a3474882250619073e1468e9115de0a3474881cf044a3a920e7d06b051a3a740e7863b0c022c9c2aa82c91871073e1468e9d188e0b245938c38836302f47b2406980d206be179810f0fc901a60d780690a3e4a6a0d7c409080e013a034c28d073e01a474e8e910292080c204804e80d3050c30080690b6e1e82034c28d1cc6086403441a798f6) (q (ReplayFast.packedGroup 6 0x139a068c01b01a24b143c59390813717fc14686270a2e0992022c7850d061e0c34087790d6e390c3bf87130be6006c0cd8a1126a241e4779832f0662119c232865b019607cc2e7827525021b5c02286c6809b034439984b30716013435d85f320e6409c3bf84030e261c3c5c4868b008b484c022819480d71e143c98e5a809b1cb43c28c8e807739940a68fec803701ac02683170306053400d803b04ae3c94494403b862e00ec035801b009a062200dc06b0136013401d801b062e09044a9892d048e257a0c4caf1128a176c49f4183a266006a098c1c30a2101ae04d804d04ca006c029c1af0c760bac84d906720d639a409883a3030611d4270815f10010136029803b009a006a029c19d0136006c10c81ed00d6441474781a1047204e402985b3226605ac01f84491ad501ae0ce806b0c22187c00d821903da056c04d803b0c7644cc0af81d7248e150c0c4818705ce1f4c2218c9303f90b9e30f84ab04423bfc1ee41d78346006a035c09b007601ac0e1800880d7006c04d819d047208640f6815b0c7642a41498e5f22663f7c2b4873900d60b9c027807f023a35cc61d81d685cf101c9964239843207b42b4815b0c762b0c2c18ac50a9a068c39c83db075e40746d0835d047214741d2423980d6013c03f811d1ae6210c0ebc2e719ca18a20cec09b003608642b481d703da08e417b8ac30b061f4c2a683cb07b61fe4405819c85ef00ec13dc1c31c5508e613c8f4f178907b613d8f4883af15a48ee81d700a609dc28d90c115ea44cc315816b0a1e0bdc6c641d78ad2086456185830a9a394c1ed81b5220a2d74421409ba142006a01dd2dd0037026c01d83130036075c0de8983204e0afa0ebc1d70eea3c9415f41d78be6327c08d8999242a26542af8f871d721ff43058e8b1309046e28a90168037026c189801b134e0c4c01d809b0236075c00d9215135e157c31c860122261dfc38982bf1f82264441a8aaf1cca128c3dc821702ba114c049401b83ae17cc08d803b06260afc2b18ee50ffa1fcc31c8835155e0dd400d41d78236026c01d8313130648544bd8ee9057e0e9c7758ced12e9071631c82e903ad046e04d803b02360bac145870320ce41ac734817b1f9a383a08dc2650137026c01d80f98cde03e204dc09b0626268c0cd811b1346263415f897f269a3f9208dc09b062600ec3818999057e409c4bf409b86260afc04d811b00760c4c0f683f90aee09c411e8ec509ee40fc4cf90c7035a419a04dc03b0626026a08dc313057e00ec2ad831303da136c3af867f25fe026e77486eb0bb900ee18b83130c5a00ec1e48ae90ab60afc1d4811b020615dc1388b1d0b3a2a443b0875f0b9217142e3843b0be217cc3a48ed70e121d5c2b6847f26fa47ec10681c501360d2411c89f51e9a09f427b87fd016e138c8e7869b06a9046e189831700760afc1e48ae9024e046c01b43c986260c5c48783c9006e0c4c18b8f2500750f261898317122e0c4c18b803b033624447ea8cd912250f1e39d843a85ff058c0e142e598663572101c40f0c16080a00dc217003507660ec8774831f0c4c2be818f17fe1de42e286428493216c7d441d5988a05dc66a418f841e15f432c40d19dae19fc647404b8c261fea023c5bf187d00ee06889148003066c2b18313214a0f243bd87810efe1de43c1878507ee0fe41fd870b1d561d2c38c8e7b0d6e1a0434184b100760cbc19881f30866011c21b8dc300960002023c563087a06542e285d1008a3c747cc85350d8e1f0c01c83c6800307cc02382e50dbe1b8434886d91e12331c8e48001078e075429a852d05fe063c1248274809707cc2b1860d00960b9437087011e12331c8e48b87078e14249934433862617242eb84331fda3e640ca815104ea1a84057443b8bea17c448c43a7a00e0e9c1bf83a70f1a1c4c15f8fc101290e9e3c5867f11120afe15f83a712e610ec4b7844108721c0c01e8f010f1619fc90a901512d510e615f84cd12d2066c21c803d2032003a21cc3a712e610ec4b784391dc233b221cc2bf099a10e43c5867f0c8510e621c82be8883259c15f83a7024625ca21dc00f057e17cc1d389730a2a4bfa21cc5f3001d0e9e4b483a7007a0afc0cd843b087225ba21dc19b074e00f415f873b12d6157c9a7800e874f10ec4b384a9074d10ee68c896f0762479c2528419093a05c484d843a874f0e9c783896e88770afc48790f50f0a1a0c1d38967015a25a40cd933102064b6401e843983b2003a1d3c969057e0e9c48784cd21ea003c3c2868303364cc47ea81030ad600f21d3c2bf12d211dc00781c3202e1de43c18ef50d0216340cd8ef31e663f5472483f508ba00f41d384a926860fbc6cc833d019e4dd4440439981b6440a146c62900b6188a0dec775037a252483381ad037a252419c81c708822982120c1bd129242a447a824114d609c461a823704ca10e400690f704fa3adc06f89e506be2f5a120c1bd129201362b4828d0506056c10c8fd90c76180484d85bb20ce2a6c0b787f1009a3bfc1204235833634c20dec339062e0f9419c89e50ac60c5c2fa86410f061a0452d81bd147e26c43ba41bd846a0ce418b8035038637441cc861f08e611c43dd81bd0cbd08d619c8235062e0f961328034846b1dd44ce83e5041e23d419c83170bea14a432087810e1614d411a81ad08762792224c5ff0a2e) (ReplayFast.packedGroup 6 0x218ac79f00010c4e2c9836a86070dc400042fd8ee2000217bc7f300010b9e9c4800085971cec00042c38e720002159d2d100010a76355800085231a94000428d9e0e0002144d207000109f62c9911484f3164c88442778b2642e2137c6d300010996745800084af394c000424b9ee60002123cb7100010916443800084831fe4000422d8a16000210fc5170001083e2c982648403143c00041fd8cde00020f8c5b3000107a62d8800083ab16b400041c58b5600020d8c5a9000106462d380008317168c000417b8b0a00020bcc583000105de2bf800082c315a400041438aca00020a0c51f000104be28e8000824b164c20541158b2609f2086c2770001041e2db800081eb102400040f3880e0002075c2790001039e2de800081c734ac54f8dcc81bb070c9ca40d981ba0362044c473011103863008114805318e401440218bee0082066c3b501e9031642985c2818317ac1c140a1946e04da044c07b1015019679780c480874bdc1e240018142019451890a100ca0304000804310ee25fa02ac01b00a901761ce805d208d0006032804300020224381893500360334518831d12fe1d642ff8a2308da2cdc51440cd80ca1c0c49a84a50de2238406690a112fd03363b4804280030004044c0650ee9000603280a1146242840328a31140e25fc11e8089094e0ec4021801b00ca09142b180010c661dea050c65501990196032819b0086006c2f986430f0a1a0c050832f05be1e0c340833104da12c422e80cd01c218dc021801b006a1994110817702da31dc07192e30385038e2ef85eb111e4a5a070c0cd0142010c00d80350cca37ba066c04300360f92050c0cd008601942f9801b0c861e0c340819b096212cc6e983e5008601942f9801b0c861e14341819b0662032c19781f308ca119c3bc8e7b1e5e219c43180a10dc603844cc80eb1ba103860f985cb041e1b1a066c04300ca01362f9801b0c861e0c340819b0962119c25987850d060cc419781f301960132060c01b008502ae175817a813b006c83940658086027403289a3015623ec06680e100364ad41d8805b0ed2253c0608499038a426c0bb828881c30334253809c819b295c03289a3015623ec107804300361e5a055c09d0086006c8398779256e010c00d8065134649dc52b409d80ca268c0218a79003641cc3bc8e431cf6038a032c065008627ac7f287791dea1ad47278a5680cb010c4f58fe50ef2390c53c806514ae058c83c8c5e80cb29e40218adf13d5010e04e8043066601941a18155049641743968f23226a41a41db409d80860ccc032834302aa0f6418a834b06060ea43ce85610e521c9c38587131d92092c2088e6b0e8a4d2c1a8888b01c2119407981f120120fec26a406780ce00d2032d0a122660534021833301ce0d12021c043094601941a280431cca2db40a68323013a0d0c770878b1cae1c0c85983b6813b4b24021406587b2010c0cd84a508321c0c8a980ad092a34c2021c0ab06860d34066833300860edc14083111705010e0558065019a02741a28d1f0c6e180402185dc81cf2fc412540cd819a01941d8863905d61db4245848f093103361a680cd068a182c03280ab068605341db80ad050207f2066c0ab068601941d8814d069a4ad4253805b04960f640cd80c1076e039c85940c18bba122c24c40ab80ca02ac0b18332815742841a2834d08ee01940a683d904ca12ac0cd824317e20944703872b0d7205a40b5831922aa06440c98c8717b20d1c1d680ab1e2501961ec809d068a030419980650686066c1a6824b019a0edc797831f068e2c5c073d359175d019618d909301d60192066c09d068a030419985dd083e092c0cd834d175e1cd438983031f82497c1a540c1813a0d141a690a10686092c05cc45f210902761ec819b069a4084125408f82862df2040c48d1e15019e0198067093602040b9816f1cbe023c96f822b0521023e0b7817316f605740e28bdd1c0e03342838ab48103126c0408187011e121c703408f813a023c0408e5f00ce00cc5bd8d1f0f4e381c11680a2813b126c6a183251b8a019c3008b7b0171020624d8d4317a603041928dc500ce180414e8033056635c4083837b013a058404080e7240a360c10f8795024a331204ec067021a00cc04e920518924ce204ec0670936350c1928dc517a60acc6b880c1053a02066138081013a1a5c36190531b060b2c5ee41078282081c5bd8bdf01732bcc7034067820e05a472f8067015a313a033cc7b006602e40c582a3040208b40e48dc5020e135c03341079cbe02e400d83111a86030e0cd837e8173126c6a1801b03360e32019c00d02f22f4c0838e4d1a8602e47008e8f1982033c6fe8c2703621a5c34986950d3a303400680c300662c641378c83025e07a416581d482f339346a181791c09041e0838dc484730c4408141fd85fa196a05cd1270171054e2558c6a817302e464640b38166054a05cce81028e115c30f8f27017214e42cf8e07088a0fb20ebc36f210e11d20d3c0dd034d02e630f80b9220a036c00640b984da18843ff910500ee037406a861905860b1c0eb863b017232320ebc5390b3e4c2c27783210c6e199c2aa8c2e83a3016c3d69338800b00141888438835f10d49838232834f036c0678c40817f006c05f419d803600d20c5c1a7006906260b4818a830713f427f836703a2))) (q (q (ReplayFast.packedGroup 6 0x34a2012c0111a020aec1194023964a0b4c16382cd0b1a00940118d8f0f3601f403c91dd05ba1ddc0888d0102f901b659282c7059a39cc850858d0c6e177c94b800301062afc03683b307e60d241f4406d883a11cc0b3805183860612013c6370c020bac2ee80272536155c001843f0f0e419c37881f8804f009c7ac84a916da0c7c02881f9020101460138f59063e177420e841b09522db414580510a7e0ecc3d581c1040a0d0c05a80ba80a3177401382eb05160b6422784a90b1a0fa41d0827c804f0a2c2ee82eb005218042c6863700a21bc401382d9151e179c07d80732026108c7e183f2804f1bc42ee858d025601b42118eff004e0fcc7a083e880db0bac3de4051800641ac31b866505d22bda014cf2f256a016c25386f1076242842c6802900a202b40408ea905a60b3c5a680d308323994976863f0f721c5c973843b067a18441b68a8d00da20e49698227018e0aa45f2807113ce165c6ca406d8b1a0fbc0f7827917d2031c6cd8271065249b4280806c81a74ad402d83b1094e1634001929725c6428c0398105154902068508051015a020425386f1256a18dc20c845501ca4b9c308874081034ad402d84a70de20ec42c68003252e4a44971849525ce0b640ae843b183602d4334807700ea2b9a028c70300064a6a014c3b1094e4ad430780290c36016c3788f2f2142163431b80d3037e152c10b8809092e014420f817103ca10ec55d814b072e020411040d3a56a183c02d84a70de218dc2b6812106e20a7c082832306d6034c5b68a8f05b904862b683b1094e4ad4307802900b61bc4797858d07d20fbc1cb83131a0204a41198441040a2db409082d9056235b2090c63722c621e4090925502f9057e1c6836526fe0dfa0acd28f047904be1b98425090103ce086930a81d343041be40e7956a061a060c66505ad02de6118c8b019e3a3c05b85eb05ad02de8c981c31c0500fe0fe8161043218ec0f6803f01d20e8c0b9816f016e030400480f302f20ed40d180e70c3a04bc0ff40f388b209645fb40c1843203a41fb803f03da058c0ad81fd0c3e030425582208183058410c863b01821f4a05bc0b7165a110c30885ba816f086407483f702b6058431d80b7018306ec16140b782be03a41fb803f016e1fc431d80f30182087c87140f381d208641d18173007e02dc31d901d059203cc499844d1aba372c1948dac81e708640f6811d009e05e4079828881d300fc10c81ed03fa18ec21481f101d606441f2815902d202dc06080e9023a10d4027924b06da0e92060c5e1018102de0fe80b682d31f4c5964159821a03ac0b0863b0f4a00fc10c81ed02c607f40ac87d30956070c5fb4159807e058c0b481a301d306441f2803f02c618ec80e8a97058e03a41b781ab045605620b4c19107ca043407581610c761e940f881fd252e070c5fb90bb001100fe10c81ed02c247740b48c9d02d63a3c882851b007e10d46b641299b16095413b40f78006399c00184a90006428431b8f5901ee2fdc31b90a100063d6407b8b3d2672184407e40f78d5201960c080f725bd011e6608039807238ac0328039008e41ac18c81c3015a00d2032c03900ca0d2461c40b785fe0022032c0391982011c61c825b079a2e941aa4039807218dc10780648093163487682331a0245e41a3403980ca00e4850820e807300e402d8cc10092022e0e18b3c8093330402d87ad1a3e059c0458423055e012201cc0650c3e11641e983d10072184c02d820f21423304008856d0f3101260e181868073187c22c806507220db41e98455083a18742188cc1072a0e1c3e3838f00720b1c177929b00fe0124088840b016e04a42d081f5084e42d209dc655041d019607a80f300fd005e09983d507960f5c00b8665041e0f9412f401787960f541eb861300b6005c3d68065041e07141f2879880cb04cc1eb861300b642840328167011606bc2224133879e0f5c30f826d0852037c08382070c6e428433284a9022a3304025937319a604ec002812703360c4400d8133061511168508cc1002e313c2b69177046504ee1078cc12142109431b861f088a04ec20583d70cca4dca205c20f1982428431b8b250816302c0e88bf88817037c18f840a888b33047ac84a9059211641e98c1a837314e411981b9039111061028a7c887b08b481f443ba5aa0fca21cc555095510de3818446865b08541ae430d84320cb418640e38b26038a1ccc59321f501762c9805c834f164c1cc4001834e000207cc0f9000110d6224800083db07b400043c7878e000212fc25f000110ce2c9852482eb05d4000442f89820002215c7d100010aee2c982ba8817164c880437d86fa000201fc03f000105160a2800088131f84000409181220002203c7b70001100e2c9842e87f713ec00043f79e3600021f2c54d00010cd62c98334836b06d400043dd9aea00021ecc5930c9d0f265818000876f164c21543858b260e12005c00b00010ed65628000875f30a400043ad958600021d3cac100010e8e9728000873b151c00040bb8b2602ea1c1ce6f00010dee98b800086eb38b400043718b262a7a1b7cda100010dae2c98db886cf1694000435d955e00021aaca9900010d3698080008697485400043498b262caa1a3c59322fd0d163d180008687164c9db43339c6a0002191c59318c5068e0d180008637164c75b431788b6) (ReplayFast.packedGroup 6 0x160098027000a44cc01f819c805b006c839800e804f003c08d800480270afc002801b00d63c8c85887890f15001601686550026009c002800c8027009c162837307d60ad40cd802d057e0014193852b0fde338418086f304de021419782bd05c23b842bc86090f161e440038e570d72053c0a88e390422003c101876b082619e400986d70d6609d408c80bd032900b614992dd05f20c3400740278516003c01382f9061a073415f40278caa1c0c21b8fdb02ea009c01a4029821e0bcc15b4027800a180400d865520ce0bac0d681c7081a0aac013800f1d2e144c39e402789ee100a012c1d50145008e1d08a7c8033154410d82170609005e11e83f9001d005600d804520e5003610780348017481471140038006102414680f9066612a4005826b078e0afc00d80c51326261405f877480170ccc07c8407059610240058425047a003400a82810e9a23bc14c83c4802b22dc1c69091127d003647b84012122294a005c19b06660a34254840703fa10242c6863702c20904005800d002e005427b82e7028a0d340e187b101cd005e12b8161048201fc64691dd16ba18ac6c6820106ea35546278355085a0d8a00ac1fd04ae0584120807f06660a3420382cb048e10242c686371ace18546ad8015189e1f041ba8d8c802b12a42048ce902aa1dd422f80a0801b1b340da87991761000e0148027002a13dc0018f59001a005c00c8023004a0c244c588b4804b0694024402383360a041888c5d00462ae4023402386220f9c2ad85f5004631b200cc4f70006005c0cd858d0cd63d6401380290032156c00d81a5042a00942fa8c6d022e1de437a87471cf60cc471c826d0a5e0984131824913be072c54e803c804b156c0348924803313dc00180171eb2009c014801900920c2200cc00309ee005c0cd80290622006417c83f901c50066188815524ee44d437986ed06621ae413681930152418a00bc19b1eb200a48508017077a0f0c41982be802f066c850801b0072428409382be801b0054001863725e2187430784e91eb213dc01380292142003448b837f00320932006c425001a156c00b89a90059005e064801702b224fa00bc063047e156c2fa8fef223a045c0a68155029e05443c087790e8e1d7c51a8f711cf638e4106852f19fe02642c58a53005e295426783370c1a079a006c38d078a0ddc89a84150dda1cac4be8535025d000e27b8027005242842c6831f002e000c332800d004a012c0af855d06e5012e2ad84d900590096081891700320dfa006c029004e13dc18f801700061994850819b001a006c012803982061bdc13440258ab6163426c81a5116a17d488e80238ef239ec71c852f04922352006c19b0052009c18f800d00720eac1808c5d058900360cd831f2142040c39b82be800742847a980030c4e17bc2ff819d004a066c011804b07860254081845f04e2356c0d3800c8097066c188803900930c2c05c809e804b109401240238336008c023829b0206156437b8cb6808f066c01c92770de64cc41f080b9073d00e61db83e718de0c22011c19b25fe1e043908269020606940ec88e6802f0c7c0138029214218dc16f8617059218742f68017004500b645b88ef02aa17d47f7402586ee0e341bf83c505022e0a011c19d00460d941c6837f078a15dc138828102aa0cac2128cab031a1812011c19b001a09c41db810302fe0f8a00bc61d1ce63d4c10586170c42428431b81a7063615cc07f817c802b008c2548003002a005c94880c10c55005e00a8023004e00a4850863705da0bbc01286650c2600e402380170059011e66087ff08ae074c2cf8d1f189e03f440481b8802f4284212819b0c6e005c00283f90bd100e633290a10c6e4304099802d084a011c01c86a6808f07445e4803987f20012016ccb503a24dca012c2ef05da005401184a90006009c01490a10c6e4bc43ad8efb058e2d340128399063600b2012c025005a474c06e402d838603c2012ccc11d1e1ffc22b8d2100ee08cc0168378802b008c31b80150592012c9784015804612a400180270052428431586290cca2be42ff82c1002a00940f58d770465009613b839903f60c6c0964015a2c607840e180150a36019200ac1eb19522d7400a914b00ee01bc1334023804e00a40118e7321421634012853f00721784309861105b2070c754804700923404654871d011901261f983ef0726036409240479ae6047c0c292df267600541f74039964a18dc01c82c9157618a42218002807300942b68e73164a42842c68637007218a416c800308e6020c3b38295052e070c04992df030a1c74893890080730bb40238039241900967398b252142163431b804900a201b4314879905920bb41778025008e00e422b87e680db178430982d903861f04754818102720612028c58d0c6e39cc850800308e61844041879900a101263788e73073201240e180f680931bc431b858d0d8a0e640f181bf169a09e48508d29023e059c2c683ef085a0b9201cc1d10ffe009601c838480472c9401382c70046155c0ed81df0bfe0724378858d004a0cd418d80d701be3e52012c58d046601248768d0107dd008e59282d3059a39cc01380290c6e01b42a1861108aa1bc40fc8b2505a60b1c16690a1004601c40128c4f1b1e1e6c03a8fdf05b901c6378858d134201c489281a100ee3152038c07b020a)) (q (ReplayFast.packedGroup 6 0x90417e814480270034008c013001e08f400180110702011c52d4011804a05d4008402580060f141bb837f005607dc1c480ab0719004e11e8013004a0f14007802b04ca0e22015c37f02aa1044770878b1dae11ea012c025001e00460088c9f063a264a012c5f3193e010c00c8ee505d208dc0f68a550606013a009c003047a0e0452d928f001e269a008c425127e1c9448b400b8c36004c0068179159a3234005802500560044144800d016e388c7ef83cd1bf60a72015c025001a2b348838611027a301c117802b00b21512008c02500160034646801300660714016808b002218e4020402d85ba4b4c020825d005900ce006800b02f2186c1444025801600340bc861b05120034646800309563d5c406817907620094883801306ce0f3c17b80cd021100963288767062a08c4030400b801a3234566910702f2000c083800b09563d5c01283b1156a0dec0478060801700340838c8d220e186c308802b0016035c1e483830022003c04b402b82f2186c308813d03ae00aa005c00d016e10bc005402d8bca0b6200bc005191a0034001801704960e6c8cf8475027a007401681c30956347c59e402d801a005c0a1831504963544328801d043e000c64681790c72152c81f8639001a02b4114829d064201846e9401d801a0a440074017801a000c22e876700460d4400e8291002d008e20082a116160fc200ec003191a004c22e8351002e0ec400e837f069e2c2c1e1401d86a218e40068003003a008c2fb819b064a0e041bb8aa10baa103c1c6827f00ae06b415c401d8c720034001801d1b81008e69b801d853a0c8200bc1c309563852009c61f02922ab40068621073a0fec5d18354801f086400681ed02b6058431d8293215242847318091007e0bfc009800f220a005c3e9814101d610aa00bc3ad248a2fda007c00d03da003c6a94013801a058410c81ed0526398c01f824100fd003e31582fd023a022468683db06a90036007801b00261954006400f8046004c317800f0862005c00e93510f1e1e343c5874b0e42395c0168309077a0ffc1fe87750bf60c4471c86e51f9e14a429a821104260f9c0a78ef10772055c20986770dfe1b240c1912b1e864232016c013002e008c32a80ad0019007600280130aea19743c58e57002e008c56e8095226a027a00bc013000a005c0cf87ec802f001414992db2152004c1db85750cba1e3c39093130789003e00985750cba1e3c390800f0c76056c14990a925b60a0c7318005029a157400b8cb709ee007433483b902ca0ab479d8341120d007656e82d10351005e1f082d107cd003e00985750cba1e2c72b878f0e42008c00784f7000a44b41c6837f1c7214a48958005002e0fe45508376801f008c0098655001e02b40168033041e109400e819b04a200f41b88152807b093c8608af50a363632019c23907c500b601180ad0026195411f8321003b004c32a820f0956381a007c0230026003c00e93510f161e4c72b86830dca030c998401d8026008c007802d080a00740e7402da1de105c0818d7d073d00760098023001e101475e878b005a007408183e11bc60e7a016c4050ffa0d5c6f18222803b004c011800f080a3af43c9868303321e4435c878b1cae1d2c2ba89b5003a0f0c1ef80071c720844109814f03521dac20986770d3e1ac408c802d0df2065413980ae805b066c1bb401d80261014011800f003a001401680950026008c0078405003a00140db802d95422b741de401d8e42001431c83b119fe007414d8ce306fd007675e878b1bc60a1400b801c801f15d41e0830b0e4a451444683090f161e4c75587211cae1a0c93983e321de0c1c00782a708420072007c215001d008e14580130caa008c01682eb1f9a083c1ec402d8516004c32a82eb0f7a00b4835884f00a60c82011c0130caa008c1078237006a00cc5bd806701c2045421980db09d5008e0118c052135008e01e82e9051608dc86882eb20ce2bec14787bd1f9a017403180b300460c4c905403d8c02004c32a82eb080500b609d801380060114016820f00a6004a016c003007a00b2023d28f134d00f6850803d008b006c006403da14200148548359050e0e0201cc4110365009e296853505020c4468b82fa804300841d8863906a6004c14e8175054a117c19080371b9d00861a7800506a60ce47b6872d1e460ce40aa84ab0042354c684816d03360942010c1552166111c18740138006004c0108027000a0fe401c820f033638741b88d5a80730d4c22f82a4804f000c10780270c72106473284a31cce381c0b8810b0059009e0018013000a0d3c1d583388043001400983f900060d3c22e8021032e009c19c833f0969009e01092ed191900860098003004e0084381802d841e00dc01a4021854a11c4239845d000a0fe419c802107e241a4152845d000a0ce401083f10bfe070c1878131068e38845c7861f043a31fa013c003041e000c006803705d230dc734401380060e02007c56d0d7d0016007800500060bc2007c013001e4b7415f4013800600144f7802d0f0a1a0c3c186810ef23bd44f2800f057e209c415801b1e66066c198832f096607cc09a80cb0716004c85a800d0099004e4d9919a801f003c01e8003000a009a007c003000a004c4f2800f0be6000c0028e67007639940b88281213624b2013c9ef017e003a009d28f001d) (ReplayFast.packedGroup 6 0x3a0014300800300021c0c17580070c5211cc2388019046e013a002c00b001200140088027001d00260068009000a004400780010016001c184832707ce09bc1dc85790e5e10ba005c0110006066c0104009800a000c1de80c3004100160078123001e090c395801f0009000e0048005001e006c85287791c863c04004800f024600240018005003642943bc8e43001e003483c8ee111ce09bc51c4009800a000c0078009026e23a40d44009800a000c007800904a5000e00292dd0016000c007801b214a1de472187ef200e25d2005c0030352005c006800f25ba401c3c58e57015a000c04a809f05020bec106835c8007000c004c00f21120042001c003002e003c004830b0016004c1f0400b864e44cc1e14009802200540074003802e00440b180ad000637bc0b6823480070034001800100b61244005848702f201cc0048391255e0fb41af9157016243fa001c01702c602b4001800b090e01b41b44003801a092c008801702c602b46ec800506a237bc0b8817318ee2f3422e83bb077e1914001400b8016000200bc0710001003e000802500e2005c008800f017e003c012802300c600a496e80668053003400b801b20e61de473d8b17065a0192011c023004b003400b8011001e0094026806e804b00341968017003600fa007c017001e010c00e8045005201e40238281007600740228025002d00a6006801d008a005c0158025834a01ba007c4310002003c0388046801f10c4007802380460012007c00d002e17d4008819b00d2010400d8291008a03bc17082e3022e1bd439983311a9a1da4259846126d100060ce800d004a05e4014834504ca0014000845d002e00440e18e2b0336358400782ad07721dd42bc835120ae385c1fa83911ca200b4421400f802e2b84474800f012900a6012805d04f500060128029002e00440cd8001005e356c019803104120c22019c00d02f201dc07a80db019e035470e83af06b62f5400240319d1e06846e4813f19020a8c01a402f8022066c01791050062003c0068b1100be058410a83a6806300340cd800f021a017a017c00d04ad00060068e291aca00048824029974600a4012860100663594145807520d5007e3ce801e805b00340174029804a00a4016402f8a36114465483dc805b00b400681a11e4e0004067824507ba017429e844b0ed900b60a3906a8053449c8354025801a0ec40bc83e5005200348ee83b10c720d74012829d01d204e401e4029801a00440cd83b10c720a7402f4019801a00640f64007801a07c40f484f7000e005c017802d247206b40148317014e0bf2016c00d000e005c037821f005900be0068007002e01bc10f8031005b003c0d28048804f00543ba4007801a001c30e821f03e2062c0d8800d051e1ef4052802f0566206c038401f9c9e0252003c00d09ee087c1008007001e034400f83070ffa009c01c8222803f0034008820109ee062c0d8861d028207a4770878f0f221d2c35c87630396007c006802d015208540cd81950226077416c85e5052e0b0a00fc0111dc21e3c3a5876303961d4c1b087910d72003c030819b05b60b540898295052e065405487d8800f003c01b82ad07720c241de85790c123b34770908d0bf20c4414086c1000e1764299878b242e0cec07686fd1cae133c17d8087003d00de02580371dc23e1c294878b12823cb44ca404b92860c743fe40378c1215e400d8ff51f0e3b6a011c01700de409c02a8042802f016401192dd0022005c0118703015a003401183b10c720a7401f40218e06128c97680ad1a61005e00b80208047008c00780528047014420882f50046012c01b82810fe9008e002800d00a2008c02b83a90f3a1ca47b8870b003205841a58f9700d5008e008843100ba117c00b81c31c49000e001802280f3000c48440218006008203ac003087101ce001809a80e3000c223406f800606f2036c003031100c6001803080bf000c02f4037800600da004c003001101ae00183f080d3000c422406780062642032c00311d9018e001893c80c3000c190405d800612aa02cc0030549015e001835280a7000c1a7405180060ce2025c003061d012600189ae808f000c49c40458006260a021c003141501060018840807b000c006832105b6479410086248067066c0084013801a0cb2008c00d00220cb4009402d82f603ca009c041007a00b4009803300864b743fe40438006063c53a403380060104016801b0026010c01989a7008a0034015800314e2157c8b68952808b000c006843d12a600142fa82810ac64c0a019c00d02ee00ca021c00d0afa063c0bb801b02c200cc021899f045a089427640438be2157c7fa860b166e261a020c003005a006c00980410206010c45b84370069010e001831d11fd0106006803d11f205dc0198012807b004c01e804125ba040a020c003007a00b447f8f8711ee18242bc800d0a0a0d2c45b403d802600b400d803d007f000c96484a30642374a01ec01325ba000c2bd84b909ba00b400d8321007a290c4d3860d047a103c73f895315fa2d9201ec6090cae1e2c33f809d047900b6009802d25ba0dfa019c23b07c900b61b28013000608f417a8381001a00ac212838d15421b041bb8609166e0e22015c70302e900960b0817904ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27094 : (runProg 6 (evenMask 217) (s27094,get4 s27094 0) p27094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h46 h47 h64 h78 h86 h91 h94 h96 h102 h103 h106 h112 h123 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27094 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4416,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u68 Z1008 68),(R Z5753 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2050,Z6938,Z2050,Z2050⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7790 u31 31) u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4666 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1242 57),Z5859,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2321 u47 47),(R Z7166 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3337⟩,⟨⟨Z436,Z5298,Z436,Z436⟩,⟨Z1472,Z6318,Z1472,Z1472⟩,⟨Z2678,(R Z7385 u47 47),Z2678,Z2678⟩,Z3645⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5549 u106 106),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u4 Z1827 4),Z6610,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2834 117),(R (R Z7596 u64 64) u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4506 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),(R (R Z5773 u106 106) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2128 121),(R (R Z7005 u31 31) u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 Z3098 124),(R (R Z7839 u46 46) u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4714,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1299,Z6038,Z1299,Z1299⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z7197,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,Z3388⟩,⟨⟨(R Z541 u79 79),(R (R Z5353 u102 102) u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6382,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2715,Z7439,Z2715,Z2715⟩,Z3732⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z5567 u112 112),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u68 Z1863 68),(R (R Z6698 u46 46) u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2885 u64 64),(R (R Z7656 u31 31) u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z4208 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4585 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1135,(R Z5800 u112 112),Z1135,Z1135⟩,⟨Z2217,Z7048,Z2217,Z2217⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z345 4),Z5226,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1340 u94 94),Z6126,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7262 u31 31) u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3489⟩,⟨⟨(R u68 Z586 68),Z5391,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1694 65),(R Z6478 u46 46),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2741 117),(R (R Z7458 u31 31) u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3778⟩,⟨⟨Z899,(R (R (R Z5665 u102 102) u106 106) u112 112),Z899,Z899⟩,⟨(R Z1945 u46 46),Z6818,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2910,(R Z7697 u31 31),Z2910,Z2910⟩,Z4252⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4632,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1176,Z5827,Z1176,Z1176⟩,⟨Z2247,Z7089,Z2247,Z2247⟩,Z3245⟩,⟨⟨Z387,(R Z5273 u106 106),Z387,Z387⟩,⟨(R u32 Z1405 32),Z6234,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2623,Z7300,Z2623,Z2623⟩,Z3585⟩,⟨⟨(R u78 Z634 78),Z5417,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1765,(R Z6550 u94 94),Z1765,Z1765⟩,⟨(R u53 Z2759 53),(R (R Z7485 u46 46) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3828⟩,⟨⟨(R u91 Z961 91),(R Z5683 u102 102),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u103 Z2020 103),(R Z6898 u47 47),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u121 Z2934 121),(R Z7754 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4420,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1015 68),(R Z5759 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2066 103),Z6944,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z3010 57),(R (R Z7796 u31 31) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4678,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1254 57),Z5868,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2326,(R Z7172 u64 64),Z2326,Z2326⟩,Z3352⟩,⟨⟨(R Z462 u14 14),Z5306,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1496 u94 94),(R Z6334 u46 46),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2692 u60 60),(R (R Z7396 u47 47) u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3672⟩,⟨⟨(R u15 Z706 15),Z5553,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1834 4),(R Z6626 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7634 u31 31),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4510 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1108 86),(R Z5779 u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2152,(R Z7012 u46 46),Z2152,Z2152⟩,⟨(R u124 (R Z3102 u123 123) 124),(R (R Z7847 u47 47) u64 64),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨Z281,Z4720,Z281,Z281⟩,⟨Z1310,Z6054,Z1310,Z1310⟩,⟨(R u103 Z2444 103),(R Z7201 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3417⟩,⟨⟨(R u4 Z555 4),(R Z5359 u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1623 32),(R Z6398 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2725 53),(R Z7443 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3738⟩,⟨⟨(R u65 Z845 65),Z5572,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1879 53),(R Z6728 u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2896,(R Z7677 u64 64),Z2896,Z2896⟩,(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4590,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1155 u31 31),Z5807,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2224,(R Z7059 u31 31),Z2224,Z2224⟩,Z3196⟩,⟨⟨(R u4 Z352 4),Z5230,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1373 91),Z6142,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2573,(R Z7269 u47 47),Z2573,Z2573⟩,Z3500⟩,⟨⟨(R u68 Z592 68),Z5396,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1712,(R Z6492 u64 64),Z1712,Z1712⟩,⟨(R u117 Z2745 117),(R Z7465 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3787⟩,⟨⟨Z914,(R (R Z5670 u102 102) u106 106),Z914,Z914⟩,⟨(R Z1950 u46 46),(R Z6829 u94 94),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2917 57),(R Z7726 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4267 u102 102)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4636,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1180,Z5833,Z1180,Z1180⟩,⟨Z2264,(R Z7117 u64 64),Z2264,Z2264⟩,(R Z3259 u123 123)⟩,⟨⟨(R u1 Z398 1),Z5281,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1423 91),(R Z6254 u94 94),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2646,(R Z7306 u64 64),Z2646,Z2646⟩,Z3593⟩,⟨⟨(R u78 Z679 78),(R (R Z5525 u102 102) u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1788 u39 39),(R (R Z6566 u64 64) u94 94),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7511 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3833⟩,⟨⟨(R u4 Z976 4),(R (R Z5688 u102 102) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2024 103),Z6909,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z2943 121),(R (R Z7759 u46 46) u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4373 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4479 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1041 53),(R Z5763 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u57 Z2089 57),(R Z6979 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 Z3090 124),Z7810,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u65 Z213 65),Z4691,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1271 121),Z5982,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2336,(R Z7185 u47 47),Z2336,Z2336⟩,Z3359⟩,⟨⟨(R Z490 u106 106),(R Z5330 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1501 32),(R Z6348 u64 64),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2698,(R Z7424 u94 94),Z2698,Z2698⟩,Z3707⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z5558,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u68 Z1848 68),(R Z6662 u47 47),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7642 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3885⟩⟩,⟨⟨⟨Z35,(R Z4560 u106 106),Z35,Z35⟩,⟨(R u86 Z1121 86),(R Z5785 u106 106),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2189,(R Z7028 u47 47),Z2189,Z2189⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u103 Z317 103),Z5194,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1322,Z6078,Z1322,Z1322⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7237 u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3424⟩,⟨⟨(R u4 Z563 4),(R (R Z5375 u106 106) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z6422,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u53 Z2731 53),(R (R Z7450 u47 47) u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3758⟩,⟨⟨Z879,Z5577,Z879,Z879⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6781,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2902,(R (R Z7686 u47 47) u64 64),Z2902,Z2902⟩,Z4236⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4604,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1161,Z5816,Z1161,Z1161⟩,⟨Z2233,(R Z7073 u31 31),Z2233,Z2233⟩,(R Z3208 u94 94)⟩,⟨⟨(R u68 Z366 68),(R (R Z5248 u102 102) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1381 91),Z6162,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2585,(R Z7284 u47 47),Z2585,Z2585⟩,Z3539⟩,⟨⟨(R u15 Z613 15),(R Z5401 u112 112),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1729,Z6510,Z1729,Z1729⟩,⟨(R u117 Z2750 117),(R Z7475 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3797⟩,⟨⟨(R Z938 u27 27),(R Z5674 u102 102),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u103 Z2009 103),(R (R Z6852 u31 31) u46 46),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z2922 57),(R (R (R Z7737 u31 31) u46 46) u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4644,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1191 32),(R Z5842 u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u124 Z2276 124),(R Z7124 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3301 124)⟩,⟨⟨(R u65 Z418 65),Z5288,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u124 Z1435 124),(R Z6278 u46 46),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2662,(R (R Z7353 u31 31) u94 94),Z2662,Z2662⟩,Z3613⟩,⟨⟨(R u78 Z685 78),(R Z5530 u102 102),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1799,(R Z6582 u31 31),Z1799,Z1799⟩,⟨Z2806,(R (R Z7538 u31 31) u64 64),Z2806,Z2806⟩,Z3854⟩,⟨⟨(R u4 Z986 4),(R Z5696 u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2028 103),(R Z6923 u31 31),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u57 Z2951 57),(R (R Z7764 u46 46) u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4384 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4496 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5768 u106 106) u112 112),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u121 Z2121 121),(R (R Z6997 u46 46) u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 Z3094 124),(R Z7819 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z225,Z4702,Z225,Z225⟩,⟨(R u121 Z1279 121),(R Z6014 u46 46),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2345,Z7191,Z2345,Z2345⟩,Z3376⟩,⟨⟨(R Z517 u27 27),Z5334,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1590 91),(R Z6362 u94 94),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u124 Z2706 124),(R Z7431 u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3719⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5562,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u68 Z1857 68),(R Z6678 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2880 u64 64),(R (R Z7648 u46 46) u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3971⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4574 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R u86 Z1126 86) u94 94),Z5791,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R Z2210 u47 47),(R (R Z7035 u47 47) u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z335 4),Z5206,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1336 u94 94),Z6110,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7254 u47 47) u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3465⟩,⟨⟨(R u68 Z577 68),(R Z5381 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u1 Z1663 1),(R Z6454 u94 94),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2737 117),(R Z7454 u31 31),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3762⟩,⟨⟨(R Z890 u22 22),Z5583,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1928,Z6787,Z1928,Z1928⟩,⟨Z2906,(R (R Z7693 u46 46) u94 94),Z2906,Z2906⟩,Z4240⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4620,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1165,(R Z5821 u112 112),Z1165,Z1165⟩,⟨(R Z2240 u123 123),(R Z7078 u46 46),(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u68 Z373 68),(R Z5256 u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z6194 u94 94),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2608,(R (R Z7291 u47 47) u64 64),Z2608,Z2608⟩,Z3548⟩,⟨⟨Z619,Z5408,Z619,Z619⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6530 u64 64),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u53 Z2754 53),(R Z7480 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3806⟩,⟨⟨(R u91 Z945 91),(R Z5679 u102 102),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u103 Z2013 103),(R (R Z6882 u47 47) u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u57 Z2929 57),(R (R Z7745 u47 47) u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4296⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4652 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1221 86),(R Z5849 u112 112),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z7136 u64 64) u94 94),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3321⟩,⟨⟨(R u65 Z427 65),(R Z5293 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,Z6302,Z1464,Z1464⟩,⟨Z2667,(R (R Z7367 u31 31) u47 47),Z2667,Z2667⟩,Z3619⟩,⟨⟨(R u78 Z693 78),(R (R Z5544 u106 106) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1815,(R (R Z6592 u31 31) u47 47),Z1815,Z1815⟩,⟨(R u53 Z2817 53),(R Z7577 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3873⟩,⟨⟨(R u68 Z999 68),(R Z5701 u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2044,(R Z6931 u64 64),Z2044,Z2044⟩,⟨(R u57 Z2955 57),(R (R Z7775 u31 31) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4398⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4417,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),(R (R Z5754 u106 106) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2053 u39 39),Z6939,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2977 121),(R (R (R Z7791 u31 31) u46 46) u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4668 u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1244 57),Z5862,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2322,(R (R Z7167 u46 46) u47 47),Z2322,Z2322⟩,Z3339⟩,⟨⟨Z440,Z5299,Z440,Z440⟩,⟨(R Z1473 u31 31),Z6322,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2679,(R (R Z7392 u46 46) u47 47),Z2679,Z2679⟩,Z3649⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5550 u106 106),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u4 Z1828 4),(R Z6614 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7604 u31 31) u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4507 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),(R Z5775 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2131 u106 106),(R (R Z7006 u31 31) u47 47),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 (R Z3099 u123 123) 124),(R (R Z7841 u47 47) u64 64),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨(R u86 Z257 86),Z4715,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1300,Z6042,Z1300,Z1300⟩,⟨(R u103 Z2438 103),(R Z7198 u46 46),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3412⟩,⟨⟨(R u4 Z548 4),(R Z5354 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1617 32),(R Z6386 u46 46),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2721 53),(R Z7440 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3733⟩,⟨⟨(R u1 Z814 1),(R Z5568 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1864 68),(R (R Z6700 u46 46) u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2890,(R (R Z7659 u31 31) u64 64),Z2890,Z2890⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨Z88,(R Z4586 u106 106),Z88,Z88⟩,⟨Z1141,(R Z5801 u112 112),Z1141,Z1141⟩,⟨Z2219,(R Z7050 u47 47),Z2219,Z2219⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u4 Z346 4),Z5227,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1368 91),(R Z6130 u94 94),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7263 u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3491⟩,⟨⟨(R u68 Z587 68),Z5392,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1700 65),(R Z6482 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2742 117),(R (R Z7460 u31 31) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3780⟩,⟨⟨(R u86 Z901 86),(R (R Z5666 u102 102) u106 106),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R Z1946 u46 46),(R Z6819 u94 94),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2911,(R Z7703 u31 31),Z2911,Z2911⟩,Z4258⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4633,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1177,Z5828,Z1177,Z1177⟩,⟨Z2249,(R Z7094 u64 64),Z2249,Z2249⟩,Z3246⟩,⟨⟨(R u1 Z389 1),(R Z5275 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1406 32),Z6238,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2634,(R Z7303 u46 46),Z2634,Z2634⟩,Z3586⟩,⟨⟨(R u78 Z635 78),(R (R Z5522 u102 102) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1773,(R (R Z6554 u46 46) u94 94),Z1773,Z1773⟩,⟨(R u53 Z2761 53),(R Z7486 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3829⟩,⟨⟨Z966,(R Z5685 u102 102),Z966,Z966⟩,⟨(R u103 Z2021 103),(R Z6900 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u121 Z2939 121),(R (R Z7755 u46 46) u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4474 u102 102) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1016 68),(R Z5760 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z6945 u64 64),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u57 Z3011 57),(R Z7802 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4686,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5871,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2328,(R Z7179 u31 31),Z2328,Z2328⟩,Z3353⟩,⟨⟨(R Z466 u14 14),Z5308,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1497 u94 94),(R Z6338 u47 47),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2693,(R Z7410 u64 64),Z2693,Z2693⟩,Z3675⟩,⟨⟨(R u15 Z707 15),Z5554,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1836 4),Z6654,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2845 117),Z7637,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4511 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1114 86),(R Z5781 u106 106),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2157 u46 46),(R Z7013 u47 47),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 (R Z3103 u123 123) 124),(R (R (R Z7850 u46 46) u47 47) u64 64),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u15 Z289 15),Z4730,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1313,(R Z6066 u31 31),Z1313,Z1313⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z7228 u94 94),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3418⟩,⟨⟨(R u4 Z557 4),(R Z5361 u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z6402,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u53 Z2726 53),(R (R Z7444 u31 31) u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3739⟩,⟨⟨Z859,Z5573,Z859,Z859⟩,⟨(R u53 Z1888 53),Z6740,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2899,(R Z7681 u64 64),Z2899,Z2899⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4592,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1157,Z5809,Z1157,Z1157⟩,⟨Z2226,(R Z7067 u64 64),Z2226,Z2226⟩,Z3198⟩,⟨⟨(R u4 Z353 4),Z5231,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1375 91),Z6146,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2576,(R Z7279 u46 46),Z2576,Z2576⟩,Z3505⟩,⟨⟨Z595,(R Z5397 u112 112),Z595,Z595⟩,⟨Z1718,(R Z6494 u94 94),Z1718,Z1718⟩,⟨(R u117 Z2747 117),Z7466,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3789⟩,⟨⟨Z917,(R (R Z5671 u102 102) u106 106),Z917,Z917⟩,⟨(R u103 Z2005 103),(R (R Z6839 u31 31) u94 94),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u57 Z2918 57),(R (R Z7727 u46 46) u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4268 u102 102)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4641,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1181,Z5834,Z1181,Z1181⟩,⟨(R Z2266 u60 60),(R Z7118 u94 94),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u1 Z401 1),Z5283,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z6262,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2649,(R Z7334 u31 31),Z2649,Z2649⟩,Z3594⟩,⟨⟨(R u78 Z680 78),(R Z5526 u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1789,(R (R Z6568 u64 64) u94 94),Z1789,Z1789⟩,⟨(R u117 Z2784 117),Z7516,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3835⟩,⟨⟨(R u4 Z978 4),(R (R Z5689 u102 102) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2025 103),Z6910,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u121 Z2944 121),(R (R Z7760 u47 47) u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4375 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4480 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1043 53),(R Z5764 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u57 Z2091 57),(R Z6981 u64 64),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u124 Z3091 124),(R Z7811 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u65 Z214 65),Z4692,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5998,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2339,(R Z7187 u64 64),Z2339,Z2339⟩,Z3372⟩,⟨⟨Z493,Z5331,Z493,Z493⟩,⟨(R u32 Z1504 32),Z6350,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u124 Z2700 124),(R Z7425 u31 31),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3710⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R Z5559 u112 112),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u68 Z1851 68),Z6666,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2859,(R (R Z7643 u31 31) u94 94),Z2859,Z2859⟩,Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4562 u106 106) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z5788 u106 106),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2193,(R (R Z7031 u46 46) u47 47),Z2193,Z2193⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u103 Z323 103),(R Z5196 u102 102),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1328,(R Z6086 u46 46),Z1328,Z1328⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7245 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3427⟩,⟨⟨(R u4 Z564 4),(R Z5376 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z6434 u46 46),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u53 Z2732 53),(R Z7451 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3759⟩,⟨⟨(R Z885 u22 22),Z5579,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6782,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2903,(R Z7687 u64 64),Z2903,Z2903⟩,Z4237⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4606,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1162,(R Z5817 u112 112),Z1162,Z1162⟩,⟨(R Z2236 u123 123),Z7074,(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u68 Z367 68),(R Z5249 u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1384 91),(R Z6166 u64 64),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2601,(R (R Z7287 u46 46) u47 47),Z2601,Z2601⟩,Z3540⟩,⟨⟨(R u15 Z614 15),(R Z5402 u112 112),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1734,Z6514,Z1734,Z1734⟩,⟨(R u117 Z2751 117),(R Z7476 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3799⟩,⟨⟨Z940,(R Z5675 u102 102),Z940,Z940⟩,⟨(R u103 Z2010 103),(R (R Z6855 u31 31) u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2926 57),(R (R (R Z7738 u31 31) u47 47) u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4646,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1202 32),(R Z5845 u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u124 Z2278 124),(R Z7131 u94 94),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u65 Z421 65),Z5290,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 Z1436 124),(R Z6290 u64 64),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2663 u123 123),(R (R Z7359 u47 47) u94 94),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3614⟩,⟨⟨(R u78 Z687 78),(R Z5531 u102 102),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u103 Z1802 103),(R (R Z6585 u31 31) u46 46),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2807 53),(R Z7545 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3861⟩,⟨⟨(R u4 Z987 4),(R Z5697 u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2029 103),Z6924,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z2952 57),(R (R (R Z7765 u46 46) u64 64) u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4498 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5769 u106 106) u112 112),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u121 Z2123 121),(R (R Z6998 u47 47) u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3095 124),Z7835,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z228,Z4704,Z228,Z228⟩,⟨(R u121 Z1280 121),(R Z6018 u47 47),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2346,(R Z7193 u31 31),Z2346,Z2346⟩,Z3380⟩,⟨⟨(R u91 Z522 91),Z5336,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1592 91),Z6370,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u124 Z2707 124),(R Z7433 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3726⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5564,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u68 Z1859 68),(R Z6686 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2881 u64 64),(R (R Z7649 u47 47) u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4190⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4576 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5792,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R Z2212 u47 47),Z7037,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z339 4),Z5207,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1337 u94 94),Z6114,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7256 u64 64) u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3467⟩,⟨⟨(R u68 Z580 68),Z5388,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1674 1),Z6462,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u117 Z2738 117),(R Z7455 u31 31),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3763⟩,⟨⟨(R u86 Z891 86),Z5586,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1937,(R Z6789 u46 46),Z1937,Z1937⟩,⟨Z2907,(R (R Z7694 u47 47) u94 94),Z2907,Z2907⟩,Z4246⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4622 u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1169,(R Z5822 u112 112),Z1169,Z1169⟩,⟨(R Z2241 u123 123),(R Z7079 u47 47),(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,⟨⟨(R u68 Z377 68),(R Z5257 u102 102),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R u91 Z1392 91) u123 123),Z6202,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2611,Z7294,Z2611,Z2611⟩,Z3550⟩,⟨⟨(R u78 Z631 78),Z5410,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1762 u106 106),(R (R Z6534 u31 31) u94 94),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2755 53),(R Z7482 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3823⟩,⟨⟨(R u91 Z952 91),(R (R Z5680 u102 102) u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u103 Z2014 103),Z6884,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u121 Z2931 121),(R (R Z7747 u64 64) u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4300⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4656 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1224 86),(R Z5852 u112 112),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z7144 u31 31) u64 64),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3323⟩,⟨⟨(R u65 Z428 65),(R Z5294 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1469 u31 31),Z6306,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2670,(R Z7368 u31 31),Z2670,Z2670⟩,Z3620⟩,⟨⟨(R u78 Z696 78),(R Z5545 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1818,(R (R Z6600 u31 31) u64 64),Z1818,Z1818⟩,⟨(R u53 Z2819 53),Z7586,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3874⟩,⟨⟨(R u68 Z1002 68),(R Z5703 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2045,Z6933,Z2045,Z2045⟩,⟨(R u57 Z2956 57),(R (R Z7783 u31 31) u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4402⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4418,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1012 68),(R Z5755 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2055 u39 39),(R Z6942 u46 46),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2979 121),(R (R (R Z7793 u31 31) u46 46) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4672 u112 112),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u57 Z1245 57),Z5864,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2323,(R (R Z7169 u46 46) u64 64),Z2323,Z2323⟩,Z3341⟩,⟨⟨Z456,Z5303,Z456,Z456⟩,⟨Z1485,Z6326,Z1485,Z1485⟩,⟨(R Z2690 u60 60),(R (R Z7394 u46 46) u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3651⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5551,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u4 Z1831 4),(R Z6618 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2836 117),(R Z7611 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4508 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1103 86),(R Z5777 u106 106),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2140,(R Z7007 u31 31),Z2140,Z2140⟩,⟨(R u124 (R Z3100 u123 123) 124),(R (R Z7843 u46 46) u47 47),(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4716,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1302,Z6046,Z1302,Z1302⟩,⟨Z2439,(R Z7199 u47 47),Z2439,Z2439⟩,Z3413⟩,⟨⟨(R u4 Z551 4),(R Z5355 u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1618 32),(R Z6390 u47 47),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2722 53),(R Z7441 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3735⟩,⟨⟨Z833,(R Z5570 u112 112),Z833,Z833⟩,⟨Z1865,(R (R Z6708 u47 47) u64 64),Z1865,Z1865⟩,⟨Z2893,(R Z7666 u64 64),Z2893,Z2893⟩,Z4218⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4587 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1151 u31 31),Z5805,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2220,(R Z7052 u64 64),Z2220,Z2220⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u4 Z347 4),(R Z5228 u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1370 91),(R Z6134 u31 31),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2560,(R (R Z7264 u31 31) u64 64),Z2560,Z2560⟩,Z3493⟩,⟨⟨(R u68 Z589 68),Z5393,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1703 65),Z6486,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2743 117),Z7462,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3782⟩,⟨⟨(R u86 Z903 86),(R (R Z5667 u102 102) u106 106),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1948 u46 46),Z6823,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2914 57),(R (R Z7704 u31 31) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4260⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4634,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1178,Z5830,Z1178,Z1178⟩,⟨Z2253,Z7107,Z2253,Z2253⟩,Z3247⟩,⟨⟨(R u1 Z392 1),(R Z5276 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1418 u27 27) u60 60),Z6242,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2635,(R Z7304 u47 47),Z2635,Z2635⟩,Z3589⟩,⟨⟨Z644,(R Z5523 u102 102),Z644,Z644⟩,⟨Z1779,(R (R Z6558 u47 47) u94 94),Z1779,Z1779⟩,⟨(R u117 Z2780 117),(R (R Z7487 u47 47) u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3830⟩,⟨⟨Z970,(R Z5686 u102 102),Z970,Z970⟩,⟨(R u103 Z2022 103),Z6904,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u121 Z2941 121),(R (R Z7756 u47 47) u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4476 u102 102) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R (R Z5761 u106 106) u112 112),Z1023,Z1023⟩,⟨Z2083,(R Z6970 u64 64),Z2083,Z2083⟩,⟨(R u57 Z3013 57),Z7803,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4688,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1268 121),Z5954,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2330,Z7180,Z2330,Z2330⟩,Z3355⟩,⟨⟨(R u78 Z472 78),Z5312,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1498 u94 94),Z6342,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u124 Z2694 124),(R Z7422 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3677⟩,⟨⟨(R u15 Z710 15),Z5555,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1837 4),(R Z6658 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7640 u47 47),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4512 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1115 86),(R Z5782 u106 106),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z2159 u46 46),(R Z7023 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7851 u46 46) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z295 15),Z4731,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1316,Z6070,Z1316,Z1316⟩,⟨Z2472,(R Z7229 u31 31),Z2472,Z2472⟩,Z3420⟩,⟨⟨(R u4 Z560 4),(R Z5362 u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z6410 u94 94),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u53 Z2728 53),(R Z7447 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3741⟩,⟨⟨Z864,Z5575,Z864,Z864⟩,⟨(R u53 Z1891 53),(R Z6761 u47 47),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2900,(R (R Z7682 u46 46) u47 47),Z2900,Z2900⟩,Z4230⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4596 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1158,Z5812,Z1158,Z1158⟩,⟨Z2228,Z7070,Z2228,Z2228⟩,(R Z3206 u94 94)⟩,⟨⟨(R u68 Z361 68),Z5233,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1378 91),Z6150,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2581,(R Z7280 u47 47),Z2581,Z2581⟩,Z3536⟩,⟨⟨Z599,(R Z5398 u112 112),Z599,Z599⟩,⟨Z1724,(R Z6498 u31 31),Z1724,Z1724⟩,⟨(R u117 Z2748 117),(R Z7467 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3794⟩,⟨⟨Z924,(R Z5672 u102 102),Z924,Z924⟩,⟨(R u103 Z2007 103),(R (R Z6845 u47 47) u94 94),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2920 57),(R (R Z7735 u31 31) u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4642,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1182,Z5837,Z1182,Z1182⟩,⟨(R Z2267 u60 60),Z7122,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u1 Z405 1),Z5284,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z6270,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R Z2660 u123 123),(R Z7340 u47 47),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3595⟩,⟨⟨(R u78 Z682 78),(R Z5527 u102 102),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u103 Z1796 103),(R Z6570 u31 31),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7525 u94 94),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3837⟩,⟨⟨(R u4 Z980 4),(R (R Z5691 u102 102) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2026 103),(R Z6914 u47 47),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7762 u64 64) u94 94),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩,(R Z4376 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4484 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5766 u106 106),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u57 Z2095 57),(R Z6989 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3092 124),(R (R Z7812 u46 46) u47 47),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u65 Z218 65),Z4694,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6006,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2342,Z7189,Z2342,Z2342⟩,Z3373⟩,⟨⟨(R u15 Z500 15),Z5332,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1507,Z6354,Z1507,Z1507⟩,⟨(R u124 Z2701 124),Z7428,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3712⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z5560,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u68 Z1853 68),(R Z6670 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2865,(R Z7644 u94 94),Z2865,Z2865⟩,Z3966⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4564 u106 106) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5789 u112 112),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2198,(R (R Z7033 u46 46) u64 64),Z2198,Z2198⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z328 u79 79),Z5200,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1330,Z6094,Z1330,Z1330⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7248 u31 31) u94 94),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3430⟩,⟨⟨(R u4 Z566 4),(R Z5378 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u32 Z1632 32) u64 64),Z6442,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u53 Z2735 53),(R (R Z7452 u64 64) u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3760⟩,⟨⟨(R Z887 u22 22),Z5580,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u117 Z1914 117),(R Z6783 u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2904,(R (R Z7688 u31 31) u94 94),Z2904,Z2904⟩,Z4238⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4613,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1163,(R Z5818 u112 112),Z1163,Z1163⟩,⟨(R Z2238 u123 123),Z7076,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3211⟩,⟨⟨(R u68 Z371 68),(R Z5250 u102 102),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R u91 Z1389 91) u123 123),Z6170,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2602,(R (R Z7289 u46 46) u64 64),Z2602,Z2602⟩,Z3546⟩,⟨⟨(R u15 Z615 15),Z5406,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1736,(R Z6518 u46 46),Z1736,Z1736⟩,⟨(R u117 Z2752 117),Z7477,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3801⟩,⟨⟨(R Z941 u27 27),(R Z5676 u102 102),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u103 Z2011 103),(R Z6877 u64 64),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u57 Z2927 57),(R (R (R Z7740 u31 31) u64 64) u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4290⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4648,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1205 u22 22),(R Z5846 u112 112),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z7133 u46 46) u94 94),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3317⟩,⟨⟨(R u65 Z422 65),Z5291,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,Z6294,Z1447,Z1447⟩,⟨(R Z2665 u123 123),(R (R Z7361 u64 64) u94 94),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3615⟩,⟨⟨(R u78 Z689 78),(R Z5542 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u103 Z1803 103),(R (R Z6586 u31 31) u46 46),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2808 53),Z7567,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3866⟩,⟨⟨(R u4 Z989 4),(R Z5698 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2030,Z6925,Z2030,Z2030⟩,⟨(R u57 Z2953 57),(R (R (R Z7767 u47 47) u64 64) u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4394 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4500 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),(R (R Z5770 u106 106) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2125 121),(R (R Z7000 u64 64) u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3096 124),(R Z7836 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4706,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1288,(R Z6026 u64 64),Z1288,Z1288⟩,⟨Z2347,Z7194,Z2347,Z2347⟩,Z3382⟩,⟨⟨(R u91 Z529 91),Z5338,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1594,Z6374,Z1594,Z1594⟩,⟨(R u124 Z2709 124),(R Z7435 u31 31),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3727⟩,⟨⟨(R u32 Z777 32),Z5565,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u68 Z1860 68),(R (R Z6690 u46 46) u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2883 u64 64),(R Z7650 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4198⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4582 u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R u86 Z1128 86) u94 94),Z5794,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R Z2215 u47 47),Z7038,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3158⟩,⟨⟨(R u4 Z340 4),(R Z5223 u102 102),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1338,Z6118,Z1338,Z1338⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7259 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3483⟩,⟨⟨(R u68 Z581 68),Z5389,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),Z6470,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2739 117),(R Z7456 u31 31),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3775⟩,⟨⟨(R u86 Z895 86),(R (R Z5663 u102 102) u106 106),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1940,(R Z6790 u47 47),Z1940,Z1940⟩,⟨Z2908,(R Z7695 u94 94),Z2908,Z2908⟩,Z4248⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4624 u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1172,Z5824,Z1172,Z1172⟩,⟨Z2242,Z7080,Z2242,Z2242⟩,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,⟨⟨(R u68 Z378 68),(R Z5269 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R u91 Z1393 91) u123 123),Z6206,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2613,(R Z7298 u31 31),Z2613,Z2613⟩,Z3566⟩,⟨⟨(R u78 Z632 78),Z5413,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6538 u94 94),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u53 Z2756 53),(R (R Z7483 u46 46) u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3826⟩,⟨⟨(R u91 Z954 91),(R Z5681 u102 102),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u103 Z2016 103),Z6885,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u121 Z2932 121),(R (R Z7750 u46 46) u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4305⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4658 u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1233 u96 96),Z5856,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7151 u64 64),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3325⟩,⟨⟨(R u65 Z430 65),(R Z5296 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u31 31),(R Z6310 u94 94),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2672,(R (R Z7369 u31 31) u64 64),Z2672,Z2672⟩,Z3641⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5546 u106 106),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u4 Z1822 4),Z6602,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2821 53),(R (R Z7593 u46 46) u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3875⟩,⟨⟨(R u68 Z1004 68),(R Z5704 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2046,(R Z6936 u94 94),Z2046,Z2046⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7786 u31 31) u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩,Z4404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4419,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1013 68),(R Z5757 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2062 103),(R Z6943 u47 47),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u121 Z2981 121),(R (R (R Z7795 u31 31) u47 47) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z192 1),Z4674,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u57 Z1253 57),Z5865,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2325,(R (R Z7171 u47 47) u64 64),Z2325,Z2325⟩,Z3351⟩,⟨⟨(R Z461 u14 14),Z5305,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1495 u94 94),Z6330,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2691 u60 60),(R Z7395 u47 47),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3671⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5552 u112 112),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u4 Z1833 4),Z6622,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2843 117),(R Z7619 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4509 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1105 86),(R Z5778 u106 106),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2151,(R (R Z7008 u31 31) u64 64),Z2151,Z2151⟩,⟨(R u124 (R Z3101 u123 123) 124),(R (R Z7845 u46 46) u64 64),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4718,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1305,Z6050,Z1305,Z1305⟩,⟨(R u103 Z2441 103),Z7200,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3415⟩,⟨⟨(R u4 Z554 4),(R (R Z5356 u102 102) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1620 32),Z6394,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2724 53),Z7442,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3737⟩,⟨⟨(R u65 Z840 65),(R Z5571 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z6710 u64 64),Z1871,Z1871⟩,⟨Z2894,(R Z7672 u64 64),Z2894,Z2894⟩,Z4224⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4588 u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1153 u31 31),Z5806,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2222,Z7053,Z2222,Z2222⟩,(R Z3183 u46 46)⟩,⟨⟨(R u4 Z351 4),Z5229,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1372 91),Z6138,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2572,(R Z7268 u46 46),Z2572,Z2572⟩,Z3498⟩,⟨⟨(R u68 Z590 68),Z5395,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1706,(R Z6490 u64 64),Z1706,Z1706⟩,⟨(R u117 Z2744 117),(R Z7464 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3786⟩,⟨⟨(R u86 Z908 86),(R (R Z5668 u102 102) u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1949 u46 46),(R Z6828 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2916 57),(R Z7719 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4265 u102 102)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4635,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1179,Z5831,Z1179,Z1179⟩,⟨Z2255,(R Z7108 u94 94),Z2255,Z2255⟩,(R Z3258 u123 123)⟩,⟨⟨(R u1 Z396 1),Z5277,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1422 91),Z6246,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2639,Z7305,Z2639,Z2639⟩,Z3591⟩,⟨⟨(R Z651 u79 79),(R Z5524 u102 102),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1787 u39 39),(R Z6562 u94 94),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2781 117),(R Z7488 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3832⟩,⟨⟨(R u4 Z973 4),(R (R Z5687 u102 102) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2023 103),(R Z6908 u31 31),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u121 Z2942 121),(R (R Z7758 u64 64) u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4477 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),(R Z5762 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2086 57),(R Z6973 u31 31),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 Z3089 124),Z7806,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u65 Z212 65),Z4690,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1270 121),Z5970,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2334,Z7181,Z2334,Z2334⟩,Z3357⟩,⟨⟨(R u78 Z478 78),(R Z5328 u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1499,(R Z6346 u64 64),Z1499,Z1499⟩,⟨(R u124 Z2697 124),Z7423,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3691⟩,⟨⟨(R u15 Z716 15),Z5557,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1838 4),(R Z6660 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2847 117),Z7641,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4558 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1118 86),(R Z5784 u106 106),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2161 u46 46),(R Z7026 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7852 u47 47) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z304 u39 39),Z4732,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1317,Z6074,Z1317,Z1317⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7235 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3422⟩,⟨⟨(R u4 Z561 4),(R Z5374 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z6418,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u53 Z2729 53),(R (R Z7449 u46 46) u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3756⟩,⟨⟨Z873,Z5576,Z873,Z873⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6770 u31 31),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2901,(R (R Z7684 u46 46) u64 64),Z2901,Z2901⟩,Z4234⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4602,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1160,Z5813,Z1160,Z1160⟩,⟨Z2230,Z7071,Z2230,Z2230⟩,(R Z3207 u94 94)⟩,⟨⟨(R u68 Z365 68),Z5234,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1379 91),(R Z6154 u46 46),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2582,(R Z7282 u64 64),Z2582,Z2582⟩,Z3538⟩,⟨⟨(R u15 Z611 15),(R Z5399 u112 112),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1726,Z6502,Z1726,Z1726⟩,⟨(R u117 Z2749 117),(R Z7470 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3795⟩,⟨⟨Z930,(R (R Z5673 u102 102) u112 112),Z930,Z930⟩,⟨(R u103 Z2008 103),(R (R Z6847 u64 64) u94 94),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z2921 57),(R (R Z7736 u31 31) u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4276 u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4643,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1187 32),(R Z5841 u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2268 u60 60),Z7123,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u65 Z415 65),(R Z5285 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z6274,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R Z2661 u123 123),(R Z7342 u64 64),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3596⟩,⟨⟨(R u78 Z683 78),(R Z5528 u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u103 Z1797 103),(R Z6578 u31 31),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7530 u64 64) u94 94),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3841⟩,⟨⟨(R u4 Z984 4),(R (R Z5692 u102 102) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2027 103),(R Z6916 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2946,(R (R (R Z7763 u46 46) u47 47) u94 94),Z2946,Z2946⟩,(R Z4382 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4488 u102 102) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5767 u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u57 Z2100 57),(R (R Z6992 u31 31) u94 94),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 Z3093 124),(R (R Z7814 u46 46) u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u65 Z219 65),Z4696,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6010,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2344,Z7190,Z2344,Z2344⟩,Z3375⟩,⟨⟨(R u15 Z506 15),(R Z5333 u112 112),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u32 Z1513 32),Z6358,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u124 Z2703 124),(R Z7430 u46 46),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3713⟩,⟨⟨Z758,Z5561,Z758,Z758⟩,⟨(R u68 Z1854 68),(R Z6674 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2878,(R Z7646 u94 94),Z2878,Z2878⟩,Z3970⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4572 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1125 86),Z5790,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2199,(R Z7034 u47 47),Z2199,Z2199⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z334,(R Z5201 u112 112),Z334,Z334⟩,⟨(R Z1335 u94 94),(R Z6098 u64 64),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7253 u46 46) u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3460⟩,⟨⟨(R u68 Z574 68),(R Z5380 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1659,Z6450,Z1659,Z1659⟩,⟨(R u53 Z2736 53),(R Z7453 u31 31),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3761⟩,⟨⟨(R Z889 u22 22),Z5582,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u117 Z1917 117),(R Z6784 u31 31),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2905,(R Z7691 u94 94),Z2905,Z2905⟩,Z4239⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4616,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1164,(R Z5819 u112 112),Z1164,Z1164⟩,⟨(R Z2239 u123 123),Z7077,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u68 Z372 68),(R Z5254 u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R u91 Z1390 91) u123 123),Z6174,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2607,(R Z7290 u47 47),Z2607,Z2607⟩,Z3547⟩,⟨⟨Z618,Z5407,Z618,Z618⟩,⟨Z1738,Z6526,Z1738,Z1738⟩,⟨Z2753,(R Z7478 u64 64),Z2753,Z2753⟩,Z3803⟩,⟨⟨(R Z942 u27 27),(R Z5678 u102 102),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u103 Z2012 103),(R (R Z6880 u46 46) u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u57 Z2928 57),(R (R Z7744 u46 46) u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4292⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4650 u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1212 86),(R Z5848 u112 112),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2295,(R (R Z7134 u47 47) u94 94),Z2295,Z2295⟩,Z3319⟩,⟨⟨(R u65 Z424 65),(R Z5292 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1453,Z6298,Z1453,Z1453⟩,⟨Z2666,(R Z7364 u31 31),Z2666,Z2666⟩,Z3617⟩,⟨⟨(R u78 Z691 78),(R Z5543 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u103 Z1808 103),(R (R Z6590 u31 31) u47 47),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2810 53),Z7576,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3868⟩,⟨⟨(R u4 Z990 4),(R Z5700 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2041,(R Z6929 u47 47),Z2041,Z2041⟩,⟨(R u57 Z2954 57),(R (R Z7768 u64 64) u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4396 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4505 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1065 117),(R (R Z5772 u106 106) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2126 121),(R Z7003 u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 Z3097 124),(R (R Z7837 u46 46) u47 47),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z250 u14 14),Z4708,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1296,Z6034,Z1296,Z1296⟩,⟨(R u78 Z2384 78),Z7195,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3384⟩,⟨⟨(R u91 Z535 91),Z5339,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1597 91),Z6378,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u124 Z2710 124),Z7438,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3729⟩,⟨⟨(R u32 Z778 32),(R Z5566 u112 112),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u68 Z1862 68),(R Z6694 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2884 u64 64),(R (R Z7651 u64 64) u94 94),(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R Z4206 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4584 u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1129,Z5795,Z1129,Z1129⟩,⟨Z2216,Z7042,Z2216,Z2216⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u4 Z341 4),(R Z5225 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1339 u94 94),Z6122,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7261 u31 31) u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3488⟩,⟨⟨(R u68 Z583 68),(R Z5390 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1692 65),Z6474,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2740 117),(R (R Z7457 u31 31) u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3776⟩,⟨⟨(R u86 Z897 86),(R (R Z5664 u102 102) u106 106),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1943,(R Z6805 u64 64),Z1943,Z1943⟩,⟨Z2909,(R (R Z7696 u64 64) u94 94),Z2909,Z2909⟩,Z4250⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4628,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1173,Z5826,Z1173,Z1173⟩,⟨Z2243,(R Z7081 u64 64),Z2243,Z2243⟩,(R (R Z3237 u31 31) u47 47)⟩,⟨⟨(R u68 Z379 68),(R (R Z5270 u106 106) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1394,(R Z6218 u46 46),Z1394,Z1394⟩,⟨Z2618,Z7299,Z2618,Z2618⟩,Z3581⟩,⟨⟨(R u78 Z633 78),Z5414,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z6546 u94 94),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u53 Z2758 53),(R Z7484 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3827⟩,⟨⟨(R u91 Z958 91),(R Z5682 u102 102),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u103 Z2018 103),Z6886,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u121 Z2933 121),(R (R Z7753 u64 64) u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4306⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4660 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1235,Z5858,Z1235,Z1235⟩,⟨(R Z2320 u46 46),(R Z7159 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3331⟩,⟨⟨(R u65 Z431 65),(R Z5297 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1471 u31 31),(R Z6314 u31 31),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2673,(R Z7373 u46 46),Z2673,Z2673⟩,Z3644⟩,⟨⟨(R u78 Z700 78),(R Z5547 u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u4 Z1825 4),Z6606,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2833 117),(R Z7595 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3876⟩,⟨⟨(R u68 Z1006 68),(R Z5707 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2047,(R Z6937 u31 31),Z2047,Z2047⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7787 u31 31) u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩,Z4414⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27094 ok27094)
