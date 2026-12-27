import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s28784 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117658348462166) (lf 90119) (lf 90119)) (node (lf 11745452171) (lf 963872580610506796) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300615) (lf 1022431474957811738) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852433461) (lf 1153018272636338212) (lf 7852433461) (lf 7852433461))) (node (node (lf 10403045515) (lf 1026938371710943318) (lf 10403045515) (lf 10403045515)) (node (lf 103916265447603) (lf 9371864819434403758126) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748167) (lf 1022425980218163268) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178761) (lf 140750240546878) (lf 3178761) (lf 3178761))) (node (node (lf 46731190542357) (lf 98962489376796) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570745373) (lf 7822347331036307374138) (lf 68723570745373) (lf 68723570745373)) (node (lf 107598678076773038304280612) (lf 1153012773601722382) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3506497)) (node (node (lf 855771900802154638) (lf 126454441230380) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 127008023044291) (lf 8486466160781729382484) (lf 127008023044291) (lf 127008023044291)) (node (lf 892973) (lf 846764701211131930) (lf 892973) (lf 892973)) (lf 3482023))) (node (node (node (lf 1597587) (lf 112159112134700) (lf 1597587) (lf 1597587)) (node (lf 34637770743823) (lf 954876376337989676) (lf 34637770743823) (lf 34637770743823)) (node (lf 6510223439) (lf 124809066578008) (lf 6510223439) (lf 6510223439)) (node (lf 1024123) (lf 1044936279760633894) (lf 1024123) (lf 1024123))) (node (node (lf 1171471) (lf 1144039658738401380) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424645268) (lf 1144009971320176686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288983) (lf 124809066037336) (lf 6510288983) (lf 6510288983)) (node (lf 3227925) (lf 7969930291925018607676) (lf 3227925) (lf 3227925))) (node (node (lf 711652314142883974) (lf 954875276826345500) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8523341871) (lf 102261024571450) (lf 8523341871) (lf 8523341871)) (node (lf 135805324288167) (lf 828747003763834900) (lf 135805324288167) (lf 135805324288167)) (lf 3440973)) (node (node (lf 1351717) (lf 1135009371282964538) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 9372081014206750490710) (lf 7047159881) (lf 7047159881)) (node (lf 7449927759) (lf 8560181047596826542106) (lf 7449927759) (lf 7449927759)) (lf 3187075))) (node (node (node (lf 1237127) (lf 1135002772535476270) (lf 1237127) (lf 1237127)) (node (lf 8781442908838841073806) (lf 6443188268) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839151171) (lf 846773493613166640) (lf 5839151171) (lf 5839151171)) (node (lf 17249050813) (lf 7305757426680649449520) (lf 17249050813) (lf 17249050813))) (node (node (lf 3288473615) (lf 139648580960284) (lf 3288473615) (lf 3288473615)) (node (lf 94905178124558541550600218) (lf 7896125296833490157620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980287693) (lf 846764700271607820) (lf 16980287693) (lf 16980287693)) (node (lf 3326245) (lf 8560226107782356140102) (lf 3326245) (lf 3326245))) (node (node (lf 14563942553) (lf 1026937269984591900) (lf 14563942553) (lf 14563942553)) (node (lf 4765294659) (lf 9298113888429124780108) (lf 4765294659) (lf 4765294659)) (node (lf 1049465172316979368) (lf 846777894948012052) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3227993)) (node (node (lf 88859811084653856798556166) (lf 10603987034) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893214411) (lf 1022413881831981068) (lf 13893214411) (lf 13893214411)) (node (lf 1657384043480219696) (lf 96767761432624) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 10604290076))) (node (node (node (lf 1646725) (lf 963883578881130574) (lf 1646725) (lf 1646725)) (node (lf 11879645328) (lf 9297969756748374245422) (lf 11879645328) (lf 11879645328)) (node (lf 119311307530437) (lf 118759604641880) (lf 119311307530437) (lf 119311307530437)) (node (lf 1148555360443678910) (lf 972874282844225584) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1204243) (lf 918829986595848220) (lf 1204243) (lf 1204243)) (node (lf 4094124085) (lf 1135006070466101300) (lf 4094124085) (lf 4094124085)) (node (lf 1585320401457315920) (lf 1153024868095590412) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522869)) (node (node (lf 33537051025429) (lf 138546787385372) (lf 33537051025429) (lf 33537051025429)) (node (lf 125908377247941) (lf 9371900865823608832078) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056429) (lf 140748227002390) (lf 2056429) (lf 2056429)) (lf 3539297)) (node (node (lf 12416524455) (lf 95663954444332) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323589) (lf 124806918995988) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056419) (lf 972881983854805054) (lf 2056419) (lf 2056419)) (lf 125351036682247)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10604290144) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 1035930175722176556) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967695) (lf 1044959918455324698) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443547861) (lf 1044936279626416164) (lf 16443547861) (lf 16443547861))) (node (node (lf 13624369291) (lf 8926265434) (lf 13624369291) (lf 13624369291)) (node (lf 103915996995733) (lf 9298086850338686091310) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415255) (lf 140754334285892) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326217) (lf 118759604600920) (lf 3326217) (lf 3326217))) (node (node (lf 83418980840614172431630340) (lf 1144013269854748700) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16912982202) (lf 8486430117691059191866) (lf 16912982202) (lf 16912982202)) (node (lf 128108474179749) (lf 1153018271159943182) (lf 128108474179749) (lf 128108474179749)) (lf 3178821)) (node (node (lf 10805821592) (lf 927837191353778222) (lf 10805821592) (lf 10805821592)) (node (lf 8486466154191170060422) (lf 1135023662652145748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501005) (lf 87971265757210) (lf 8389501005) (lf 8389501005)) (lf 3391859))) (node (node (node (lf 172037) (lf 9060483116) (lf 172037) (lf 172037)) (node (lf 91277957943850287122169870) (lf 1026933971449659436) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553310987325458780586000) (lf 17181925536) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2072827) (lf 8560145025396877279270) (lf 2072827) (lf 2072827))) (node (node (lf 9961593105863934074886) (lf 95668115193884) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 4228177943) (lf 8486529190285791756334) (lf 4228177943) (lf 4228177943)) (node (lf 119311441764505) (lf 127558583386206) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162391) (lf 1153040264479834172) (lf 3162391) (lf 3162391))) (node (node (lf 1253401) (lf 1144026463994478620) (lf 1253401) (lf 1253401)) (node (lf 140200551768223) (lf 1135009369001033786) (lf 140200551768223) (lf 140200551768223)) (node (lf 9076870068535266394278) (lf 855771900063236116) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457359)) (node (node (lf 88255274378863047984037892) (lf 963882481047224396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012103) (lf 1144039658134208602) (lf 15638012103) (lf 15638012103)) (node (lf 7449731119) (lf 140747823890458) (lf 7449731119) (lf 7449731119)) (lf 3416479))) (node (node (node (lf 204805) (lf 1144013270325116980) (lf 204805) (lf 204805)) (node (lf 1450033) (lf 139646433181740) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 1022425978875985968) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884832075870) (lf 8560136023695180660784) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 5436219409) (lf 112155286667292) (lf 5436219409) (lf 5436219409)) (node (lf 105016045559979) (lf 7896134304032744914996) (lf 105016045559979) (lf 105016045559979)) (node (lf 16913170636) (lf 1044923083876270092) (lf 16913170636) (lf 16913170636)) (node (lf 3375405) (lf 140750776680518) (lf 3375405) (lf 3375405))) (node (node (lf 50031738707987) (lf 117654187327516) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161600707) (lf 8486466156383682871372) (lf 14161600707) (lf 14161600707)) (node (lf 893027) (lf 140749837598740) (lf 893027) (lf 893027)) (lf 3391835)) (node (node (lf 1035920284480454790) (lf 138549069316192) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893197963) (lf 1022431474018287628) (lf 13893197963) (lf 13893197963)) (node (lf 811091) (lf 107764488863812) (lf 811091) (lf 811091)) (lf 95666571690012))) (node (node (node (lf 1384601) (lf 113258623926350) (lf 1384601) (lf 1384601)) (node (lf 483379) (lf 7822257252446690033710) (lf 483379) (lf 483379)) (node (lf 14564368533) (lf 855787289937690684) (lf 14564368533) (lf 14564368533)) (node (lf 17249059068) (lf 1153049059767681072) (lf 17249059068) (lf 17249059068))) (node (node (lf 10134659219) (lf 95663551791132) (lf 10134659219) (lf 10134659219)) (node (lf 33539064438813) (lf 1144013269855109172) (lf 33539064438813) (lf 33539064438813)) (node (lf 193520556769360) (lf 1153035863212032012) (lf 193520556769360) (lf 193520556769360)) (lf 3473719)) (node (node (lf 88521357615247) (lf 1135033558256893980) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412670172895966150788) (lf 8486466157483194499150) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2056431) (lf 846777895082229782) (lf 2056431) (lf 2056431)) (lf 3359079)) (node (node (lf 15637749925) (lf 1144009971319816236) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323533) (lf 1022435872601735188) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 108862389338182) (lf 1859763) (lf 1859763)) (lf 139646432673797)))) (node (node (node (node (lf 1597573) (lf 138549069389948) (lf 1597573) (lf 1597573)) (node (lf 33538124849165) (lf 954875276826345516) (lf 33538124849165) (lf 33538124849165)) (node (lf 936862535504150670) (lf 15235219616) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114783959) (lf 1153029267752779812) (lf 17114783959) (lf 17114783959))) (node (node (lf 42334217805837) (lf 125353251864672) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973625493) (lf 9371900848231422787630) (lf 101716973625493) (lf 101716973625493)) (node (lf 972895731106496662) (lf 1044959921408114758) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3260685) (lf 140753059119208) (lf 3260685) (lf 3260685))) (node (node (lf 954846693886673028) (lf 963872580610506780) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228341807) (lf 954865382027067450) (lf 4228341807) (lf 4228341807)) (node (lf 9003074083391570215076) (lf 1153025967741452302) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293509)) (node (node (lf 2617548835) (lf 98966650486836) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 1135023662652194900) (lf 5436416071) (lf 5436416071)) (node (lf 15906676941) (lf 792718203121172506) (lf 15906676941) (lf 15906676941)) (lf 3252619))) (node (node (node (lf 1220741) (lf 810743599364210734) (lf 1220741) (lf 1220741)) (node (lf 105015240155303) (lf 116554273030188) (lf 105015240155303) (lf 105015240155303)) (node (lf 941365585509941392) (lf 1022420480512458788) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1711436586065756268) (lf 891813893100847152) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 113810124955787) (lf 113260301500444) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416614568) (lf 7896044232040197341236) (lf 12416614568) (lf 12416614568)) (node (lf 977398781112287384) (lf 140753059471464) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3326231) (lf 936853182406590526) (lf 3326231) (lf 3326231))) (node (node (lf 10268893333) (lf 113256140750876) (lf 10268893333) (lf 10268893333)) (node (lf 139650795946142) (lf 9371981919621785370682) (lf 139650795946142) (lf 139650795946142)) (node (lf 7047274597) (lf 1044923084413141012) (lf 7047274597) (lf 7047274597)) (lf 3375445)) (node (node (lf 810740302977712260) (lf 1135020366399242318) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14564335817) (lf 1144039658134208608) (lf 14564335817) (lf 14564335817)) (node (lf 17114718415) (lf 101166211137574) (lf 17114718415) (lf 17114718415)) (lf 3539325))) (node (node (node (lf 79791760605869320014184452) (lf 1135009369605242938) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 401453) (lf 139646433230892) (lf 401453) (lf 401453)) (node (lf 1744981) (lf 140752723509296) (lf 1744981) (lf 1744981)) (node (lf 14093884496544365527102) (lf 855780692532379696) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14026940559) (lf 6040158236) (lf 14026940559) (lf 14026940559)) (node (lf 105015911276699) (lf 954862083089530932) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690001999) (lf 7010555458514021908492) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522861) (lf 140751447769168) (lf 3522861) (lf 3522861))) (node (node (lf 102815008776339) (lf 1144031961552699420) (lf 102815008776339) (lf 102815008776339)) (node (lf 97926090784102505085681668) (lf 1144026463994593356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909387) (lf 936830092662407188) (lf 909387) (lf 909387)) (lf 3539291)) (node (node (lf 2751782949) (lf 1144052854421438588) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 140752723214348) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 127555698163816) (lf 2023669) (lf 2023669)) (lf 102263641554972))) (node (node (node (lf 1138699) (lf 1135020364855738446) (lf 1138699) (lf 1138699)) (node (lf 12550824099) (lf 8412553062806469427246) (lf 12550824099) (lf 12550824099)) (node (lf 16443416725) (lf 936852083230507068) (lf 16443416725) (lf 16443416725)) (node (lf 3195139) (lf 972880885953790012) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 1135002771930857500) (lf 10403111059) (lf 10403111059)) (node (lf 4094074909) (lf 9371981916323250487348) (lf 4094074909) (lf 4094074909)) (node (lf 811043) (lf 675618015739559950) (lf 811043) (lf 811043)) (lf 3473723)) (node (node (lf 105014166282383) (lf 102265185058860) (lf 105014166282383) (lf 105014166282383)) (node (lf 98530627489893313900199942) (lf 1035941170838716494) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859755) (lf 891795195900248086) (lf 1859755) (lf 1859755)) (lf 3359083)) (node (node (lf 1400875) (lf 98962086723628) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 846759199962005526) (lf 1695823) (lf 1695823)) (node (lf 1024117) (lf 140751448309840) (lf 1024117) (lf 1024117)) (lf 95668115922990)))) (node (node (node (node (lf 1204363) (lf 95666437472300) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 1026932871938015276) (lf 1433647) (lf 1433647)) (node (lf 1071970524325265550) (lf 124807724400708) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 25233883240) (lf 7674638259462424887334) (lf 25233883240) (lf 25233883240))) (node (node (lf 79174300680324) (lf 139647037456480) (lf 79174300680324) (lf 79174300680324)) (node (lf 9002857885867424759972) (lf 9298122879135705120814) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108003719927611542) (lf 138002668699728) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260687) (lf 1153025970828460092) (lf 3260687) (lf 3260687))) (node (node (lf 10256777027746147745798) (lf 1035930175722176540) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8523341871) (lf 963872581281824826) (lf 8523341871) (lf 8523341871)) (node (lf 13208364209916567371814) (lf 972855591146553358) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3227975)) (node (node (lf 11476983971) (lf 963872585442574394) (lf 11476983971) (lf 11476983971)) (node (lf 5973286981) (lf 1144031961552732246) (lf 5973286981) (lf 5973286981)) (node (lf 1040495) (lf 140749837647898) (lf 1040495) (lf 1040495)) (lf 3449251))) (node (node (node (lf 188423) (lf 95666437832750) (lf 188423) (lf 188423)) (node (lf 131403519221903) (lf 117653784674348) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 846767996055027750) (lf 1728595) (lf 1728595)) (node (lf 14020088513050675347516) (lf 1044936280431722544) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7600770206283894702214) (lf 10603986972) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716906541208) (lf 9297996781644673400884) (lf 101716906541208) (lf 101716906541208)) (node (lf 12765696389844703002650) (lf 720660612170072076) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178789) (lf 1153035866970128452) (lf 3178789) (lf 3178789))) (node (node (lf 10805780629) (lf 1144027563506122780) (lf 10805780629) (lf 10805780629)) (node (lf 175926021685296) (lf 9371873843126332932172) (lf 175926021685296) (lf 175926021685296)) (node (lf 128108608659625) (lf 828759098391920660) (lf 128108608659625) (lf 128108608659625)) (lf 3539285)) (node (node (lf 1026919682362613892) (lf 1144030864188883028) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5302231115) (lf 9371981942711529554020) (lf 5302231115) (lf 5302231115)) (node (lf 1657385143260479568) (lf 846773497706807344) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3441023))) (node (node (node (lf 1646727) (lf 112159112298572) (lf 1646727) (lf 1646727)) (node (lf 11879694504) (lf 6862999539014284247086) (lf 11879694504) (lf 11879694504)) (node (lf 12544308436063486623812) (lf 124807187726396) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1153061709118619886) (lf 1153030368069730352) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 11879587985) (lf 138546786959388) (lf 11879587985) (lf 11879587985)) (node (lf 9224227824150619963546) (lf 963869282746941492) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451415) (lf 855785093665898508) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375413) (lf 140753058463838) (lf 3375413) (lf 3375413))) (node (node (lf 102265185853578) (lf 138546787336220) (lf 102265185853578) (lf 102265185853578)) (node (lf 117111747289283) (lf 1144026463994642508) (lf 117111747289283) (lf 117111747289283)) (node (lf 614443) (lf 1153049057888632852) (lf 614443) (lf 614443)) (lf 3440993)) (node (node (lf 7046766629) (lf 927837185984806956) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 846754801915494414) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056439) (lf 972880884343177276) (lf 2056439) (lf 2056439)) (lf 8926265372))) (node (node (node (lf 9597722763) (lf 1135023663256404052) (lf 9597722763) (lf 9597722763)) (node (lf 33538661720085) (lf 7600977388355065577518) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775720983) (lf 1044938474623098940) (lf 52232775720983) (lf 52232775720983)) (node (lf 3416479) (lf 936853188446388286) (lf 3416479) (lf 3416479))) (node (node (lf 14161240211) (lf 927840484519739420) (lf 14161240211) (lf 14161240211)) (node (lf 8389107741) (lf 7896125300132025040954) (lf 8389107741) (lf 8389107741)) (node (lf 1859747) (lf 87970460450830) (lf 1859747) (lf 1859747)) (lf 3375425)) (node (node (lf 7010483411371519295630) (lf 117658348077100) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 98531217821735768159698950) (lf 1135020364117311566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 140747555454998) (lf 1941613) (lf 1941613)) (lf 3375473)) (node (node (lf 3959808043) (lf 1144013269854748716) (lf 3959808043) (lf 3959808043)) (node (lf 52232104501263) (lf 124804636852246) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389566565) (lf 140753058922600) (lf 8389566565) (lf 8389566565)) (lf 112160790323276))))) (node (node (node (node (node (lf 548871) (lf 117658348478550) (lf 548871) (lf 548871)) (node (lf 12550758563) (lf 102260621656108) (lf 12550758563) (lf 12550758563)) (node (lf 114912858300559) (lf 1130517866014703642) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980549861) (lf 846777896021753892) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476787339) (lf 1035945571099918422) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740197) (lf 7896134300734210031662) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 1022431477776384068) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211529) (lf 140750643200068) (lf 3211529) (lf 3211529))) (node (node (lf 46732801187861) (lf 1026919677798285340) (lf 46732801187861) (lf 46732801187861)) (node (lf 139100906021045) (lf 7896134307331279798330) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307766132901) (lf 6936768483318561112078) (lf 130307766132901) (lf 130307766132901)) (lf 3522881)) (node (node (lf 855771350710796430) (lf 138549069316140) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127008023109831) (lf 9371909876321398472788) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501029) (lf 855771900465889306) (lf 8389501029) (lf 8389501029)) (lf 3506545))) (node (node (node (lf 1597603) (lf 113258757996588) (lf 1597603) (lf 1597603)) (node (lf 34637770711055) (lf 963883575726948396) (lf 34637770711055) (lf 34637770711055)) (node (lf 6510223437) (lf 15235022942) (lf 6510223437) (lf 6510223437)) (node (lf 1040507) (lf 140749837746214) (lf 1040507) (lf 1040507))) (node (node (lf 9961448974183116652550) (lf 1135033558861054054) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4228276263) (lf 1035923578652721198) (lf 4228276263) (lf 4228276263)) (node (lf 6510288981) (lf 1044959922616074328) (lf 6510288981) (lf 6510288981)) (node (lf 3277077) (lf 936852082894962748) (lf 3277077) (lf 3277077))) (node (node (lf 7895918115861830975622) (lf 963882476215304220) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911243935) (lf 1035930175722438714) (lf 105015911243935) (lf 105015911243935)) (node (lf 128108608413863) (lf 792721505279934484) (lf 128108608413863) (lf 128108608413863)) (lf 3457357)) (node (node (lf 55528357437477) (lf 1144016570537721914) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490512069) (lf 126450683084890) (lf 13490512069) (lf 13490512069)) (node (lf 7449927727) (lf 936833391197290522) (lf 7449927727) (lf 7449927727)) (lf 3219847))) (node (node (node (lf 1368199) (lf 1144009971790233646) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715651726) (lf 125351037190188) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107586627) (lf 1022420481317765168) (lf 6107586627) (lf 6107586627)) (node (lf 16980484285) (lf 7674692308155511570480) (lf 16980484285) (lf 16980484285))) (node (node (lf 5435957263) (lf 95660598984732) (lf 5435957263) (lf 5435957263)) (node (lf 94905178115550791936065562) (lf 918833286070501428) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1736908) (lf 936836692819181580) (lf 1736908) (lf 1736908)) (node (lf 3227943) (lf 1153035867104346182) (lf 3227943) (lf 3227943))) (node (node (lf 14564139161) (lf 1035944469373550620) (lf 14564139161) (lf 14564139161)) (node (lf 97322144410151951708749891) (lf 9371900864724097204300) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 128108541313192) (lf 855785094202769428) (lf 128108541313192) (lf 128108541313192)) (lf 3277145)) (node (node (lf 127005338427555) (lf 138549069316186) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980291) (lf 846753702403866636) (lf 13758980291) (lf 13758980291)) (node (lf 958563) (lf 140749300826160) (lf 958563) (lf 958563)) (lf 10604306460))) (node (node (node (lf 1253521) (lf 963883579015348302) (lf 1253521) (lf 1253521)) (node (lf 1466419) (lf 9371756733043346669614) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 127558584041576) (lf 14295916693) (lf 14295916693)) (node (lf 17249059068) (lf 8560262124484747264048) (lf 17249059068) (lf 17249059068))) (node (node (lf 1543675923) (lf 927837185984806940) (lf 1543675923) (lf 1543675923)) (node (lf 4094124077) (lf 1144013269855060020) (lf 4094124077) (lf 4094124077)) (node (lf 193520556818520) (lf 7674701295563557027852) (lf 193520556818520) (lf 193520556818520)) (lf 3359031)) (node (node (lf 33537051025421) (lf 139646433230876) (lf 33537051025421) (lf 33537051025421)) (node (lf 7822338331541218279556) (lf 963883575995449422) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941707) (lf 828759098526138390) (lf 1941707) (lf 1941707)) (lf 3391845)) (node (node (lf 15637749927) (lf 1026916379263352876) (lf 15637749927) (lf 15637749927)) (node (lf 114912724033677) (lf 846758100450377748) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056403) (lf 140750240350270) (lf 2056403) (lf 2056403)) (lf 126452763508764)))) (node (node (node (node (lf 1138821) (lf 125354929856612) (lf 1138821) (lf 1138821)) (node (lf 33538393350181) (lf 1135009369000722476) (lf 33538393350181) (lf 33538393350181)) (node (lf 113813078204559) (lf 124805576917028) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443547829) (lf 140749837729828) (lf 16443547829) (lf 16443547829))) (node (node (lf 7453250302387237781643) (lf 125353251864666) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99517816152213) (lf 7896161322331974303790) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 1022431477910601798) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 1044953873154637912) (lf 3178765) (lf 3178765))) (node (node (lf 117110136283283) (lf 918836583665713180) (lf 117110136283283) (lf 117110136283283)) (node (lf 16912982196) (lf 9298086856935755857978) (lf 16912982196) (lf 16912982196)) (node (lf 9003074085041039229124) (lf 140749837549582) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195205)) (node (node (lf 10805821584) (lf 95668115603502) (lf 10805821584) (lf 10805821584)) (node (lf 8486466157489772093574) (lf 1144030862041104468) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389500973) (lf 140748227035162) (lf 8389500973) (lf 8389500973)) (lf 3424627))) (node (node (node (lf 303109) (lf 125353251864620) (lf 303109) (lf 303109)) (node (lf 91277957943850287122137102) (lf 1035941170838618156) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858317001) (lf 1022413883442593828) (lf 114912858317001) (lf 114912858317001)) (node (lf 2089211) (lf 1153025969352065062) (lf 2089211) (lf 2089211))) (node (node (lf 96217938927759) (lf 98966650126364) (lf 96217938927759) (lf 96217938927759)) (node (lf 170428463464486) (lf 7527109350565335220276) (lf 170428463464486) (lf 170428463464486)) (node (lf 119311374647496) (lf 17180680286) (lf 119311374647496) (lf 119311374647496)) (node (lf 3211543) (lf 140750105591868) (lf 3211543) (lf 3211543))) (node (node (lf 1677910037) (lf 954876376337989660) (lf 1677910037) (lf 1677910037)) (node (lf 105015844126878) (lf 1144016568389992506) (lf 105015844126878) (lf 105015844126878)) (node (lf 9076843046387410583718) (lf 936836693356052500) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178833)) (node (node (lf 88255274414891845003001860) (lf 112160790020172) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399365) (lf 1144052852273938522) (lf 14027399365) (lf 14027399365)) (node (lf 17114718439) (lf 1153049058291286042) (lf 17114718439) (lf 17114718439)) (lf 3441021))) (node (node (node (lf 204817) (lf 927843786880041018) (lf 204817) (lf 204817)) (node (lf 3288719405) (lf 125351037239340) (lf 3288719405) (lf 3288719405)) (node (lf 14295916691) (lf 96763667791920) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884832075838) (lf 1153024870511509552) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 9731956877) (lf 113254932512796) (lf 9731956877) (lf 9731956877)) (node (lf 105016045559963) (lf 927840485727911988) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034775) (lf 140748226920460) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391789) (lf 1153049061244076102) (lf 3391789) (lf 3391789))) (node (node (lf 50031738707979) (lf 1026938369496236060) (lf 50031738707979) (lf 50031738707979)) (node (lf 14161633475) (lf 9298122895628379537484) (lf 14161633475) (lf 14161633475)) (node (lf 893003) (lf 1153024868632461332) (lf 893003) (lf 893003)) (lf 3440987)) (node (node (lf 1035923583082487942) (lf 139648580960352) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 927853687049044106) (lf 1022435872064864268) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 114361558630480) (lf 811059) (lf 811059)) (lf 98964972404764))) (node (node (node (lf 1646745) (lf 1026933973664432206) (lf 1646745) (lf 1646745)) (node (lf 12550840499) (lf 7896044228741662457902) (lf 12550840499) (lf 12550840499)) (node (lf 134704738771141) (lf 882808887701962812) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105598) (lf 855787295641944124) (lf 2105598) (lf 2105598))) (node (node (lf 10403094675) (lf 95663954444316) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860077) (lf 8486529193584326639668) (lf 68723570860077) (lf 68723570860077)) (node (lf 827491) (lf 972854491634925580) (lf 827491) (lf 827491)) (lf 3359035)) (node (node (lf 105014166282395) (lf 1144040757645852700) (lf 105014166282395) (lf 105014166282395)) (node (lf 1630279) (lf 9298122896727891165262) (lf 1630279) (lf 1630279)) (node (lf 1958091) (lf 936849887629803542) (lf 1958091) (lf 1958091)) (lf 3408231)) (node (node (lf 12416589993) (lf 837768490630152236) (lf 12416589993) (lf 12416589993)) (node (lf 13758931085) (lf 124804502634516) (lf 13758931085) (lf 13758931085)) (node (lf 1728691) (lf 140750777221190) (lf 1728691) (lf 1728691)) (lf 139646903238684)))) (node (node (node (node (lf 1138823) (lf 138549069406332) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 963882476215304236) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781587041621250719886) (lf 103364831240252) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16577781975) (lf 1153035864822644772) (lf 16577781975) (lf 16577781975))) (node (node (lf 80999653353768227677749252) (lf 126452763508832) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134702591025317) (lf 963865983809404974) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108004270019068054) (lf 140754334302278) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3162383) (lf 7231979464182001549372) (lf 3162383) (lf 3162383))) (node (node (lf 954862087049461892) (lf 102260621656092) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523341883) (lf 8486457139288823463994) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 1153030365788028942) (lf 1892455) (lf 1892455)) (lf 3342661)) (node (node (lf 11208532131) (lf 1144013272002838580) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 1144030862041153620) (lf 5973286983) (lf 5973286983)) (node (lf 16980484301) (lf 1153018271965249562) (lf 16980484301) (lf 16980484301)) (lf 3375481))) (node (node (node (lf 1351813) (lf 837765197128482862) (lf 1351813) (lf 1351813)) (node (lf 97318524477583) (lf 116554675683372) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912791199888) (lf 124805576376356) (lf 114912791199888) (lf 114912791199888)) (node (lf 14020088513050675347516) (lf 936849889374634032) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 113811198697611) (lf 116558836432924) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416614552) (lf 837768492777685044) (lf 12416614552) (lf 12416614552)) (node (lf 119311374549144) (lf 720657313635139596) (lf 119311374549144) (lf 119311374549144)) (node (lf 3162395) (lf 972881979425620030) (lf 3162395) (lf 3162395))) (node (node (lf 10805780631) (lf 1026933971449659420) (lf 10805780631) (lf 10805780631)) (node (lf 4228358193) (lf 7822347340931912024140) (lf 4228358193) (lf 4228358193)) (node (lf 7047274597) (lf 140748226986004) (lf 7047274597) (lf 7047274597)) (lf 3391829)) (node (node (lf 1026913085091496068) (lf 1144027565653999694) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638077641) (lf 1135033558256894048) (lf 15638077641) (lf 15638077641)) (node (lf 17114718383) (lf 972868789715271718) (lf 17114718383) (lf 17114718383)) (lf 3359103))) (node (node (node (lf 1187975) (lf 1144016568860000314) (lf 1187975) (lf 1187975)) (node (lf 401449) (lf 1035953265466703916) (lf 401449) (lf 401449)) (node (lf 48933972369429) (lf 140749300523056) (lf 48933972369429) (lf 48933972369429)) (node (lf 141304358953199) (lf 1153025970023153712) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10805715085) (lf 6442811420) (lf 10805715085) (lf 10805715085)) (node (lf 105015911211163) (lf 954862083492184116) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 8560081960708442816524) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359023) (lf 1153049061915164752) (lf 3359023) (lf 3359023))) (node (node (lf 102815008776331) (lf 6443188252) (lf 102815008776331) (lf 102815008776331)) (node (lf 97926681079912863791333380) (lf 1026932871938179148) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909355) (lf 1153035863748902932) (lf 909355) (lf 909355)) (lf 3318163)) (node (node (lf 3288670247) (lf 810743593928343596) (lf 3288670247) (lf 3288670247)) (node (lf 12249124497688531386436) (lf 124805308334094) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2007267) (lf 17181376672) (lf 2007267) (lf 2007267)) (lf 113258757996572))) (node (node (node (lf 1006739467) (lf 1144027564110495822) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 8486340039101441851438) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 1022431477239513148) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260675) (lf 103366441812028) (lf 3260675) (lf 3260675))) (node (node (lf 12013723795) (lf 1144009971319816220) (lf 12013723795) (lf 12013723795)) (node (lf 8389107765) (lf 9372080995515052818484) (lf 8389107765) (lf 8389107765)) (node (lf 1876195) (lf 1153003977508569102) (lf 1876195) (lf 1876195)) (lf 3506491)) (node (node (lf 87421577519247) (lf 112160789856300) (lf 87421577519247) (lf 87421577519247)) (node (lf 98531217785703672605851654) (lf 1144027563506221134) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056395) (lf 936831192174034966) (lf 2056395) (lf 2056395)) (lf 3391851)) (node (node (lf 3154485291) (lf 98962489376812) (lf 3154485291) (lf 3154485291)) (node (lf 52232238784583) (lf 1022425977131155478) (lf 52232238784583) (lf 52232238784583)) (node (lf 958565) (lf 118757993988184) (lf 958565) (lf 958565)) (lf 98966650789940)))) (node (node (node (node (lf 1335435) (lf 95666571690028) (lf 1335435) (lf 1335435)) (node (lf 34637904994343) (lf 1035940071326973996) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 124807858618438) (lf 1712209) (lf 1712209)) (node (lf 25233883224) (lf 792724800190939174) (lf 25233883224) (lf 25233883224))) (node (node (lf 918813498284261508) (lf 1035953267547095140) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857885867424759956) (lf 9371909855430677545006) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 1044959922079203408) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 1153029269363392572) (lf 3326223) (lf 3326223))) (node (node (lf 118207768879251) (lf 1135009369000722460) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341807) (lf 8486466146488078221370) (lf 4228341807) (lf 4228341807)) (node (lf 13208364209366475784230) (lf 140747018584078) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3260743)) (node (node (lf 12013854883) (lf 102265185321018) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 1035945568885276758) (lf 7047028805) (lf 7047028805)) (node (lf 909391) (lf 1153024869035114522) (lf 909391) (lf 909391)) (lf 3473785))) (node (node (node (lf 319495) (lf 95666437881902) (lf 319495) (lf 319495)) (node (lf 96218744414351) (lf 117654187327532) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167571) (lf 1022425978204897318) (lf 5839167571) (lf 5839167571)) (node (lf 17249050869) (lf 140749837828144) (lf 17249050869) (lf 17249050869))) (node (node (lf 7600842263877932630150) (lf 125354929586204) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1531963) (lf 9371783757939645825076) (lf 1531963) (lf 1531963)) (node (lf 12765696389844702937114) (lf 828747003226963980) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195173) (lf 140750642462788) (lf 3195173) (lf 3195173))) (node (node (lf 12416393365) (lf 963886874261880860) (lf 12416393365) (lf 12416393365)) (node (lf 21475344432) (lf 7896161338824648720460) (lf 21475344432) (lf 21475344432)) (node (lf 128108541542600) (lf 6936768486617095995412) (lf 128108541542600) (lf 128108541542600)) (lf 3424599)) (node (node (lf 1368103) (lf 117658348109910) (lf 1368103) (lf 1368103)) (node (lf 5167996995) (lf 138001326563388) (lf 5167996995) (lf 5167996995)) (node (lf 1657385143260479536) (lf 855780696961564720) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 3473791))) (node (node (node (lf 1187973) (lf 1026932874152804428) (lf 1187973) (lf 1187973)) (node (lf 97318457376912) (lf 7896017207143898185774) (lf 97318457376912) (lf 97318457376912)) (node (lf 12544308436063486623764) (lf 124807724597316) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9445881521099734106302) (lf 7969930285327948841008) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14027071633) (lf 139646432804892) (lf 14027071633) (lf 14027071633)) (node (lf 9224218816401005428890) (lf 9298122882434240004148) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451407) (lf 140749837533196) (lf 69825364451407) (lf 69825364451407)) (lf 3391797)) (node (node (lf 102264984453258) (lf 139646433181724) (lf 102264984453258) (lf 102264984453258)) (node (lf 125907840311491) (lf 8486529206778466173004) (lf 125907840311491) (lf 125907840311491)) (node (lf 109412288176133264657432618) (lf 101165808402454) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473761)) (node (node (lf 7046832169) (lf 954858784151683116) (lf 7046832169) (lf 7046832169)) (node (lf 13758980293) (lf 1022431474152505358) (lf 13758980293) (lf 13758980293)) (node (lf 2023651) (lf 103364831199292) (lf 2023651) (lf 2023651)) (lf 9060483100))) (node (node (node (lf 10403029131) (lf 1144030862511161428) (lf 10403029131) (lf 10403029131)) (node (lf 11363716799950764785700) (lf 7822338317239982850094) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 48934106488855) (lf 1044959920737026108) (lf 48934106488855) (lf 48934106488855)) (node (lf 3514795) (lf 972881985465417790) (lf 3514795) (lf 3514795))) (node (node (lf 7748434236364146507923) (lf 954862082686615580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661785629) (lf 918836585008037946) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 140748226936846) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 720663361889681550) (lf 10603937836) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 113812943986883) (lf 1144027563506270286) (lf 113812943986883) (lf 113812943986883)) (node (lf 893029) (lf 1153049058022850582) (lf 893029) (lf 893029)) (lf 3408241)) (node (node (lf 3154468875) (lf 918836583665713196) (lf 3154468875) (lf 3154468875)) (node (lf 100949364644900102929465414) (lf 124805308432410) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566549) (lf 828759099465662500) (lf 8389566549) (lf 8389566549)) (lf 113260301951054))))) (node (node (node (node (node (lf 548875) (lf 10604290138) (lf 548875) (lf 548875)) (node (lf 12550758539) (lf 102261024309292) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967751) (lf 1022435873004388378) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980549845) (lf 855785095276511268) (lf 16980549845) (lf 16980549845))) (node (node (lf 13624270987) (lf 1135024762768031830) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740181) (lf 927837186790375470) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 1044959921273897028) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227913) (lf 114361558089808) (lf 3227913) (lf 3227913))) (node (node (lf 83417800140907063963435012) (lf 1035926877187244060) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685099188) (lf 927843783860142138) (lf 12685099188) (lf 12685099188)) (node (lf 134705812644037) (lf 7674638246268285353998) (lf 134705812644037) (lf 134705812644037)) (lf 3547567)) (node (node (lf 88521290481808) (lf 139648580960300) (lf 88521290481808) (lf 88521290481808)) (node (lf 7896134315035445444742) (lf 116554675732564) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693645) (lf 936836693758705690) (lf 7315693645) (lf 7315693645)) (lf 3539313))) (node (node (node (lf 7158066364012550996100) (lf 117656804573228) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169894) (lf 113255738097708) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6510223433) (lf 127558583844968) (lf 6510223433) (lf 6510223433)) (node (lf 1007707) (lf 1153024869840420902) (lf 1007707) (lf 1007707))) (node (node (lf 9961593089371192508422) (lf 1144052852743716988) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 4228276247) (lf 1135002771931267118) (lf 4228276247) (lf 4228276247)) (node (lf 103971162662587912732344344) (lf 140752723837016) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3293461) (lf 1153035866433257532) (lf 3293461) (lf 3293461))) (node (node (lf 963853893275631750) (lf 112156226453532) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 140200551866543) (lf 1144016568389943354) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407143297191) (lf 101165808386068) (lf 131407143297191) (lf 131407143297191)) (lf 3359055)) (node (node (lf 55528894341157) (lf 927853684028194892) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399367) (lf 138546787385434) (lf 14027399367) (lf 14027399367)) (node (lf 8523735119) (lf 8560226083593100328986) (lf 8523735119) (lf 8523735119)) (lf 3375485))) (node (node (node (lf 1630343) (lf 1026919680013271092) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715618958) (lf 126450683035692) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107586579) (lf 1130506872374657072) (lf 6107586579) (lf 6107586579)) (node (lf 9445872513900345131196) (lf 7969840213335401267248) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3288473613) (lf 98959536521244) (lf 3288473613) (lf 3288473613)) (node (lf 94905178124557991190806554) (lf 918833286473154612) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2064596) (lf 972865489838211084) (lf 2064596) (lf 2064596)) (node (lf 3309863) (lf 972886377472131142) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 1144030862041055260) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 963882476483821644) (lf 13356277955) (lf 13356277955)) (node (lf 128108407095464) (lf 936849887495585812) (lf 128108407095464) (lf 128108407095464)) (lf 3342681)) (node (node (lf 783718705347707014) (lf 139648580960346) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13758980235) (lf 1022420478901846028) (lf 13758980235) (lf 13758980235)) (node (lf 958547) (lf 103366442352700) (lf 958547) (lf 958547)) (lf 9060057116))) (node (node (node (lf 1384593) (lf 113258623877198) (lf 1384593) (lf 1384593)) (node (lf 434227) (lf 7527109347266800336942) (lf 434227) (lf 434227)) (node (lf 14564368581) (lf 17181376611) (lf 14564368581) (lf 14564368581)) (node (lf 17249059068) (lf 1153040263674527792) (lf 17249059068) (lf 17249059068))) (node (node (lf 1812111379) (lf 954858784151683100) (lf 1812111379) (lf 1812111379)) (node (lf 4094124061) (lf 1026919677798645812) (lf 4094124061) (lf 4094124061)) (node (lf 193520556818512) (lf 855760901323079692) (lf 193520556818512) (lf 193520556818512)) (lf 3408183)) (node (node (lf 33537050976269) (lf 1035953265466703900) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412634141899923931268) (lf 963883576398102606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941675) (lf 6936768487716607623190) (lf 1941675) (lf 1941675)) (lf 3424613)) (node (node (lf 11879653541) (lf 1035923578652311596) (lf 11879653541) (lf 11879653541)) (node (lf 15906513101) (lf 1022425976996937748) (lf 15906513101) (lf 15906513101)) (node (lf 2056371) (lf 140750643003460) (lf 2056371) (lf 2056371)) (lf 126452897726492)))) (node (node (node (node (lf 1204357) (lf 126454441484390) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 1144016568389681196) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405532684431) (lf 124805711134758) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443416757) (lf 7010609514903689986084) (lf 16443416757) (lf 16443416757))) (node (node (lf 15944059559947) (lf 126452897726554) (lf 15944059559947) (lf 15944059559947)) (node (lf 103916265447589) (lf 954858784554647598) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 1022435875957178438) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 140751985377368) (lf 3195149) (lf 3195149))) (node (node (lf 117110136316053) (lf 927843783054671900) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564735) (lf 9371873833230728282170) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 1153024868229808142) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227973)) (node (node (lf 88521290481808) (lf 837768497341087796) (lf 88521290481808) (lf 88521290481808)) (node (lf 1646665) (lf 1026937269984690260) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 6936768489915630878746) (lf 7315497005) (lf 7315497005)) (lf 3506547))) (node (node (node (lf 565253) (lf 138547391594540) (lf 565253) (lf 565253)) (node (lf 105015240155307) (lf 1144027563506122796) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858316945) (lf 124806919127076) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056379) (lf 846777896827060272) (lf 2056379) (lf 2056379))) (node (node (lf 113810124972175) (lf 102265185058844) (lf 113810124972175) (lf 113810124972175)) (node (lf 170428463464470) (lf 7600896326860307644468) (lf 170428463464470) (lf 170428463464470)) (node (lf 977398781112287384) (lf 17181728862) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3227927) (lf 1153049060572987452) (lf 3227927) (lf 3227927))) (node (node (lf 5972893719) (lf 963883575726948380) (lf 5972893719) (lf 5972893719)) (node (lf 139650796044462) (lf 8486529196882861523002) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870067985174806694) (lf 972865490375082004) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211601)) (node (node (lf 125906229436579) (lf 113260301598798) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270277) (lf 1035953265466703968) (lf 14564270277) (lf 14564270277)) (node (lf 16040911055) (lf 101166076919844) (lf 16040911055) (lf 16040911055)) (lf 3473789))) (node (node (node (lf 335897) (lf 954865384510095418) (lf 335897) (lf 335897)) (node (lf 3288719405) (lf 126450683084844) (lf 3288719405) (lf 3288719405)) (node (lf 14430134467) (lf 1044959919931719728) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884831944766) (lf 7674701315354766327856) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 10805715087) (lf 116553870049308) (lf 10805715087) (lf 10805715087)) (node (lf 103916399648923) (lf 9371873829932193398836) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690034767) (lf 1153011673955860492) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440941) (lf 972891875030270032) (lf 3440941) (lf 3440941))) (node (node (lf 10404224881745549475850) (lf 1035945568885194780) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 8338874188302428700867) (lf 9371909871923351961676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 892971) (lf 855765299369590804) (lf 892971) (lf 892971)) (lf 3473755)) (node (node (lf 1035923583015338118) (lf 1035953269224816740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 124803965763596) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 118759605141592) (lf 679987) (lf 679987)) (lf 98965106622492))) (node (node (node (lf 1646761) (lf 1035941173053407310) (lf 1646761) (lf 1646761)) (node (lf 12148170915) (lf 837765194242801710) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 1022424880169648188) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105596) (lf 882808893406216252) (lf 2105596) (lf 2105596))) (node (node (lf 12013707411) (lf 1026916379263352860) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860061) (lf 9371972909123995729972) (lf 68723570860061) (lf 68723570860061)) (node (lf 843875) (lf 140746884366348) (lf 843875) (lf 843875)) (lf 3391803)) (node (node (lf 88521357582479) (lf 1144052852273938460) (lf 88521357582479) (lf 88521357582479)) (node (lf 47834058006599) (lf 9371909873022863589454) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958059) (lf 140749837615126) (lf 1958059) (lf 1958059)) (lf 3424615)) (node (node (lf 15637815465) (lf 927840484519739436) (lf 15637815465) (lf 15637815465)) (node (lf 15906480269) (lf 1044959918052671508) (lf 15906480269) (lf 15906480269)) (node (lf 9224480056518695862450) (lf 114359947477072) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 139647037456412)))) (node (node (node (node (lf 1204359) (lf 139648581017726) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 112156226453548) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071971074416656526) (lf 124807187529788) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7852597337) (lf 828759099599880230) (lf 7852597337) (lf 7852597337))) (node (node (lf 81000833945388945089052676) (lf 126452897726560) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702591025301) (lf 963865984212058158) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 114355853836368) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211535) (lf 7969849227131725791292) (lf 3211535) (lf 3211535))) (node (node (lf 954862087250813060) (lf 102261024309276) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 516143) (lf 9371900854828492554298) (lf 516143) (lf 516143)) (node (lf 57731273252903) (lf 8560226076996030562318) (lf 57731273252903) (lf 57731273252903)) (lf 3162439)) (node (node (lf 11476967587) (lf 927843788423544890) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 9371972926716181774420) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 846777895350665242) (lf 1957999) (lf 1957999)) (lf 3408249))) (node (node (node (lf 1613957) (lf 927837189810274350) (lf 1613957) (lf 1613957)) (node (lf 105015240155279) (lf 1026937269984591916) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912791167120) (lf 1044959919126413348) (lf 114912791167120) (lf 114912791167120)) (node (lf 1711436586065756220) (lf 972878686393663536) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 113811198828687) (lf 117658348077084) (lf 113811198828687) (lf 113811198828687)) (node (lf 101716906541208) (lf 837768493180338228) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311240331416) (lf 828743704692031500) (lf 119311240331416) (lf 119311240331416)) (node (lf 3244315) (lf 8560262132181328658494) (lf 3244315) (lf 3244315))) (node (node (lf 12416393367) (lf 1035941170838618140) (lf 12416393367) (lf 12416393367)) (node (lf 175926021685296) (lf 927853679464792140) (lf 175926021685296) (lf 175926021685296)) (node (lf 860263) (lf 828752501322055700) (lf 860263) (lf 860263)) (lf 3424597)) (node (node (lf 8412526037914533249156) (lf 116558836482132) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638143177) (lf 1144052852273938528) (lf 15638143177) (lf 15638143177)) (node (lf 16040714415) (lf 1044926383753330726) (lf 16040714415) (lf 16040714415)) (lf 3383707))) (node (node (node (lf 1253511) (lf 927853682350473292) (lf 1253511) (lf 1253511)) (node (lf 401425) (lf 1135032458745249836) (lf 401425) (lf 401425)) (node (lf 46734814781461) (lf 140754334122032) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304358953151) (lf 1153029268558086192) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11879456909) (lf 125351036813340) (lf 11879456909) (lf 11879456909)) (node (lf 9224227824150620029098) (lf 9371900851529957670964) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701903) (lf 1153018271025725452) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440943) (lf 140751984640088) (lf 3440943) (lf 3440943))) (node (node (lf 86871821664394) (lf 125351037190172) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926681115941660810297348) (lf 1035940071327137868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811083) (lf 972858889681436692) (lf 811083) (lf 811083)) (lf 3375457)) (node (node (lf 7046766631) (lf 837765192095219756) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386380) (lf 1022413881966198798) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007251) (lf 855787294031331388) (lf 2007251) (lf 2007251)) (lf 8926216220))) (node (node (node (lf 1812045835) (lf 116557293027412) (lf 1812045835) (lf 1812045835)) (node (lf 837768498751226002) (lf 9297996778346138517550) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1761367) (lf 972880880249536572) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 1044938479991849020) (lf 3293443) (lf 3293443))) (node (node (lf 14161207443) (lf 837768490630152220) (lf 14161207443) (lf 14161207443)) (node (lf 4094009373) (lf 7600977394952135344186) (lf 4094009373) (lf 4094009373)) (node (lf 1892579) (lf 8559982882616152113166) (lf 1892579) (lf 1892579)) (lf 3522875)) (node (node (lf 105014032031895) (lf 113260301500460) (lf 105014032031895) (lf 105014032031895)) (node (lf 98531217821732469624815622) (lf 1026933971449806926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1663147) (lf 1153035863883120662) (lf 1663147) (lf 1663147)) (lf 3457387)) (node (node (lf 3959791659) (lf 1026919677798285356) (lf 3959791659) (lf 3959791659)) (node (lf 44535523106831) (lf 1130517865746268182) (lf 44535523106831) (lf 44535523106831)) (node (lf 958549) (lf 140751985180760) (lf 958549) (lf 958549)) (lf 102265185673274)))) (node (node (node (node (lf 1597579) (lf 98964972404780) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 1135019264605519916) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 124808529707088) (lf 53331750412365) (lf 53331750412365)) (node (lf 25233784920) (lf 1153018272770555942) (lf 25233784920) (lf 25233784920))) (node (node (lf 112159649513604) (lf 1135032459349426276) (lf 112159649513604) (lf 112159649513604)) (node (lf 9002839869819446395028) (lf 95663954804782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348821) (lf 140751447810128) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178773) (lf 7969885255928744820796) (lf 3178773) (lf 3178773))) (node (node (lf 118208171548823) (lf 1144016568389681180) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341883) (lf 9298122885732774887482) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777095) (lf 1153049057485979662) (lf 131407277777095) (lf 131407277777095)) (lf 3342663)) (node (node (lf 12013887651) (lf 102265185370170) (lf 12013887651) (lf 12013887651)) (node (lf 5973352521) (lf 1135024762163822678) (lf 5973352521) (lf 5973352521)) (node (lf 909359) (lf 7674701303260138422298) (lf 909359) (lf 909359)) (lf 3506553))) (node (node (node (lf 581639) (lf 1026916381478387758) (lf 581639) (lf 581639)) (node (lf 7010555477762724118670) (lf 1026938369496236076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107603027) (lf 1130517866820010022) (lf 6107603027) (lf 6107603027)) (node (lf 17249050861) (lf 7010609521500759752752) (lf 17249050861) (lf 17249050861))) (node (node (lf 1187857) (lf 126454441230364) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550665770) (lf 7600977391653600460852) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388194831515674) (lf 792721504743063564) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227941) (lf 1153049061109858372) (lf 3227941) (lf 3227941))) (node (node (lf 14563877013) (lf 116554273030172) (lf 14563877013) (lf 14563877013)) (node (lf 21475328048) (lf 954875277631717452) (lf 21475328048) (lf 21475328048)) (node (lf 128108541542568) (lf 7010555462912068419604) (lf 128108541542568) (lf 128108541542568)) (lf 3178841)) (node (node (lf 3154452519) (lf 117658348159062) (lf 3154452519) (lf 3154452519)) (node (lf 6107537483) (lf 124805308317708) (lf 6107537483) (lf 6107537483)) (node (lf 1657385143260282928) (lf 936845490254381104) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 3506559))) (node (node (node (lf 1253509) (lf 1135019265209892940) (lf 1253509) (lf 1253509)) (node (lf 11879694480) (lf 810743596881182766) (lf 11879694480) (lf 11879694480)) (node (lf 12544308434414017740820) (lf 124808529903696) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153061709118619838) (lf 936845485825196080) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14027202705) (lf 810743593928343580) (lf 14027202705) (lf 14027202705)) (node (lf 9224227823600260169882) (lf 9371909858729212428340) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418639) (lf 7010609501709550452748) (lf 69825364418639) (lf 69825364418639)) (lf 3424565)) (node (node (lf 837756402512576650) (lf 125351037239324) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377182403) (lf 7896161339924160348238) (lf 125908377182403) (lf 125908377182403)) (node (lf 1958125) (lf 972865490509299734) (lf 1958125) (lf 1958125)) (lf 3490145)) (node (node (lf 11342766245) (lf 963865983540641836) (lf 11342766245) (lf 11342766245)) (node (lf 13758980237) (lf 1044959917650018318) (lf 13758980237) (lf 13758980237)) (node (lf 2023635) (lf 1044938478381236284) (lf 2023635) (lf 2023635)) (lf 125351036682245))) (node (node (node (lf 11476770955) (lf 117656670388310) (lf 11476770955) (lf 11476770955)) (node (lf 11363716799950764785684) (lf 7896125293534955274286) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 52232641372183) (lf 140754334220348) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 104465953439806) (lf 3547567) (lf 3547567))) (node (node (lf 1220629) (lf 963869282075574300) (lf 1220629) (lf 1220629)) (node (lf 68723570810925) (lf 8486421110491804434490) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731139018789) (lf 6936723447322287325198) (lf 57731139018789) (lf 57731139018789)) (lf 3440961)) (node (node (lf 855771900802187414) (lf 10603986988) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 118211393151171) (lf 963886874530332756) (lf 118211393151171) (lf 118211393151171)) (node (lf 1024109) (lf 792721505682587674) (lf 1024109) (lf 1024109)) (lf 3441009)) (node (node (lf 11745452195) (lf 927843783054671916) (lf 11745452195) (lf 11745452195)) (node (lf 100949364644900102929465358) (lf 846761398985261082) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566517) (lf 6936768495413189017636) (lf 8389566517) (lf 8389566517)) (lf 113260301967438))))) (node (node (node (node (node (lf 548899) (lf 10604306522) (lf 548899) (lf 548899)) (node (lf 837765199679471754) (lf 1026922976333217836) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912858267791) (lf 124804905287706) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980549813) (lf 936849888569327652) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476885643) (lf 1144031962157006934) (lf 11476885643) (lf 11476885643)) (node (lf 103915996995749) (lf 927837187193028654) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441649815) (lf 140752723673156) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260681) (lf 140751448506448) (lf 3260681) (lf 3260681))) (node (node (lf 83418980732527781374738436) (lf 1135006070465789980) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138551150198964) (lf 927843784262795322) (lf 138551150198964) (lf 138551150198964)) (node (lf 134705812644005) (lf 792711606051405838) (lf 134705812644005) (lf 134705812644005)) (lf 3424579)) (node (node (lf 88521290481808) (lf 837765198806204462) (lf 88521290481808) (lf 88521290481808)) (node (lf 8486430125394151096454) (lf 1035944469373599828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693613) (lf 972865490777735194) (lf 7315693613) (lf 7315693613)) (lf 3359091))) (node (node (node (lf 106501) (lf 8926265388) (lf 106501) (lf 106501)) (node (lf 91277957880799342247591950) (lf 113256140750892) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6510223377) (lf 17181728928) (lf 6510223377) (lf 6510223377)) (node (lf 1007675) (lf 855775194974240806) (lf 1007675) (lf 1007675))) (node (node (lf 81605370723237347941498886) (lf 10603560988) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3422871575) (lf 1144009971320225838) (lf 3422871575) (lf 3422871575)) (node (lf 119311441764553) (lf 140754334449752) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326229) (lf 972880879913992252) (lf 3326229) (lf 3326229))) (node (node (lf 963857191877664902) (lf 112156629106716) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 140200551866527) (lf 1035930175722487866) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266394310) (lf 846764700808478740) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440975)) (node (node (lf 88253503491431971867082756) (lf 954875281792467020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270279) (lf 139646433230938) (lf 14564270279) (lf 14564270279)) (node (lf 8523735087) (lf 1153035864151556122) (lf 8523735087) (lf 8523735087)) (lf 3391869))) (node (node (node (lf 204807) (lf 1135006071070359604) (lf 204807) (lf 204807)) (node (lf 8781505959233624260750) (lf 138546787336236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430150867) (lf 1022424879364341808) (lf 14430150867) (lf 14430150867)) (node (lf 2089087) (lf 846773493277622320) (lf 2089087) (lf 2089087))) (node (node (lf 5435957261) (lf 102258474057756) (lf 5435957261) (lf 5435957261)) (node (lf 105016045559987) (lf 9371864822732938641460) (lf 105016045559987) (lf 105016045559987)) (node (lf 2064588) (lf 87970326233100) (lf 2064588) (lf 2064588)) (node (lf 3326247) (lf 1153040265150922822) (lf 3326247) (lf 3326247))) (node (node (lf 50031738724379) (lf 117653784674332) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 963882476886474828) (lf 13624713411) (lf 13624713411)) (node (lf 909421) (lf 1044936278552674324) (lf 909421) (lf 909421)) (lf 3359067)) (node (node (lf 8486285992611741450374) (lf 126454441230432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198019) (lf 1022425976460066828) (lf 13893198019) (lf 13893198019)) (node (lf 958515) (lf 104465953980478) (lf 958515) (lf 958515)) (lf 95666437472284))) (node (node (node (lf 1646737) (lf 113258758094926) (lf 1646737) (lf 1646737)) (node (lf 3959857203) (lf 7600896323561772761134) (lf 3959857203) (lf 3959857203)) (node (lf 16443449557) (lf 17181728952) (lf 16443449557) (lf 16443449557)) (node (lf 17249059068) (lf 140749300285488) (lf 17249059068) (lf 17249059068))) (node (node (lf 1812127763) (lf 963865983540641820) (lf 1812127763) (lf 1812127763)) (node (lf 8389107771) (lf 1135006070466150452) (lf 8389107771) (lf 8389107771)) (node (lf 1585320401457315920) (lf 936825694615896076) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424567)) (node (node (lf 88521357615255) (lf 1144039658134208540) (lf 88521357615255) (lf 88521357615255)) (node (lf 8412670170696942895236) (lf 8412679181188222074958) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958115) (lf 1153018271696814102) (lf 1958115) (lf 1958115)) (lf 3457381)) (node (node (lf 12416524453) (lf 1135002771930857516) (lf 12416524453) (lf 12416524453)) (node (lf 14027432077) (lf 1022431474555158548) (lf 14027432077) (lf 14027432077)) (node (lf 1859795) (lf 936857584882286662) (lf 1859795) (lf 1859795)) (lf 138547525812252)))) (node (node (node (node (lf 1335429) (lf 126454441500774) (lf 1335429) (lf 1335429)) (node (lf 33538393350157) (lf 927853678659469356) (lf 33538393350157) (lf 33538393350157)) (node (lf 1071971074416656582) (lf 124806382223408) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114783975) (lf 1153024869706203172) (lf 17114783975) (lf 17114783975))) (node (node (lf 42333143932939) (lf 138547391594586) (lf 42333143932939) (lf 42333143932939)) (node (lf 103916265447573) (lf 954858784957300782) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108004270019068102) (lf 124807858077766) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3244301) (lf 17181376606) (lf 3244301) (lf 3244301))) (node (node (lf 810731505810817156) (lf 954865381221548060) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516155) (lf 954865381624414266) (lf 516155) (lf 516155)) (node (lf 9003056068993060733092) (lf 855762000834707470) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260741)) (node (node (lf 10805772432) (lf 954862087652933684) (lf 10805772432) (lf 10805772432)) (node (lf 4899528773) (lf 1035944469373648980) (lf 4899528773) (lf 4899528773)) (node (lf 16980484325) (lf 7010555466210603302938) (lf 16980484325) (lf 16980484325)) (lf 3539315))) (node (node (node (lf 1155205) (lf 139646903238700) (lf 1155205) (lf 1155205)) (node (lf 97318524510351) (lf 963886874261880876) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912791199944) (lf 846766896543399972) (lf 114912791199944) (lf 114912791199944)) (node (lf 2072701) (lf 855785096081817648) (lf 2072701) (lf 2072701))) (node (node (lf 113811198713999) (lf 112160789856284) (lf 113811198713999) (lf 113811198713999)) (node (lf 101716906541208) (lf 7822257255745224917044) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311374647448) (lf 17181925470) (lf 119311374647448) (lf 119311374647448)) (node (lf 3277079) (lf 7969930293024530235454) (lf 3277079) (lf 3277079))) (node (node (lf 5972893717) (lf 113255738097692) (lf 5972893717) (lf 5972893717)) (node (lf 139650796044446) (lf 9298194943326812946490) (lf 139650796044446) (lf 139650796044446)) (node (lf 1908841) (lf 87970863104020) (lf 1908841) (lf 1908841)) (lf 3244369)) (node (node (lf 125906229469349) (lf 113260301647950) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012101) (lf 1135032458745249888) (lf 15638012101) (lf 15638012101)) (node (lf 16040911023) (lf 140748495519780) (lf 16040911023) (lf 16040911023)) (lf 3506557))) (node (node (node (lf 598041) (lf 1026922978548154426) (lf 598041) (lf 598041)) (node (lf 401455) (lf 138546787385388) (lf 401455) (lf 401455)) (node (lf 14430134419) (lf 140749300326448) (lf 14430134419) (lf 14430134419)) (node (lf 14093884496544365527102) (lf 7969849220534656024624) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11879456911) (lf 117653515894812) (lf 11879456911) (lf 11879456911)) (node (lf 103916399583387) (lf 7896161325630509187124) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701915) (lf 6936768482219049484300) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457325) (lf 1153040265822011472) (lf 3457325) (lf 3457325))) (node (node (lf 10404368996933625331722) (lf 1135024762163740700) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1613893) (lf 112156629221452) (lf 1613893) (lf 1613893)) (node (lf 909411) (lf 1153029266679037972) (lf 909411) (lf 909411)) (lf 3490139)) (node (node (lf 1384489) (lf 1144040759793533030) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 1044959917515800588) (lf 42336231399437) (lf 42336231399437)) (node (lf 13651140117477859147826) (lf 12349341790) (lf 13651140117477859147826) (lf 13651140117477859147826)) (lf 102263507337244))) (node (node (node (lf 7379454317793767374980) (lf 1135020364721520718) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12148170899) (lf 837765194645454894) (lf 12148170899) (lf 12148170899)) (node (lf 14295802005) (lf 891816086956720188) (lf 14295802005) (lf 14295802005)) (node (lf 3162371) (lf 936852088934760508) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 1035923578652311580) (lf 14161191059) (lf 14161191059)) (node (lf 4094074925) (lf 9298194940028278063156) (lf 4094074925) (lf 4094074925)) (node (lf 811075) (lf 1153049057351761932) (lf 811075) (lf 811075)) (lf 3440955)) (node (node (lf 105014166282391) (lf 95668115193900) (lf 105014166282391) (lf 105014166282391)) (node (lf 56630687948871) (lf 113256140849230) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859787) (lf 1153024868766679062) (lf 1859787) (lf 1859787)) (lf 3457383)) (node (node (lf 15637881001) (lf 963869282075574316) (lf 15637881001) (lf 15637881001)) (node (lf 8707800064226900869260) (lf 124805308399638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007157) (lf 1044949473497514064) (lf 2007157) (lf 2007157)) (lf 10604306476)))) (node (node (node (node (lf 1335431) (lf 139648581034110) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651596) (lf 112156629106732) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1071971074416623758) (lf 124807321747518) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 206715971502168) (lf 6936768496512700645414) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 81000834017446539126980612) (lf 138547391594592) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936804533563976614036) (lf 8486466139891008454702) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108004270018969750) (lf 124808529166416) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3244303) (lf 8560145037491505184828) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 1026922976333217820) (lf 1237015) (lf 1237015)) (node (lf 1040447) (lf 963872580879171642) (lf 1040447) (lf 1040447)) (node (lf 13208364209916567371846) (lf 1153035863346249742) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3211591)) (node (node (lf 12013838499) (lf 954865386187817018) (lf 12013838499) (lf 12013838499)) (node (lf 5436416069) (lf 117654187360342) (lf 5436416069) (lf 5436416069)) (node (lf 909415) (lf 855785094605422618) (lf 909415) (lf 909415)) (lf 3424633))) (node (node (node (lf 122887) (lf 963865986829303854) (lf 122887) (lf 122887)) (node (lf 131404458762415) (lf 1144030862041055276) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912656949392) (lf 140752723410980) (lf 114912656949392) (lf 114912656949392)) (node (lf 1711436586065690684) (lf 101166881685552) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 6420178585566483398790) (lf 10603937820) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416516248) (lf 8486340042399976734772) (lf 12416516248) (lf 12416516248)) (node (lf 12765696389844703002698) (lf 1153002877862707212) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277083) (lf 140750239809598) (lf 3277083) (lf 3277083))) (node (node (lf 14563877015) (lf 1135020364117164060) (lf 14563877015) (lf 14563877015)) (node (lf 21475344444) (lf 8412643151291691417676) (lf 21475344444) (lf 21475344444)) (node (lf 860261) (lf 1153011674492731412) (lf 860261) (lf 860261)) (lf 3490133)) (node (node (lf 1026919682161262724) (lf 116558836531284) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663051) (lf 9298194966416557129828) (lf 1663051) (lf 1663051)) (node (lf 7047094321) (lf 101166882226224) (lf 7047094321) (lf 7047094321)) (lf 3408255))) (node (node (node (lf 1384583) (lf 112159112249420) (lf 1384583) (lf 1384583)) (node (lf 97318457376912) (lf 1144039658134208556) (lf 97318457376912) (lf 97318457376912)) (node (lf 48933972254741) (lf 103366441852988) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304358887615) (lf 7969885249331675054128) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14026940557) (lf 126450682658844) (lf 14026940557) (lf 14026940557)) (node (lf 9224227824150620029082) (lf 963869282344288308) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909938767) (lf 846777894411141132) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457327) (lf 1153049062452035672) (lf 3457327) (lf 3457327))) (node (node (lf 102265185853586) (lf 126450683035676) (lf 102265185853586) (lf 102265185853586)) (node (lf 97926681115943860034904068) (lf 1135019264605683788) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 811051) (lf 140747421237268) (lf 811051) (lf 811051)) (lf 3408225)) (node (node (lf 3288670245) (lf 918829986595848236) (lf 3288670245) (lf 3288670245)) (node (lf 14027432139) (lf 124806918946830) (lf 14027432139) (lf 14027432139)) (node (lf 2007219) (lf 936852087324147772) (lf 2007219) (lf 2007219)) (lf 9060433948))) (node (node (node (lf 1812062219) (lf 1026937272199315540) (lf 1812062219) (lf 1812062219)) (node (lf 1482805) (lf 9371783754641110941742) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 103360737558588) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326211) (lf 140750106329148) (lf 3326211) (lf 3326211))) (node (node (lf 12013756563) (lf 918833285130780700) (lf 12013756563) (lf 12013756563)) (node (lf 8389107757) (lf 7822338323837052616762) (lf 8389107757) (lf 8389107757)) (node (lf 1859779) (lf 936836692953399310) (lf 1859779) (lf 1859779)) (lf 3350935)) (node (node (lf 105014032031887) (lf 116558836432940) (lf 105014032031887) (lf 105014032031887)) (node (lf 98531217821735768226848774) (lf 1035941170838765646) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224444023323630321834) (lf 1153040261929697302) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3285391)) (node (node (lf 3154468899) (lf 1135006070465789996) (lf 3154468899) (lf 3154468899)) (node (lf 52232238784527) (lf 1022435872735952918) (lf 52232238784527) (lf 52232238784527)) (node (lf 958517) (lf 17181179998) (lf 958517) (lf 958517)) (lf 102265185689658)))) (node (node (node (node (lf 1335443) (lf 102263507337260) (lf 1335443) (lf 1335443)) (node (lf 34637904994319) (lf 1144026463994478636) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465229) (lf 118757994029144) (lf 5436465229) (lf 5436465229)) (node (lf 206715971502168) (lf 936849888703545382) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 112159850864772) (lf 1144039658604183652) (lf 112159850864772) (lf 112159850864772)) (node (lf 9002857884217955877012) (lf 1135002771931217966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401685) (lf 140752723771472) (lf 5973401685) (lf 5973401685)) (node (lf 3195157) (lf 1153030368875036732) (lf 3195157) (lf 3195157))) (node (node (lf 118208171532435) (lf 927853678659469340) (lf 118208171532435) (lf 118208171532435)) (node (lf 69823216705583) (lf 9371909862027747311674) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805324288199) (lf 720660612706942996) (lf 135805324288199) (lf 135805324288199)) (lf 3391821)) (node (node (lf 8338730055520019054755) (lf 1035930179480633402) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 1144031961552781398) (lf 7047094345) (lf 7047094345)) (node (lf 8523735143) (lf 855768597904474138) (lf 8523735143) (lf 8523735143)) (lf 3539321))) (node (node (node (lf 1171591) (lf 1035923580733145134) (lf 1171591) (lf 1171591)) (node (lf 8781505959783715651750) (lf 1144031961552699436) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 101166881726512) (lf 6107619411) (lf 6107619411)) (node (lf 141304224653501) (lf 7231970450385677025328) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1140973581) (lf 138549069316124) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124558541550665754) (lf 7822338320538517733428) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825607806998102042) (lf 101165808320524) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3309861) (lf 936857580453101638) (lf 3309861) (lf 3309861))) (node (node (lf 12416458905) (lf 116554675683356) (lf 12416458905) (lf 12416458905)) (node (lf 1597507) (lf 8486457149184428113996) (lf 1597507) (lf 1597507)) (node (lf 1049465172316979368) (lf 1153018271562596372) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3211609)) (node (node (lf 6912598055) (lf 1144031963700510806) (lf 6912598055) (lf 6912598055)) (node (lf 6107553867) (lf 1022407284762116108) (lf 6107553867) (lf 6107553867)) (node (lf 1657385142991847472) (lf 972874287273410608) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 3539327))) (node (node (node (lf 1384581) (lf 1144026464464650316) (lf 1384581) (lf 1384581)) (node (lf 97318457376912) (lf 8412526041208705155118) (lf 97318457376912) (lf 97318457376912)) (node (lf 14564368595) (lf 138002669437008) (lf 14564368595) (lf 14564368595)) (node (lf 1153061709118554302) (lf 1153035865627951152) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 7674638256168252850316) (lf 837765192095219740) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1548349) (lf 98962489688116) (lf 1548349) (lf 1548349)) (node (lf 53332690018385) (lf 7674692288364302270476) (lf 53332690018385) (lf 53332690018385)) (lf 3473717)) (node (node (lf 15944730714125) (lf 126450683084828) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840344261) (lf 954876377143345230) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941731) (lf 87970997321750) (lf 1941731) (lf 1941731)) (lf 3514795)) (node (node (lf 11879653543) (lf 95663551791148) (lf 11879653543) (lf 11879653543)) (node (lf 14027432133) (lf 124805308383252) (lf 14027432133) (lf 14027432133)) (node (lf 2023603) (lf 140750106132540) (lf 2023603) (lf 2023603)) (lf 125353251864604))) (node (node (node (lf 13624254603) (lf 117656670437462) (lf 13624254603) (lf 13624254603)) (node (lf 11363716796102272647188) (lf 918829987938271278) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12617996333166656897094) (lf 1130517868430622782) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3383707) (lf 1044939579503476798) (lf 3383707) (lf 3383707))) (node (node (lf 46731190509587) (lf 98962086723612) (lf 46731190509587) (lf 46731190509587)) (node (lf 68723570810909) (lf 9371864826031473524794) (lf 68723570810909) (lf 68723570810909)) (node (lf 107598678076773038304280644) (lf 747675609777618958) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473729)) (node (node (lf 855771900802187406) (lf 125354929586220) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 127007486173379) (lf 963886874932985940) (lf 127007486173379) (lf 127007486173379)) (node (lf 893005) (lf 101165808435226) (lf 893005) (lf 893005)) (lf 3457393)) (node (node (lf 12550791339) (lf 954865381221548076) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644899552838074382) (lf 1022425977399590938) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852564533) (lf 8560081973902582349860) (lf 7852564533) (lf 7852564533)) (lf 116558836834388))))))
set_option maxRecDepth 524288 in
private def p28784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ec43d3501b837e14623d9c6210f651b5636a82248c67188431946e78dde1e6437382aca0331b7c367c7810d9d405e1df8ee0a02b057c5fd50139afa348c0af8cbca0233b7419b500f83f23ef231ac6210c693bb60fc8eeca01b34cc0af8cca9e8334cc665815f1b153a5e21f84d909711ece3198f410f653a4e7498e968e531e043944e9389fa3a4a660c4d90c911bae660815f1b0118e631c86ea890312042f64767834a1d9a805c2750bd940267a490048ecf161c27585ff05de0994280827b0ece1e0436f500783ea0b8c7de500584ca0aaa381c7030b9e1c143c74e838dae1bc2369c7b50da5382e70584fd1d051db678486f88e4f1db43cc87268d271e043b340a5806e1e8434980a4a00700dc05250018b3e145a342c7910d0a01423b2c7650f321eaa7ffc48703013ff639e86a98f421aa27efc13f1fbd1e263d487890b9d3fee23d88629ff31cfc34fc7a30d3d3fde07181189feb3fd426584cd099e2db27facff516f6135c5cf4ff589b2136c5b244dd96de13745cb4ff3973213445b94b6389a613545b14ff1826e04827f7cbb51fdb2e9426c8b9c9fd70ab43dc8fe98f321b9a7f3c2f113ef0bd44fb478b8f321e2c2e746db8f521b6a3a0c7910e813f963d086929fc71dbc378468d8f461a327f0c1411fbf03640374fdd81b601ba3a1c0390d560462343c0510d0e1d0a7edc7410f221cba7ecc03f048d1af63c886bc9143227c450806e8e9f03440374651828601ba0acc4d9087e12e43a7875f0de61ef416085530ca1055e0ac801902ad3f5e77085fb0a9618c27eac2c11f9612fa7e9c0db031a3f4603584349f9f162c17b86369f9b09cc13883c29f0318ac2d98f809f971bd438287509f9318ac30785ab0cb53c1627287479e0a1d1a327c625099e0c4c3274fc781b2063239dc7990e753f1638286f49f870ec42484f498dd21dbe3c0876e8ab7156c7a486f09e8b189c18e8f449f830c5c7af47b38f663d727dfcf090f493ef6313830f1e893eee21f84cb096d3ee606e84371f6f01b41304fb58eaa13927d9c5811eb53ec63d487569f5f1e94392c7b50e49146e276851a9f5b0dbc28b4fab8a7a3ea60f582b89f4f0ebc03746b38f421aca7d2c68700a13e8e0f485429f4318b4192865e9f3f19fc32447758eea156a7a3c6110cb119e633c87a68e93107c2de467f8c4a1ecc3db867f0cf21e943a48f470a9618da7cec1ff0aed3e6e1388273078615da7ccc62d03fe0c942d986610bbe0b727cbc0b508293e5631681ff064a16cc16a85df0cc13e4e3da87469f2315443244f8f8c46193a7c6c75709c93e2e19c8f898f4e1ea437d475d8c421ecc3db867f0cf21e943a48f888cf719ec3ae4f89897612e42a585c50c6112be2cc8648895706fc18a8e26889712ac03584ae88931124225802484bb18b4193866084b309740328258892f028420a4491892e1774248464b8b4e188c190864a9f0f0f241e380249f0b188c2cf864a9f0713d42d683830c2614b27c0c3250cb53dfe0f181dd0a193df627a84f9038d1dc633f87710ab53dee33d874e9ef316247bbc4db0c463dd431887a50cfe1ecc77c4f7589b60efc2d286230b8a192421984b69ee71ea43a443c3878a0f0c0124f718c9210ce21987489edf00840aa4f6d8bda0d2e044834b01f20092118c23104bd3dae12885ba9ed313dc27c80248e471e043914f678b763d963d387a90ef53d8e76d87789ec316047a685bb0da61ed43bc4f5f8b323d76311864a9eb709442de4f5989e6180c2c7850c9eaf188c18b864a9eab02d40ff832304853d4e0ff82429ea33d043d946d58daa3d3e3cc876c9e9b07cc126822485670acc2ad451b86de146a7a5c55b0e9a3d263c087749e8f189425b85c50c693d1613482bc8c93188c3244f438e8e3d063da87a48daf1e0436b4f3f838a16bc0e446878eee1a1a79ec345070d0a8601981dd032606d214bc2970bae0a8279dc0d9031d3ce607780ed0bd93cde13582d49e6b177c2f5848e9e6700c409d806e8a4b13d429285769e63182c14d4f2f832606ca796c29b0c1a14141b34f2b89e613dc1b24f298b5a0f042bb4f27808607840374f2581d6043a791c32b0b660cba790c0eb0276043a78fc045075201ba78ecdf90b6e37c278dc4f50c56183c2f64f1981d60a440874099805e026235dc7a30d753c4e0218f129e2b077478a4f17827e063278ac04303260722789c1c9001e01ba38ac7a10e2918e633f87a50c713c46314858f0c061912787c3b300dd15262a486390f4a19fc3758787057a155c2e745498a9215342e782bd0f161e643774f0d81d2044a785c5b508313c263da86ea9e0f3bd42704f058f6a1d52219c6790f6d10be217806708653c0e1be80249e031074272418b8496062a77fc26b053d3bf60be823502f5142e279850a9df71ab43c886969df3188c2d286489def1efc19c867d8cfa1c0a77acedb0ea93bce1ad80249de313cc1b0851085fb17f42c582fd0c651936311864c9ddf1edc376c7a90dd93bb613382bc9dd70ac46e944e78936139a774c3af0a853b9e31187470e9219fc33c87a50f6e18c42a386488ee7128c30d42b38f521dca158c2b300d20ac2772c4a11dc717dc30d4ee18c4a10f425b4edf8496169c18c83350c963b7637c8edb8f6a1eca0c5c2f5067106260c48063031514f6031806904c114ee29d806d0a79) (ReplayFast.packedGroup 6 0x5660a38158a1d317c431850798bfa41e2873c58b06020852872c1310241438e0df82249e9306fc80d8f490555438613582d68ebb1d7432650df840a0b6286ec52f0a510bfe17f90db8bfa18d286cc7350c35435e34187a4a1ab1a1434b50d38be21622868c269057d433e09b8126a19b034c1f750cb8dc2173a864c1e10395431e0328069030d43162b682d4a187092c19a50c1827e0ada85fc2f90c6d42f60318436a17709ac14d50b98c22198285bc611092542d60998120a167018c25a50b184ce0b0a857c2e303ea0b02856c5b50aed42ae24e864d1dea138a854c26b0bd9429e0ff8330a14b18bc33650a39ef642863de864ca13f1edc33c8630a13b160c2fc8630a13707a4288509984060814224509780fa02623d4c43d0f5142561c1840ea127183c2d586589dcf17c47734f918b160bdc3194ee79dce12dc2a585510c623d4432447a98bf61ea477384b70f6e3e42848c4a109c5423e76d8f91096d423600d8274a11714bc1b58526a1133dec25c50858a4e14ac2ae85af1efe42140e25087832e06c2842c1930a19420e1a28384a10316ac30783a7076a149a83fc1e3038941f622b8d56a0f73dcc25b507985fe18ca83bc3510dee014283ac71b0f250d7e2c8835f0a1541ce0ff82468d133dec34450518b1e4142838c081016d41be33c8794a0db0484249506b83de14fa834c5f30a661862833c1ef0a85419639a874aa0c717c425187a90f2a186a830c243048a07f40e4505f83fe0b5282ecf39021d416e7a18632a0b3162c31947a99ee619e43d450578ce21a5282ac6a90ced414e304850aa0a3180c285504f810202e2826c3bd0f01412e2d98f46a09316cc32f50478e8e138a2c4c5890c6141162c8860906c2142a821c5f10b123f5c7a18630a083164c322503f8b623d1a800c4a309c13fde06d81869fbf1d5c7b984b89faf10fc7eac3bd096d3f3e26083669f770efc25b4f618bea128c30b4f4d83da150a796c5b10cb110462b584109e330d141c44eed8cde19da770c49f0c2d3b7e1de8ee09d2f189c7ea47b5806a3cb2042c03f0109056631381588f5318847eb47a3849a3d823d0c6231dbd1e6626d8ef88b3f13b42cf47978c4e3bb23c8c0391fed1e3e27690008f1b07ac7ef47878c463a5a3c0c6251f751dfe3108fce8eef04d415747758b3a3d323b4c13b1e311d8e06a82608583189c16044ff89d613fa082c0290209145e2768516835300ac0d441ab805606aa0d3c02b034d0d4e016835286a300b41a84355805a0d5204bc027012d024e0138092812b009c04a411980720462084c0290211028e01b80a2814f00dc05340a9806e02a20e0c03b03810d5e0168356820f00a40834373807a0dca1bac03d06e90dc601e837086f300f41bc4377807a0dda28cc4ed0a311b2e3d486ca8e3f1ea438f47338f521cca3afc7a90ec51a0e3da86828e371ed43b446e38f6a1b8a339c7770ce51c3e3bb870e8d231ddc34846998eee1a6238cc7770e351c363c8870c8d871e4436146ad8f221ab2350c7910d411c163c887188dc31c1437046d18e0a1b4239bc75f0e6d1d4e3c087748e8b1e043bf43438f320d0a39ac7990f2d1b763cc86dc8e271e6439a46f78dee1c4a38ec6f70e891c2e37b871c8d8b1d4c36246bf8ea61afa338c7a30ce11c1e3d1870a8cdf1e8433745cf8f1e173a344c78d0b9d1a0e3c385ce86871c1c1a140518d120142340c68300a119de3408050801319dc00446738ce6002233ac675001119c633880088deb1bd438287bf1f1d0af631382bc858b189c16242bf8c4e0afa161c627058518c631086308c6f188431b44bb8c4a12ea25fc625097d12de31284b68973189425c44bd8c4a12f2280c4eb0a013fc60208ff09f4316cc7d04f478c563d1a79fc0431e7d40f606a80989eff13cc7bf4f3d808a3cf27aac5b51ea93cde3168f369e5f07747974f2180623c82792c0311e4940ee03d8098838b010c0e241c78086071a0e4c0430391073602181cc871301141c44387808a0e1a1c2c04507090e2e022838a8cbb18ac32e465b8c56196a32fc62b0cbd196631586588cc318ac33041cb8086072a0d9c03303650b7631682dc813b00bc04e419f89f2067a1a6c4f70699044e0188112822300c4088410f8062043a05dc03f017514b627a852c9e1b00c478641238082048a092c0410249049e0208126816f00fc05b40b9807e02e204dc02f0135027e017809e82430104090411580620452286c4f30a19143e279850e8a5713d4295452989ea14a2293c4f50a4d06c601981b0837300cc0dc41b5806606d20dbc033036d0d9601a836486c700d41b14369806a0da21b3c03506cd0b5631682d485af18b416b42d98c5a0b6216dc62d05b50bf631082fc8a2313cc28846458c521912201c03f080540a631090289efb010c7be4f2b806a3caa666c20f04163332337c66f0011021605b8083010a15da81cc5351d21279e127825113cd40de2f680fb205d40d62b88205040640ce2f69031889a113c012502f8ae215bc0458f688b3f167c28c440381a2100c04280b8a05b00fc0218240a057161c0d282149387272426789c2a05318943118baa9c5701142484d119a2208747155027888e11ca812c3c90162022a811c141031d40860a182aea03f0f0420a501d802600540aa46398c4218e280dc4ed0b46406a7d8c4e90f4f)) (q (ReplayFast.packedGroup 6 0x94430a85c0a42b16642bf84230b71484e2f888f0a42307d4461520f8b8a17c42fa88f111ca130447488e1099e0ef4906c4b71ef61ef4257520b8942186a904c4cf11d1481e17188c2a3f747ec3dd520584d63bfc14c813b0221480e2be90bea403177c16d51ffa2b61ee2874c57d21d147f629b85010c321d7e3af8794a3f71d142dd4ef59dea19228fccf630c9143de31690f6a3ef3d8c2dc51f58bf618c28f9c42f086e034420c411b803e006408d9148a3e33ce48e651ef824a47b607a80f30bd947ae03c80cb013147a61b8869b8e161a6a8f3c0c3012a1a3c38283f506e1479623491cca3c7115c8f0c0e30211477e2ae856b07dd476e1f683dd0aed4766138820305b546ee1c78341020e46ec1a851cd82720442363c51503820ddc38586c6a397009c0638676a38b147c2428388a137007c00d815a9d8f04fc0668fa683731c1c1ab84fb037135de3058510952f1c2c358441788ae0d041a844118822105a1f2c5ab0cc109566bb8df71aee095484991c523b60f946f88f1d09be37d44f2d1cd0a850f9612a91c51aee476c12883e5237e472c7638df487cb09548e2824f23b635dc8498a971e5a17448e5824f23ba10dc12883e507be426c2a189e4a137476484d853aa3b3094412789e4952f0e2c21a91a100c6150c25982b723b22a5a8eec06500c6475a8edc06d00d635dc8eb51d99bea11dc6f551d7856e374a8eac0dd086d474e1f38436a3a3035c21a51cf80da473603484b2a39712cc8e4c1431ba547166bb91c5238e374a88cc0692231471e0f5853d056d47166bb8dc2a38704fc0c751c182e2105280fc5b1203d35de12a8d77233b05048dc8fc380ce063a6bbcd7704aa06248df8259233a093c12889dd09423f0c76a51bf8b660ca432f49e593ba279425085351dad46767338e6509be397a6bbc255212646dc2d88f2d0cbe17446bb8329031140e625184a1145d3b1e25089789aef036c8df824f207235dc1d991a70a8535de06d8d772372063c09f8e8c9aef036c035806d074a0ec40c682b71d8e3b540b78a9708fa35da81cc0db2072467421b503981b610ac1e090390a8614ec03481e90b22063428881711e32106281cc0db234e43042508a97a0722a5a8dfc0db235246f60c7813f1c7546ee37b86a6a373050425951b781b610d48cec06b031d3f4e7e984cb09a22a127e9ca93099a2a0a7e1c9dd0996277a12ad03f0c22197412a919d1fa6036c0b78435074a3f0a8ced19d04a2093c825903f236e3b444ec84cd13bd46de8ce8251049e412c81f842113b146ce78491af8df20cda12ad19d04aa46cc8d751b58b6e3b628d9cf1d236307bc6e951af84aa46748498df11bee3c7426f8df5235b0ed42a151ab82860ada67dc6a90f2109568ce825104aa093c81f842f079a46848d5843501a2035c67d8ccb00e6025c3458fe5014546ae1d283b10922452c6e951a180da019421a519d8c221974825903f2342466c8ce8e65076210d406d8dc2a343412c12c91a0814b01dc05251a981b2097c8d3c069031d4686849903f2096184432e8e671cbe370c21084df1cca46848d2c0d3204546860a08cd52342063c0c4806702d6364c0af8d3f234711a425a51a1828224d40c788e300ca072c0df8e1c9ecf15f47b3519f872a1a128cec49b1b863f4c06d816f086a0e94248519b81ba10d48ccc06d04bd465e2be85fd05e618ca8cac33d0b760fa63a286fe87b30f641f4857688d707bc883446188c211ac2f651918256038c08391912005464e13782b4a3231a8434b518f8a120d9a8c6c0f70bd9462e0718106a313065c0da51878a0e06d28c2c1dd0389460e2438124a303147c2a0517f81d604428bec5230a8545ee072815f020d45e603d809aa2ef14142a25175810e05528b9c073200602548b8c68d0d2945be082912d0231029e03980a6a2db11a4088516b80c612ca8b4c50508d60d9a8b3c079019602e28b2cedb1eb9172e2e591639eba458677782bc9e0740c48a4848f023e3c0a7b3cf670c6144ae7c3912aa2bf079c0d9515d84ca09ea3aec4cf0eb93e9e01a8fa6a2b71cd430c4ee789b23b9a23fc4a1099611fa8acc60d089211ca3b2c6830f251b2e365833489ff1d9427f515782760a3c15c515580ee400a8a9c13b053d454611a8330a29f01ac03682b6a28b01948a2514d80ca018c15c514b826a0ada8a4d0310925451e2ef85eb0925451603182b6a28701ac15b4f1987463c628a0c7350f71069e0c881a6a27f2fb413c8c34a27b0b8417782f1118d44ee11a80cf04ad44e677a84e4a26f09ac853c2db214e0b5a89ac13d022944ce7a88636a2631274081843b08b544be069809e824f04cc093512d8d3e1aaa895c5ad0aed44a603d8154a24f032c04f51258c0e0c0c13586450aca0b6a365c6cb0df5448e300912184ca447e081827ca23b0c940ff8f810bbe0b7288dc5f10c6941662fd9058a233018c12f511783fe0b7288ac75b09c9444e3ac84e2a22340d416a412381e2048a884c5b52211443e2b682dca21b18342f6510b8b5a442630983830a4d441e1da8544a20b06942ff8500a207181c3225101883a361287fc54d0c6543f60d2827aa1f710f425c50f98b660c9433050f784d640d479b50f5859a17b2879c6311ea21932878d03505b5431632e865f0bbe4312877c3c1212b16b484a50ed8c16142a875c555096d) (ReplayFast.packedGroup 6 0x38b23dac393071e391471f83b5003e00848c78509036a09bc8c987b4a6ab09dc0845353825600e49a2801907660ebc7218e3f23964b2c6675345a68a38b29a8c14125ad464e1d78021188a050c99e91692042464c14f9241269f14242a0534d8a2607229a5ce170a4207229a4c01901314b469688354a68f148c0e45345839e43046dc534388f2391a9a0c1c51c2d4cfe0af9318a67b050c99dc3b509654ce60af8ccf266f034c99ac3eb01354cce9968ccea663050c1da84b0a65f005400683ab1fb94cb61e6932b81a6026a994c4771c8d4c9e0698098a64b026c667518781ea007c8f68293230d4c8e0e48e16a643114422b83631c7d4c7e1a283a306c54c761f18430a637031c1e88094a63301d404a53178c224b3a98ac39106e14c4e0f7806ea6230504987c0cd03194c361e884651c7d4c2e05f83d107ee45ca091c16702454c2603980bf20054c1e8f58d02a60b03c40925303856e39da980c47d06e1205e77d9154902b205c40a806ea5ff16c432f52fd876212ca97dc0eb22d9467e01e919ea5f3003400a806ea5ef002c009806ea5eb3ce4088429385260a0c2f652f380c6019c259844709694bc68a69022a5df11941b15077807a0d0483b52ed876610da975c5ad0a513c861478f2080fb01f403f8576a5d314241b2518f875e463a973c22301454b960ee9258a5c70fd480152e180ca01b404d801d06c54ab601492aca5bf00a4097839d25594b761a0851506e54b6e0bb9070812f01cc1e88096a5b3111c24c52d7805e034c03752d5876210da969c38f06820dc41a892d18e0e1c5a967c5b10cc11e5e17083110f2d45961899164a59b0c5c77b8f5ca4e716c4939865e881b102c2068576847308bc11c8576a5970e340338709082e0f3404d52c988f60462963c20d012d3f460318fd0a2fb01a4035917c8543141c1504ff9820e3fe425252c58c82199a8b6c13d22d94b0e0e8819103554b06031806709614afe041822f01753c3e06e8f0ea57b00b41cc8fa4a5770eac1ef846f06c54ae603b80a2a56f0a54238927ca56b02047b452b3a27e31ea616c30f13452f866168c5904f22f82958c5b718394abe234813095d713cc27a853515d54ab67d286a3020d468e09e91a29f8701ac7e14fcf9f9e0d92098c13101d20442955c139031d4aa61948660a54f04e4069818ea28713d427981ef228615028a9c2b122a60ada952d1411f094a8e23783eb06d14a860098053013549d61489274a53f04ec94ec1eb056d4a6e03c80baa533308461184df18394a5e3578118a52b01ac94a496589e613d44b2529580da0ae2949c13902294a4608c8ffd09494a3e075811292cb14d429b8964a4c704c4931527589e613e493a4bad8a6a14dc5d6528d9e121b62945c01901354a2627e8c18a50f02b420a528589e613d429d5283899610fc25c4f2b89e613dc1b384c11e554a0627984f708ca0d9a835c4f309ea41ac6335009862a406c0df90088f971f2c3e6806ea4ff0f7c1d58364a4fb04ec08a527b875649e606b83e3086d49de3db86ed057d474e06b91d2a4eb079c0da44dd8c8e3fd426e4bf9991e328423d8bf8a4e705dc20c42af83de0aba938c4f309ea01ac034853ea4df01940c7526d88d244d2935c3bf097549a606e8434a4cf13642678b18a4bf2c5c2698b2099e700e492f8cf28d0f1a1c2525265833609d28c1c1372305498e074810ea4c3122c24685eca4bf00ec680925f2296342a92fc1e11a1549760f081c8a4b703a40988124a4b3064c0d852578446385a92ac1df03da14aa23fc43f08fd42162ef85d70a160d14842525384e2080c16a52518272043a927c52d20fe149a926c51103d2142a53cc423084229e2925c13d1e49433606d90cc9deb3bd42715249808200fc0c1524781b2408a922c3170c9a43643dc5243827e0ae2920c4f50c26443291fc3eb08e548f634c86b6a4770c0c881510d888e443290fc7930c3523960d288e4a00310fc4794fad89da3eb2479c6311e863eea477c5b104b91d1e3a3900091db3e447b28f6a91cf18c483786168c2b230c128825911d6185447384a111d2132c476919d1cc123b6461825104b223ac47384cb1b8122a628b861706d6126c2474615915223bc29a85970c2a487a454c8ed11e618442d5825d115148e61c1910b243a12642968ff103c648de00f81c4a46b1d147ad5233a0de186a918c7ad0e8a16e2476c8ed11d548761c18613091d482629b8616a0fb14dc30c48ed8b32482432487b70cf243a447887bf0cfa1eec3a286470cd623b416f88c304a20cf2476c5991e2223b429b921c9e5313d47944ebb9d7641f476a522f8f721cd430b522d9f8a1efc7ae4ef18c123bc2915c75f0a0148a63d592278e6a489629a8618a447185c83a8516a44316c4207521f8c321e6c3a2921d9ed6230a90dcf5d0aa60af2229c6dd0e6a1e2c13e84530c3548667b592138c32483e39a877ca40f094410a4f6b8b023daa865d1411eb923968ae82652195238613286828c2b23ac90986150b1e17cc47647c9861e401c3b6c76d066918562fa88e50982238447485f311da13cc2fb88dd241e23cc31585c70bde1f1c3e48615099a132c47188a911ce16c430884470cc217b412e830d04da09bc46f8f870aee07c490382bd1e121be4461921784a20cd230ac4230afe17147ea874d1f261d143aa88c309c2))) (q (q (ReplayFast.packedGroup 6 0x363404d8ccf02be01d40798e3f068639041a080f71c86105e1d88f3086870e9c91f40f381e600846218c45075a0d0c8f6846106ce182c15a4343891212ca07bcc43188a0f4498d868f0e1a0d4c1a884fb09fa11446fe81b505261224225409b9a7604bc7228db9009e04a40498e490032005400f92d7074e0eb41d88e411c7e390c1a0809b265a03dc38b870706a613ec27e81b31bf903de1a092dd06e64d3470b409b87e6391a049cd3b002a024c04d812f1b724dbc722409b81264d9c04d8d3b00524d140708015001a03dc72283b5232601bc25980bd0196035c23a8d031c860d0c3c88d6501e2121c6c68e4100ee0e4486a92e286871aac34f81070427114425a40f781264d9c04d8d3b01c2003401080f7020e1a8c387821306860f341f58e3f0732105c7208f1f07774d6c6dc43439a76026c9b38093004203dc9458213a68a038405e80d725be390a07bc45108ae38fc1d783eb06c5024e69d809b26ce333c282809306863914097850701c2041c35185d1268a11041dd92f91c8a04bc06380bf1b72390c681813301ee084c7204507a68a03841c683b326c24ab2220c0e1025e041c3519367268a02f41ddd2bd22ee38fa1a1d367268a038400a800d00420ed48b48e3f06863594095919300de02f49a592ac86870ed49b3934501c20054006813700de02f41a192ad071e48fc720434381e2363403a800d076a005409b806f009e36e47168f3126be033499e8e431a0611d42438e410682479a049cd3b18863114049812b025e35947228e2d26d247b2049cccf0a0a026c69d80e1002a00340108107012602f406380bf1b72390c68183b31e6201bc722813304263904203918101ed084e9ae8d6481ef00540068021080e046c1c24093999e141404d80e11a76041c35186910d3a1aa49b385071bfa00a49a28019002a003400f80211882310c62292ad071a4c841e692ef25be0e641c98e431c7e39041b18449232247b42f68d6501ee36349a380751c2e024c0c882130ce60eec1e987210686110408c5191988631142ef851f07120e1c93083f1080e3594681807323214bbe69d809b199e141499083cd26ce03849a292ad071a0084722935925de38fa9acc38d26970e5c9b15321a6ce03849a292ad071a041c3518691002a00340108c43188a025403a80731b1a340c07880f901ee35942f693211c8a471472083911c8603449ac532181c24d14956838d020e008496f935d1c86390420391818a3e0e1a282d367013634ec0149345002a008422885051c8a04bc22b8e3f075e0d8c1e683df1c86031c1ce86810d1a02540398e2d1a063b1c6dc450588a214123dac143055d14161da930d1b71026e2838dfd1a761ed42288101020636e404d8ccf02be363407880f901ee35948c085051c8a4c360a084b48a0b460401c845100524d1400f80211886311422b93211c7e0f7c1b38e4309f61414063839d0bda1a0435d92c32695026e00c801501a6026c9b78e4508ae4c329b7c3b526a14db623a844aa6d7035c04c535388ae4c84986c3eb1c7d1ed63da8db8a31f0ac471647b59a761ed48c38d65025600a49a28c43188a463c6c680f901ee4d4c667935b25f202f406d8e4326d6391425a84b308ce4c3423285ed1c7e12141cb90771c814dae06d8e43017a04ac01c8029268a03841ce8fa50d460424921c277248638b29adc13f1c594d4e00c9326a31f00640af9327199d461e00a80f11b1a057c6dc8ccf02664b5a3dac067071a0ea41d983b5075e39047218e451c7e04bc8c087b51ac946061da8e45025e0ea4720838d01c24d6c9a947b580524d1400c80f11b1a057c66791eb0136340c1e6936a8a0f34ec0149345003200542838d6501e236343da8db90266461c8c7918102be333c96b80d323d6026c1f393390752340c1e68e431c7e39049b5c0c320ed463e099802108a2463c71f84571c8a46ee1da84b4a30334ec2838d65230e4d9c6dc81330f6a4d140708019002a00348c092ad1c7e02f40378f1f0766390472191bb018e0f349925187988631140978e451c5a461c9b4c48926794d9e00f9366a303141c6b28db902661ed469d934501c200546218c4523023e9c72080bd007a4ab2983d307199d4d9e01e803b1c824d1c70b47b58a0e35946218c45071a1ed472091811c7e0e647229365826e48fe24384b28a0f310c622923f1c820ea48c08e3f0a0e0e641cb8e4526c7390c6dc8f318282036c97c4507a47e39041d4801f0042141c8e2936300c64d940d881b304de3cc29b2c019002a003400f8c43188a4cf4818829305694d8e00691931e3d141e00f8e450a0e06c29afc06325ae036c66783d11c85141e9b185071a763114621923f1c82460471f812b007200a49a2800d04ee09bc8f1829b0d464d7c7d25363988a310c91f8e41230238fc69d812b007200a49a2801f036a09dc8f186a31f4a38b4006935f817a3c7c09f8db8a2b3006400a800d003e45628c0c3a900320054006801f0042463c2848449036a09bc30691810bd948fe69d812b007200a49a280e100320054006801f00421ed49ab8e4526be38fc1d7918f0a124ba42288449036a09dc3068109247e1a8c1ef8ccf1f4a4d860638e42a6bf04ac070801f0682115c9ae91e304ee06d427d835526b61c229aec0e10d3a4d6e35492c8a6b3464c0375357a3260adc71651938286) (ReplayFast.packedGroup 6 0x4afe177824b03e640aa95ec2f105de2332956c30f1cd54a6e17386330f4a3c241898fbd0aa61eca909c01b003e0552882c5a7049e3bdc7c7475fa42616ea2c3c5870bfe14dc30c875f22091b4636887b0a4cf14c480d512b89ea44aa878c62d21e144463169110a13f15f484f525f8afa1eca616c31718591b1e1ca86c6a157134c85550358c5a40d2386c57d0e191a8e2be86a2a35b499c92f411b80ba046a872c0e921c927960f791ac8b970ed44f2454f8a9e172a3d1c59d0f45464e1349192a32316ac8c850ed872643b267dc04119f5000e0618002a51b03149635281825a4b2204bc0c3012d45ce05f91729d8f07bc763516983d245a2937c14125f945660859158a4870ebc974523f8c2243e20d3c1d1034d3eb62d08faca45b07940d9479182561e423b4c0310ed1237e30a88dea3cf04e48bf51e3819e4afa679c03719e5472e065929aa38b0eb494043e58c1e0f92841c3a321053cf61d18f3c9e5f00cc797519f8b6a02d41234f45863a48b47a2519383ea0c7415e51918c1e493a8c2c2e1049e46128c6c2f3049e3e2c8cb509fa13e3d72720c26f1c81462e2c08a32a30f191c3354ff9825e3fe28c2c3110eda1e5a8c0c147097545e62a584baa2c7151c2a691628ca307ac328429583ca06c209dc13b022a0a5497a40ef86c603bc1b3517781ae027a8b5c6090a1d12c61d884b09a330b8468c5169875e4d3a876c47707e60dc2295c6130a551a1601c812d0d09435e0d890ed03654356036806704c102a61fb80a8a153158c20a507783d6446415b504f81aa40ea7eec56d0aea10627d2c0db031d3cc606b83e722f13c7e0ce82069e1f036c8114ef183da3c3a762c089010e15da722c3df08ca4c7a721c0db086d390613680249c7f07b42a24e17804606ca6fec1932309359606884309a33099c3cb928d04f933ee0998fdc988b18b485447c9a0de41a23bbc2e30f911c86136826f1f0d021611c80cf01091c3e1dc83d28e1b09447c88f650b791a8e12785ba8d2341e413290d68a0f18ac2d986590bb615da122c06722d508f6122856d047908a62ce82288a0b1edc37690d088c313dc279836688830334827441781a640ea1ddcd191d9a0fd47624357872e0d041f9930086a304ac8c5434786c64c7c1a3840e816f02e405b83f104321b1a0dac38525d60e22082c0f9231903ce03980f2800300046dc40f78b223bc2000c00101eb01a493740f3817e0252077c5910a1903b61a09314814f00b41cb8fa4800300046dc409b88ea12ca049c3a700dd000e03b92e28003000407780ed002a00846218c450272000c721809325f24b5c667809b073e0e5c1ce83911c9238fc7228e4122d247142f6409b81d636340748d65019a340c03a8027017a00e49a2809b1c824b8c34b8685025a468c722409b81d636340748d65004e00e49a280e10042468c722812d0cee3f94354915502320fc423a83848127019c95580008007000409c80e91aca038400a800d003e105c06d932f1c8a01bc71f812d071a0ecc1d28e491c8211ec1a092c90d5e1c640794001a68a038400c8015001a34ec01480931c92026c9ab8e450742029c0788d8d01ea36e409980011c86036c997806f1c7e0e9422b8e41007a41dc95683cd02be4c92000c0a71b7204cc9ab8e451a76000422b8e3f000600f401b8e411a060e8c06692f8800734ec0708019014e03c46c68db926ae391400084571c7e4ce404d80931c920e849a280f500523e94351810504ee1ddc71640019b7203d405380f11b1a024c72493571c8a0e8404d8d3b00524d140708019003e00048c3815f00ce333c99591eb266a0f346818e3f006e3e9434086a30e0e06d40844001814e36e409980f5012639249ab8e450742026c69d934501c2006400a800d255a041c01e80370002000c3518e411a061a4438780cd00de0e8c71f931b26660d4207ac0a726ae391469d80f508ae38fc6dc80bd003204cc997933501ed03d605e80a7002a00341ab83bb01ea390405380f11b1a024c72493571c8a0e8404d8d3b0032007c1d58e3f0682110466792cb0e2a1184079c0f306e911869ab8e4501ea4ca47204441817a02fc8bd8db91a061a740b680b90e2a0fc499483708777390c06380c3260d03d69ab8e451a76008407a845108ae38fc1d1931f26a60f7c07bd361199d03d605380f11b1a026c69d80e101ee041c8bd9187199e47ac1d280f481ef02f40538015001a03dc71f83a306af01bc09a8e2c81ef36e4351870f014e02f40498e4926ae39141d0801902664be41d28e43018e333c996853706ad03ce28985152645029e6b28039012639249ab8e450742026c69d8029268a007c0798e4108f636e41dd8e3f01ee02f406980cd01b6467c33b8ccf1a06390c34b871507ea029c1bb82190a2a4d021ddd3571c8a026c69d935d2486478a07bc0f71c860d0e1d583df086d03de0498e4926ae391404d8d3b00720e849a28019266a333c67d91ca81e735940498e4926ae39141d0809b1a7603cc1d283a31c8638fc22b934301ed06d61ab827709f613f40da8dfc81ef391c26f84a519f61cf2079cd6501e600e40498e4926ae39141d0809b1a7600a49a28015001a1abc7d280bd077601ba07ace430186340a079cd6526ae391404d80e12686046204dc0931c9234ec00f8129009e04ac0978db91aca391471680f101ea)) (q (ReplayFast.packedGroup 6 0x4e3a366cec5274514669c688d2854719b430393f90b261144151895316420c0c135814b153a290412c824f0b020bd40f98001240a068410a86cd0a3243621a5c16519710a8e33693f90b260d2c32082a3093e444458c86110bea26749f58a6f062a4dfc59385ab140a0bd49fb90c2a22319b432086070b2609ac0a582590a3309ac24f85f52596146412882f51c5a36e4414d145238514660a5862b105228ec4f08611222243c4127937f0cae0c9c0c48c0f149a4764762810526ae493a151c6070bea502486c86fd0c361e6c3ca876f281a503ca018335164e165c29a939305461462a07c2511409503617a8a04a81309ac0a59409281a436437e540d867a502e128824f13c15026135814b280f09ac21e86250bea186c3ca8f730e66116c07e8161053e42ec25e81e71bfa0adc8608555028604d43c48db3054e3572a02c2591b71500e2fa861b0f3e19f49da83348697181c31585f50fb21f6c48a830304d6052c4759403093e2524308911121e240d432b832724264dfc4af84f51e360d2c2bb540384d6052c47585f50c360c549bf879b12be16ac307876d11a54e9e811814100ce12d29aec5f512a62b7c1729185274e2a74370879f26ba2e5c9f589c0a7fb17d49fe89f2a8031d0c48053ff8bea2ad448a93fd91c2099417886d9223d4fee82390faa6cf4d9c19e53f988a2130a041c08308314fde3b686fe8e871d0c30d53f5a71a29023a3c421099a1d1c80b4765828206323a1c8e10f25052e192905e8293128c21e85f5061e09a43b290d90aae1554377874b058a1e040a4814b0e851d9631382690eca186a9f9c5ab0a4d4fc61278ef2a7df187c9f6c79f0d2719f419d45018bea14dc2bd861f0f361e5434987330a02116c0d080fd053d1d0e21e85f5061e09a430d87950f261ccc99a86e308ba116c27784f105560ab401d867102561d0a9f5c61125514fa63a2875aa65b165c29a932ca7cf180c9f2c58f0a214f8e127859d0b794f8601a80330a214f7e19292eaa7a318442475017899a405a954c5b3255143662fa90d89dc3127c77093d108b1430e18a90c2a70707cc1259382a7bb01f404e454985ce188418782690a914f6e16e82d904d60c2a9ecc31511bd4f5e2c883eea7ab0c5455053d38b6a10529e8c52f069e142a9e7c1ff06460b629e6c26b264508ae01d803704553efe7df8f90a797051c9d553c980860114296537d8b2e4df20cfc1a1033d4f1e9e287ab0c694f1613284528eeb0c543ba460b8c1631123bac1bf0ee94f0e0a281f105b94f062cb85350a314ede7c88f89276d4efe2be91f4a77b183c87c445d805200b422e53bb94ce29ac8858a72a7730c9c1f253b785ee485a9dac30d07c94ece0a382e5275d4ec638d85baa0170084011900a8e1f107c38742c1828e0c440fc82c0a27744ec0bd53af861e4342770c5f51dc14cb69968f6aa75b14f408a53ab897a4ea62ac82c0a6bb17d49ae53938bea4e4a9cec59b27394e9e133911ea74b006408853a3820a056a9d0c06b00d215128fec1a523f94e7e2bd85370b714e7620f85b8a71f43449c786ef097a15543c5539b828e2712956c2e125594e6619483e4a72f16ac307876d8b3a1b5c3a287750eda3daa9cac6d70e8a08942dd876d8376437215ec1f9049e1db415e539389da4cd29c8c5ab0c1e14a29c7c6270e961d443c58fc50aae0b12229c5f508a50d8e1d68362a71b09443bb538ba36643429c4c1bb0a514e1e17282e311b14e168f5817ea70702442c682169a7b34f46c7815f19a1402629a9008a7030efc25f47498b361d229bfc1bf26714df629a85baa6f70bd44c1450d8c1614329bcc2ef1c59445e1929116a6ef106c3a285bca6eb09cc08982b11a8147f62bd91fca6e70ef425e53719a8239c422b8e6ca6df0f047cb536981aa027a9b3c67d0f3d3bce2ce85ba84fb1e5436d827c8a1b16442858ef30a193dbe00e8f6ea6c70c8c97553619afa058c65e535f8a1a143c1d183450b220d8a9aec49f0c354d6e29781a10a194d2e128934aa6b319041855357808a0e040125119a2323ea298dc58103e614d498d471b8e361de23b3c5330ecd2ee629a8bb8a6a710f425e534f808200fc0c0534787524cf2816c4590e6e1e7430d4f6d81ba098229cc4f30b5e15dc816853904c2016c02980ab048e4d1c0e18f6c8a7314e40f2850ca05b13cc2d78577205a08fc9729347038614442f6803506954d362c081f326354d2e12789e8a68f4b94290850ca68b3cd47f88498a68709c490982dca683010c7ec533da49a150c28553398b2e14d428c90750c3103be01080eea66b189421e8788a66714347748510a65f14d43af532da41e185a994c2b7053948662cb853524313bce0d68ef2a64b144492681b09f2f16d47cb532383fe0c8c16e507b998210fc26c907b0f6d4c8603d809ca6373dac98ac7710ef14c1e17182e511994c06135930101d63bfc8af829aa60309ac90281b300d2079c088829a8dd30aac11286d70dd14bf60dd8224a5df14bc2dd52eb83fe3cda36ac5a3049e1b52974c24f23f54b8e0568410a5bb14dc35145539db63c247ae85531f791a8e2ce86a2a59700cc02f803100ba0adc14b5153a2a60a628c8c025008a46421a4c023069246428ecd21323b14b2629b9267a3fe3d7a36ac1bf0daa499a8fdc5990af63d7c29b91faa58f166417782512599) (ReplayFast.packedGroup 6 0x19347ae85950aee0f0455b832318c1472e07e866a8f4326443d0832323331904740511986760ac407e9118a24303f45d3843d0c4a03f419d8ae922220ac42fa919912c6448436c88e10c8231928ccc0fd06762ba415885f518ae238436c912112c544663358e769ddf0bdc17a8960867703f4888859306761ce6335923a8a733bbc9d7433b867614e4303859301fa114c16f866b0c89114e229833b062e153c50244538676114c29cc5f50a722ca448a82f9223114e62fa9199087a14e439c519984d20c4c4a98ba505ca458e8b1929aa23318d488bc7a51db63f0219dc0fd1656258c19d8ba68a7317d429c511188a21312819c5a71eb931862d38c60a05b166492f491985f218d23d0c90113e6297448c87a09f3b0bbc3d046cb85de4afc12586ca8a9f094477b8f5e88a70c4c1708f5f0f6e1efc7b986ed0cfa114c56f843d12021c0c9e544538dda3dcc07e866b0b26181c32282df08a610f49d58147242e234a229d21714810b86189862304ce0b842a784530dde1ee490d454f8aae153a7cdc6411b0136ce18c8a6e9abb06040be8081017531862d28a868c3f187c57382ef149d307e2d3831905f2497a55bc9cb1382136c4d748e99d523a6c22b8d4a91bb162c17b87b28fb70eb425a444d8926124422683868fb3472c0bd47d586222a9a32dc62b0b663e72153c067233103f607e82a70cb61f54312843d056231949ff8fa104b2502c71d47d581fa114456f89530206290412882b11a924eb471d465b854e4e3c9ae42a781fa17d422893f7098a164c91d86070c8a0b7c502899d0cb629bc153831526fe1bfc9cb8b268cb716cc19485f50cb63f243088b271632127c9964739a222258239bc3270cb91c0e17082e51201187e17c82f312010b3e16785768a7310f42a444258c220972153d0c314dd0a8e17b90c284fb17d4816414b87820fba07fd2330c6903f69fc80fd02960a8c336827d01fe128c2fa8501054e17d44f5825105ea4cb4a018ab684fb03fc251866d04b217d4158827d04a20bd43208e2c84fb50244e940ff894617d408182f101fe173413e861a87b7051c9fd40ff894617d408182f108b61ce438987370cfa1d643ce80ff09d10a8e251866d0b2617d415188ff11a247f44aa860307b6234499689570b5623fc8fe895509e61f543eb862b271a244c19281ff0aee3f3445b8539222d0f6e468932d12ae183c2d5842511d10a8e336859305460f6c21e8625094617d41588501227a0c1462b87428a0319047ca43db887a189425185f504b214048c288c304a20f6a280c43d0c4a128c2fa88df049e0f6e1588c3f0e850a8e3a384a30c5617d447c88c504a24cb44828f29054607fc3bb88f485472314996890509ea18ac47c88dd26fe0c5430d85b10782093c2ce93ef120a1e6c2bb852f0c1e14a436b81f125f9052e07e866d08a2052c4a98adf26ba040c1788b2107b611443368adf12a6040c1788a4104a2096415143db864a07fc320937505a90a8e32082a2829710f42fa935702950cee2fa843d2221052e07e814b27f10a8e716927d223234ea0a5c4510bea19b4312843d0296127c151849b0b2618ac48c850104b214f42d981150c820ac462c833b26e207fc1ed85768a03246430f433b856210f43128ab527fe0bc462b42a3922a252430889010fb61f642c9862b05620994469825105de47f44ae84f30c060cec2d9832503fe4fac2bb934305450cee46988eb04b2430c61f870285470f147e6903282970a8c3368593067619042d982b1123210f4312862b08a214047388c5718b214f49ff84b5029607fc02c80611f35246617a82f113e50cee19d866c8c3f1904280c2b1087a189462b8e2d04a24ff219dc2b10bea1144320833b08bb040c1788d412526371219dd40914b90a8e21e86250bea11444698251265a257c158940118c230fc840853d096903f69fc82a301fa0cec213c5f50946109c153c2e5061e0a9c30d4427a71a234219dc0fd094617d4336842706764f7c501861b04a20bd49b3433b8c361e7c33e833b13be11661288c1e8677093c18a833a884f19b4489830304d6052c30a88d1265a255c2d5860f084b186c18a876d0f350a9e3cf81018cfa0cda07ec14901f903fe19e85b70c3d03f648c866d0c0e164c15385b327be128c2fa861b0f3a19ec27184cb0f3e19f407e82df066e0cf418682510cc2184450040fd887a128c31285f50c361e543ce879f1ee61ccc33d867d08ba116c27484e301fa03fc0808425084e132c22c82630bbe1e243308555061a12f40b0833688b30a6c14f91c703ce430415b8143026a36fc6ae82530072415408c42a78cda128c153864104d6098c21e86250bea186c3ca8f730e661e2422d845909d615541a79413097a35dc0b0828318ad0a9e2518607280e190421e85f50a020a9ca094c1f85ea0cf2153c43d0bea186c3ca873308b6116407e834f05360a7c9268dfd056e43040a18135183e36cc6ae82a72669501e30383030e8e128c2fa861b280e1e743cf867b0cfa138c19e833709960944127830d13ba4c5c4ec541394e2502630d8315049e4fb248cc747094619b42fa940927be2434463932d1232183ca08c8ad281f0ca496753df86064f7aa04c8df049e128c2fa831527da186a151c2a327ef4e3c9fa53938a7a3cea9c7c43d0bea4d5e28c911185ca051c313830f04d2)))) (q (q (q (ReplayFast.packedGroup 6 0x111c08b8a098efe282208bc7ab0f4a3fa439a8f930c363eec24d85cd022d1dc6584877107822bf459182211662428c59384cf084644e4324477196120884598877121462c8c5048581165a29cc7cb841b164e133c32492350f752cb62c0864b064209343dd91fb0e8a2cb42dd85bd0a5e411457e8423164d1dc658990a30ee22c9c18b8f5d0f721cd43b9477184422cc2392c4cf1de91a4e7e082f92265139e33c86368443184434992cf16122c9c2738afd085e15fc1dc8611259e2c2421093eb14e6428c9f1877916461c9431284cd1d6232541fe82210ee1139e30892cf16122c9c21093eb14e6428c273857b165a2c8c266824f09ca1d6c3ab87451ee616fc80b852f208a2c4a273c611259e2c24593842127d629cc8518b23077e13349f1877b0ef21e0c7b987250cf6405c1fd8b1306d6111c27393d08d272c9c9f5830d04aa1a4c57e866d14e6093c8ae84c1162545769f687728d274fac539824f061a428c2bf84230b7a1a4c3c250a38b32167459893eb14e542562679029a14612ea051c073014531961d68035007e033c3284af19cca34fc22b8e5495db37946fa84571a652b962fb86dd0e6a45749ad91ae8db704e4792445d890a104213ec6c50bea117416f86db157627e413e852f0c321e543cf8f730cfa430c53180fd067a264c1248f55266909f636d8ae508ba0ac413e86411d2109f6576858f0c06142c1a780fd094609f421e8ae295db14dc57646db95ca117416f85f50562099436d852f18ca2bc48ae88db034206947ac896698cb1b843cf8a468db717d430c87950db60994578909495cb17d45728af3121224643d58735148d2b96572826508ba199c16f85f50562189421e8c6512da2bc49a186d898cb18942fa8c65278d2b96333845d05be0ac42fa8bab12b640a448c8c6515c94cd657190171599117622e83cd27f12bc6178911e88bb0ac422e8af1266a03f2472c2ef11c94cd63b9879504ca17d484ac95b266a19ac6324af192121176158845d158e03f425187730f2a1e747b9867b09d2106c571901728562b3456e899307823e5c84a8a63278a2bc222ec45108b950ae265849f0f3a19ec2715429813a4c8410282daa84f0064031810e8d6f137c73746738ce61adc0a650ad83fe42b2a12c43f09ae3eeaa0ec14724d7133493546fb8a5e3d62362d41d0aa6464c18783370df61bb480386c51491508e6e994218c823712a0fc47908f612fc2a88516a83b154c9c688daa3270b948c9541b8a5e46ba87fc2e721fd3efe7df9006a83317c430d879521ff1bb433c90ff1f794e1e1739386a5d30c6497440a9818602a208dc0550235182e279860aa82f184432e4ec7807e3b1a348c5fd0d2102de0ea80b6a82b019421b541380ca15127f1d00f1fc64bf22adc1f90ab6403aa04c3b1086148460fc9210a7e7183c9f954078cb23c8c32e535f9bfa4d7a21dc7130e6a10eaa01c58f27c1500629b93eea7ff024451653fd80c610c2859c06721654fee05a8f0aa41f15ec29b8b37241e4fba9fbc75709c14fbe2cd84210b714f2e2cb85b8a78b14d497e90751ec14eb631586110bda126479a8137273f47b4090516f869e14bc828474981c645ba213c57f0e9105260a4842701f94e5e2cd8421273d05260a480fca3270b8c46d50698c26464a2a9c31d1ebe1ee439a8553148f1dcc07e45538f6e1bb48038a470f7e19f47b9831d0aa617149d688cd11a6130483488c88aa71edc3769007148e1efc33e87b90e6a154c18e86470cd63c449cb93ad85ca0cda9cbd07d11a943463358f1096fb2e142508b7c948f291c17390d0948f1edc3769007270e291c46c46c585ca1b129c7c34506c91dce2fa8772a71317247ea5383884216f29bac5990b713c0626a8f00a523133c8795209825a4a428d7c5f70c312cde2f99208957b10842118b368353108c55e4191832206a28b1c4a109c143462f89162a0d323442678fd49f5b14d47d646c5828e43422a9c2df063a154c8d741a98d8a1afc0e0906903514dc62e484bca6cf128c07e519387061262523c31d21a2464c0a38a46a2c709a418e9162a6bb184c2d78528a6af058c665443b8bea10ea17dc2fb27051e8e29a81bf0f4545d62d5860f271143ae2b8856d0c5a1094308810522e9422e135829f01d648127a2c1f51e891e2e1dc85b921160fea055c0650156418237ac7ab0f4a1e2c7c990ea858b1bd4162509f8b32427a90dc1f924354d0e63288e0a65b0c0c79b856524754bf60df93c08f0f14d428b44338f0e10cc66050f78c0e0c0c87b4ee19d8a056a21dc43b1dc14a6e2c0857f142d497e05a85b51f2e15d412152338142091a90dc5a907721dc28fec0b5030126f626c89bca39719b47e451218afa18c2888d111158944663208e6ea223107c56550e38c2217b27c4cefb20053dc614385ec9ddf19b432e4edf83e6092c87142a39f120a8a08bc2ad022e124a4aeceef12b9318637e90c295cb4f143d54ab58c2643c24aeca4f05f2234a3d0cf711dbd03f607e93f888a707ac860433b85f20b9459442c981a6470a07ed111067603f42fa82c905be114c18b87a105e219ac78892c912b91e8607e833b22220b24229831705be17d43358f1125922b92381c7031569114e57482f112c50b2688885930c520cec15880fd08a64484311831722321e848e58c6718ca3a049e282c90f72) (ReplayFast.packedGroup 6 0x11bc230806725552f26658945b193d2f1e60c80a118022fe45f2856f24fe159c2098bc9178d2f3602a818e9793306493f91c517ce057c5e58bc9180a2f325f3cc1924fe47145f38beb17d230161fa8c0497cb30048e285db0bce123a5e3cbc702be2f92600d27f17ff159c2b784f516d52fe660c927f180202845ff83f517f1301623b84df16c92fe65ff856f183249fc2b384131802471460285db0bce2fe42479487180d2fe626f8c0696d7105479e4b6798322d8e06983eb013d17e62fc8c1a89bb2d8c26e45f9814230642b3856f09ea49fc20a8f3d0bf2322c64b83f5191d17e660c91c509ea3cf42f385db091e048c5f984f316ce2da45b28533183247142f385db09ea3cf424784f316ce49fc27b8bf9075e3f3c5b584ff8bf213fa5fccca91936137c6514bf7993e32b426f8ca497e72fe45fb847708f22fca5fbcc8d08fa2fda091c1330245306e0508c190bb6159c2b785e709ea308c93f8415183a3cf41fb8c1b238a308494c848f290f11dc5b2548581a6061aa41c53b2561520632084c6a8ff059c0c34c8b87ee0fe4645547da47a053aa3dc4f309ea2eb29d2d3a5013151e613b9262a8e30f9c8bb545d82723e928a1c03f22854e6e1f384c2a5b705b49874c5ba6ce129260ccc1918b53df60ef82331ef9311e11a82589833306462380db2385321611a92da99070ec425a4c47a736311c6428c82a737114c60c529d8d0a1a5a642c4f309ea16dc29d8c84826b04d494e4fd9a736010c2b3857106463f649cdc5e928e1450e01884f909ee020407580249e570b2c1834c63a73623025dccbb9250a51746314bb9a29e2ee47959142a8ef1b1448e45158a2a306a8a1d1430cce5174658527f89e613dc93f4515981a1454612547583ce13e427981b2a8e351c4991515f8d8a2c525dcc4f909e6457c5dc547383d63db25dcc66b1771321e147927c986f32c464384fd186d32066408c249773450c6588c87186e13f45dc547182a2054c7b4546f876a51b60f69160a8d7303c1058c1498e713cc27a81ef28d531b65e28c6d07a231caa35c3af0a8151a65de8c0f041a302a80ad01517bd519e02f805b04ad51961a78472a51311b4a2f4c81a512302a628cc8b19020f445e34bd1986e31441068bd0a06f176c2f385e90bc2174c0b7816b206d518e2cb88eca8c3077c130545f875a1182a2ec537177313cc27a8bb8a8b716dc628545989e613e491652b1984a4ac460752b581e24ad2a2bc9670a6625aaa2ac535139d514e07e8b928e9f0ec43a754518afa3dda60fc5f1183d36be6d78ccb041a370aa27c319049e394aa26ce5f1c26083467450a98aba42a282ac39b20a90d1e1d78346a43f133c2fa9367211e487aa25c5f1213d3b0e68b83f91d853b267688ec907ea346a9fbc5b10782106220ec4cd083a4fdc7b986791faa17142c45449898212d2a23c05500b212caa22c5ab0c1e4f22a17cf97285e4fea933c5f10afa1664a22926706661d7a933c5f124cd51162be85f122b618da1f4c24f07d24f8aa21d04d16122c92a20c3a72306121c0108384a87f0c5c802503385ee162c18c9133206550f602080450931067e0dd819ea68b177c9a25057a0ae400aa1dc6410cd950e61fb917281270114049543787e2134420e842f1d9948ce0dd9232a86b45348e145a3899e12ba18dc5a306351ece2d387b2a8670c0c9755431887e4e029e9c3c127a550be1d28388a85b092411e526589ea184c1c185ad20d217b429691ed24c94fb61e480b1083142c60a390b0a78f1dfc3d28f09200d18e631c82c2a2c313d427985409ebb0c4c3d9c7b31eba171c8b053af863a3d7a741c147275d0c6e18d900f037e3a0c11253c584e2080c16e535f8c0e0a7c14d81e7218116862d8866d0cbd146e2d0851aa6b70c9c33553438cd64cd632286050985463618a918ca65305f40408180a50f10b49434ff39fea3fca80bc60700be00cc018805d265104ee303829902760a7a0d6c1ad1e5f3cbc29690170a514c4e128896ea593108c2bf93e2a54b183c2d592a527e50fa61f48338a54b4d7c294524f85ce506290dcf6527dd46ce33682549f7b0b948d98fbc8c1b189c90d44ff8b0613fc84e46078c0e1834262444182d21102582c5531609488e2999222a4730c5c952861889930f34264515ba2b61eaa714c1bf1c5148d62a98b10a3ff032406382169dcf14dc77351fb862e4b22847cf93211d45762579141166d102e2ba840b048d3a4e7498e0ca20b0c5c84f50a38b0623ca1bfc37f249d0a8e1518f90a08f3d0c48c5017875207a42a24f018cda424a77ac5ad2471239e2be853511cd3b9e8ff84ae964f05244894b23849e109a58dc0d904c1267e1d99312822f045c4cf4afd877a41ea08bcb27022e2c6c2508afd1646132c823904c962709442134afd9646045c58d8afd16263ac6a1587729613134c2574afd95fa2c22598c31922092cbe3aa84e2965b10842be84e10f4e18c2584cb2f0be22c9c08b8b1b0942186c3ca86790c6217c459381171636128430d87951ee6152c3c08b2294e70c5419b4771887e135c4794221887e3b9a08bcb2704422cc408b8b2f0ee2135485186490f6e3dcc5919017162629cc57ec4c115f929ce26a864914131ef433d8f00822f045c59890a30ee2135432487b70cf2282208bc62f0ee2184477785f1061a2c8c26690631626)) (q (ReplayFast.packedGroup 6 0x57415a889d056e382a15ac15d006603dc15a853711210ad6008815d006603dc15a8385006603dc0c843858be200441c28583062e4a421c2c01128a221aa15ac52f006603dc0c882210a6e220488585351135064629b888a82bb00cc02f806101ee1514260801102ba225c5b5888e82bb499c008c1910022057442f84c1006603dc44f85f3114a0e148ad912082bb0644008805f00c210c45ed8545070a057413b805d006200cc02f82b51c12351c74882790c8239d20aec19100220572218c191002222942f8838522b616221c2c05d00b600cc01a805f00c214bc29b916b114105765f28848802300441c2940f1012017402d800d001610c423f8447100a20042508be9031a05743e0884f1b0d11fe0188035086200441c2940f101211cc2f786070c1218143f9880b1022160c31887ab0e6a11fc772880088ff503c02e800d20d910c60088385281e01740068061093612cc223923f0fea0484927906909322044406836b17b6202c2f9859724450e1602e8031006a01845f34011870a00443fd84470bba00cc23f886910c22194265904310aa03dc218447f8ff6177423f92a910a6202223fc385002217c43fd844700661cec43f888908fe410c07b88588e770e14008873b0ff600d42f885dd006610c48b585110a5e15e490d86308ff71cec1c2801100ba00c401a806108e6126c25993eb0ff620242f8885316591fe618492ca8e770e1400885d10c1210c223fc87f111221a4448843f214510c695487fb1012202c2c1909d0f5a1d14a00438597b60e14402888910ca222c9f5887d0942483a1c2c05d00b600340058061070a1fec404818d17d2057426087c10ff210c44279100870b181402e8031006a01849f584b308e61774954401180220184408889710de4fac1c288850942223ca12874b0e761cd423f836f11464fcc297861c97df3c14a124beb9b5a09e46e24be980ba00c401a806121f22f9e2e885dd0c2212cc2394853899a2012427c1470fe906465f3819110a51ffe05a8fdd233d06465f38191001a002c0ad419197ce064442791bf0ffd213e8df81490fe906465f3819101fa2f9c0c8805f00c2213c3d593bf17d2151427d884c97d32f9c0c8884f0f564efc02e8061096a128c426853700ba017c15b8e8a909f064439a8f610a6e4294426c1490dcb213c5ed88508d4b14d47b0419183220ca43ff4191909a086402e8031005e00cc02f8269061e0adc66c8e051a86365c5f4887905ce50642f890ff025e3efc372879522f60aac35281d103212fa602f806117b621dc2a285371cfd2f9e43d85b3064a07fc02e805b00be01841f28f13047e016c02f826090f721ec5f2827c90a721ec0a4885297cb405c362826b10a52f765ee888909aa219242bc859099e215a5eec4cf09b621a2473d36711cd2f6e3019402848f010c01f85750ad6091a5ebc3a3271d2f560a88273264503be034806d022a044430380ee97a718a43168306979703f449f4bc78a5e2e36885811696d7133c76c4b67876651b25b1c34106e12bae0f78fa6926724ec4a1836f1255238e1ce84291fb612923a4c05722c11a3e5c7853317190d9607e8ad2834f154c48841a3834e068c1b28c190bb6159c27984f71f863f3c333818902e219821b4c53715d5068e60c81a3034e0da493f868f027e2f5a347cbdb17ba063c06c85b717a91a16073920886d330640d1836918e62f5a1b4c1a7019a49c40c741a7834630645e981a718e630420d3d27f184a1d2460581d9005600fc01a84f509f230741cf88e3251230844998c0f182203241b486bd0d0a2fbc0748f6900f251a492e8c0d28f2069a1b4d14317f61a3c27984f708de4a8c1b48bbd079a01d4946493391c64a7c60848e3984a30741cf8bdf11c62ef406392b1126604bc6088c65184124ce3a48c0b1efa303401d8c2503b200ac01a84f309ee1a04346869f16c62fec99f893322f52d8e7be8c0d019e00fc95a8bef0552321460b493388a20f341b448e387d6449a3a4d4751821127e0f78f3286cb306424f9285238a32c45fb947a83470d940d18c19093e13d41f88f3d09e614ec4b28c9b07ea32422fcc5530fa1127e93f8c18892b04ac3a443af87e2135455b41a386ca068c1d744138ace15bc20a43af983249fc0508c190ace15bc27a8b6b0ade159c050841309e6306424a83af09ea150405085670ae207b40f18c491876090410e88e2892b02842b3856f17fe104c64884f309ea12520d1c365014230642b3856f09e613d41b581a3250a49fc2098c9b092b24d4299893283470dac1b280a10ace15bc20d84130346306427984f71266125429783af1f9e13fc49b449589ea24d427989330a6630920d1cc1916c630641b2856f06d6159c050841b0826068c8e285db0bce123c09185f888c311bc8f341a398320dac2b785670142106c20987d3006a40bc24a84610bb6179c07080c3006e47140d1848f194224bc49684d911622ee481b8660834730648e28451119613cc499836b0bb6179c27c848f125a11dc5f592df039e068c0d98c3288c3176c2f384f309ee0da4a2f892b079a123c496849f08c112561b585db0bce4a2407484950bf32fcc4964461a2e62f2a1b2cc190bf211841b28b66814b10a4052872a86cb13cc27b83eb06ca019c04f4b6797f62ef480a8163182a11bc6438c1088c317e460c8b67178e) (ReplayFast.packedGroup 6 0x15262f885488f8317cc83e47b38c0e4812363c1d50d8d1c3e2bf870e8f1f002c1da81ed1fc11e2e0b390e48543181c15040058256038c23e8005252d00ce26f803285e70be4179473b8b263ca2393c60122611b960488cc2877711ec1dd46d59ae20fd46b946d1808a00fc6f68cf907ea37a2351c30906160b3414ec607053906368a6818c88e3181c2388f0c8cb301e499545fb87e20ebc55b84cd13891696005899e85e70bcc17b88c4800b1a6438c9003000a0dc22c4c341071e0d522a7c027017e19da05cc40701711506316826b248114b603380650a85143e2cd836f0a6a145c39383fa89cf02d42da832320e512f600585b50c260e0c29693fb27da070c7c39031023e1262218c029004e32ca1e7c59b0e8a1ca420f878a85731cd47f491af055614bc8ba4209884641342658f930eaa458a100c58103e6093410a40b3803a00840ad408b8c0e09bc14f4061825a046202fc2010166022a02ec423083e2c1a02dc3031dfd00ce097847918b63ff43c8400f8bf6416c9a9400b8066003c00587f8806b139c3bd4033879e003a008c57507dd003e007850f00162294008884300c2465c3d687450d4614bc019803500b6227c8b5887a80b7143c0088843001622948cb87ad0e8a4b72007c0610bee016c0058011001e017c1278841232e1eac39a9225107e0714a0d939080b7017c02e82b90022016c12f800b0cda38ea030c00b0022211c41883150be24edc40e4031887e12f2017c30d1f9100367258cd504223802005c00b17b618bc008805d00b6017c03092cb0a8a097c15c800d0862206412785371c710036005805f00c22f6c2a2801100b6097c9658251001a017415c93790411003601780331bfe334c1088e488017002c32080308017017402d86d1031e0044a338303001a002c419881f0f9e092c0ad85a48063153c849803117b6017c03085408063153c368858900b60c0c017800d001600d4030815b0cb216c421a91df0986153c368801128ce1b9402e805b031e181c5ed8031006a018480b85eb08e612cca0b830d0daa3c742d246d580221f1c3ef86d50fc51966368854f202e177c32c46e58022003c02f81c527210c6e0fc831a8da3190402e805b031e0044a33805f05722f6c317802f006600d403086d10a823a446db8dad197e372410684fd08611b4602f8011001e07142a78bdb00c216ac30785450a511696018802f2025167e2ff90fc8b1300440fc81f51031160e73a82791a8d153e28787eb00ba016c0c7854f0022210c417946704960bd43208db88a9f143c417801100ba016c017803328ce063c6d7450f8a1e2f6c2a7858325d2167c372882b1f3a1624422459f8a9e4ba418c859f0f7e19f42878bdb230a2114965882b05be485a2cfc64b0a9d162618192ca8a1f153c127850e8af3057c6c9450f8b0620b42c1854f0b4e4ba47ce864b113a211c3dd86070e8a00cc01a93e10a1e15e497745858c0e3bfa2a7c54f0b0a00442c188410b3220642cf83030b11167e008854f103216642c28607006200cc77f85899e8a20ca2c2c607002200c401982df1dfe154c419454f802220c40088583108220640088bdb0b0e20f217dc6d105f50c7e18f854e8b0743a43d28edb0022160c325883a8b07160c87487a51db600442d188388b0717c489087a51db6192a2a7c1f90f6511fe2578f51224111563dd874526e910c64168bdb10550e1618b854e85c316642dd415d84923d52008c15d0be24414008415d82ba0b841c2881d17b620ac2fb8430870b0b840ae801125960c0c2a9881e85c320b40aec011070a057443c845510a20b843fc884688ab0e1422a83cf108d11561c2815d10f2017402f827705de0ae418585f50022188c018803518ae39b46a0845708aa1d0a1c2c47f070913ee2f991fa88ff17cc218d1fb00210e165ed815d10ee0e1442292cb060621321c2cbdb02ba21dc02e805f04ee0ae45ed805b006200bc019805f0fbe040c65a8d35041a098469c42098a6e21120c8c59915f905760c8815d002208242f988571dcd064610484fb070a064410484fb02ba0044323805b00be01842a284370cd600bc01a8cef1d7a0f4476943cf84d6405a1c2c20900220e141e7849b08622f748ae443180ba01841048385079e12cc24d85f309f6017c21886170f361e4c3b78edb08fe224c2a2910a88ff00447c2878f0b3e0c341b581bb0ffe2022218c52f0a66442c44943cf8be600441e7886908621624110887f088e48743e48892886300440188035077a225c30284730872111c43f84d924190f3e0188035077a16947bc907b112e21fc3029026870b004410484cf0b0a166429b842323ee12ba104c38502ba0044323805b005e00cc01a80610412224442c8bdb0c12144433188970ac610dc2f888270b323d9c124944d083e21a47cb8808841300441c2815d0c8e016c0178033006a01842188bdb0c1214443318579086e082442e88210be23e442cc8f670f561e9412487351db6513430b84df095d0826311802f006600d423f8599084633a47098eb9193a16e41e78209262911fe41690d30b32108c9184431870a0574008885b0b3215fc21185b90ef23b6c2d1888a870b0574008864700b600cc01a80610a5e45ac42d8891086e108c02e805f0cd60adc74342b589aa3be20aec0110c8e130433384c1006603dc02e803500be))) (q (q (ReplayFast.packedGroup 6 0x23cc48d8c1904ee098c48a84c1121e244c3b993670bea10f431287950f261e247b987330dc6155422d82ad0f021252611c2df07090d661ac802491e709ac60c85f1276e231a3a9c7350f81170e2c581f30c420efc2d485c30ea61d343d68fbb0b8a3e422e1c5c90b8623ca60cc30f27b209ac1878c190bbe0c5c954891c984310842cd83bf07f63ebc8904c1d868a3cd260dc3ab086d05e6092817898330c3c13588ac915314d44544a0994120ad24edc25113b5213e4278804982f02d42da832920c1303e2bf87450e460f4c8b785b88b4b04fc06d85a4981b43ec7a19058980f181c7b84c058c82362a600c447094e11ca5ffc62508460ef42de877b1ee64e24159400b807e002a5fcc19503611a161ce93670d092fde1fa80030d360dca043c081010e090a284c5091c2e490a5f7c0d707564c725f4c3b3086912b60a084ac90ff0be484787a510fd06760ce857684eb006c13a4be7833607224d1cc631345290e3238b6b14852f968308bdd815601b421b4a43948629025edc94909b2254a5beca9509b22a725b5cb6b099e134c51c4b6b9492132c51f49f5884627d25b1cb1f09962c92596c0cf00dd26f64bf89bd13952bd6924818302fa0334037419d833a081c13ac01904e92ad602181e300dd295e783864c94ab04142f6908d02b5294e82084c2949705946974a4389b228ea51ec5630aba00fc0228418945328a426784d315ad28a656f84d915b127065748ae309962b724dec9bd1381286620f8a86940f249c20f893093eb107c51349e38bbe0b524dfc21109fb13f40e6405d80ba2bec2108af49377364c6d385b71b5525fe4bf89c5099626fa4bfc4d3099e26ea48cc5650aba4d023eac9190faa2caa48cc31d1b6513767fa84dc91ab051c440485d899e136c51343af875e133c4d64853a5ee4be40ad44dd89ba3fcc5d345498dda3dcc0a391810972156442941cd9496073452142ab884644e20e6c8d50a920c340e68a5710ee19ec26784e30556128451e46a584da06ca2a4c1cd14ae0c5c2a98a070a9219ac740932d056115260e68a570aa6281c2a483171ebe1edc33c8a550cca465c8168e8113ea0b7c8e3826b20be513c4f14549839a17c42fb8a5513ea0b9e335932c839b292c1738a070a92278c0e689f512fe0c9c1f2900914a5073635282e7140e0c0c2a489e312fe0c9c92983e514a614ec0e68535062a38a2352ca550a92278c46a82f90be22464080c7b1062a04022a4ca4305ce281c7cc90f9028a184451e84cb10b90b9e18786a512fe152452184cb099a28f451493eb05ce278c52981f90b3a093c4cfcf8304d21ba60dd86e88a93290c4bf899f147a10fc50c854914a928664bf899f147a12841048a19156a278c1948eb30982112a55aca3d041228642508219049e130412c8a35889639824cfc6a527d6278c12c866d049e19044cf8e4690bb10fc7ef90908d4b095452543378a723f02155c4cf0b461edc7b986ed0556281c189814705ca4ea48c042ab92fe0c5c2d187b71ee61ee439a8fe9099e0cdc16f82f905e229544fa936313c61dcc51a85410982294c50c81bf1faa17341554337862e0cda289c4e50f4e18da173c6a50a2614d429d82e714aa21744cfc2e511a921764cf89e304b2093c42e499fa7d625fa173c2e722351a963d687ab0e8a14d439a899f14aa292c44786a51432130451a499f8be21862470c4d708422fba282c505275d2296139815105ad228e0758154914315fc21185c0913f160431281f30b3a09342de877b1ee64dc4159489d8e26444a44dc593113645dc31e8ea4913718f4670480d877a203244bc2f703ea3d72449c06b217922460f481ef0539223e2bf8423279516362c68f5a866f0cdc76e887c91170c5c80884ae9113133c32443dd8ac615ac1ee807d26552216073814e910321dc267908890ff18dc2a38f9e90fb133c326487b864e431243cc1e5053121de26790a0857f173415f486f828e21ae1728f9a90d30c44432c2e710b121860a3893890bf3bec984485d8c82392242dc60508e514862908f1490b315f41278f8b0c6d215e1268ef290ab15f48998b08896f152c25b42bd86220af2429c5cd05852146320911c8e9f18dc7a194248017002c3a7484f80163f62426c00b206d024e00580929093002c55a4847801643da286c00b0a19211600591909087002c67d472180161c82420c00b1c8119460058650907f002c778483d8016426241dc00b225520e60058f029067002c878483180164522417c00b20691e36005878c905b002c7e6482b80163e1a1e1c00b078511260058448904f002c7b4482180163c9a012c00b004901be005806e903f33841068e0e8f8f46bc3e38792903b18ac87145ff823a06021f1c24525a90d9e27585ff04ca1e22077c3e325c10086077806900da044408a8021035e0d9a40cc3cd286d20462659000901b0c5c84a4033873a00ca0c6c13f0319202e2f59344901303f491a48058c5a42b2400c13328fd0ebe32383ae8ff70f04943440b8b6a102a05cc0d101711fe61c78b6280bf0f2402f405b8c0e016a051c0bf01451fd630390ba8fe7181c62242998c0e0a6214fc607053d0a6e303829a8e8717dc3a147eb8c0e4c02348c6210d2102de1ca80b68deb189437a47e38c263bd23efd36716f91f3e303908a8c03180488f47c98b02481a3e3c5f711c1) (ReplayFast.packedGroup 6 0x1a92505d1eb0b62105480f83c9013903ee22584690cda03ec4d5c4c107c503ee0cb91cf235619b43028ca7233a117c260943b0c7a0d2c07d8137267626aa07dcc110b6218ac0bd817d007e02d432a8327194a17b407d872111e636e207dc17b007e02c407d85ed1e3e15da352d03b013200643524197832e112a008c565002122861288972908b09aca144197832e091469a809e8d4b31140bd41b18b2e166c49a41979a6a11a4a1d86a50b56183c84084f507c6065c0c481b10c0e18ac22f84b30cda1fcc0a188a11a8d1a968e791ab287611948e781b10c0e1a94659866c8b833c545f3829c832f34d423481968b070b9417c82f514150b46994815b02f9065ea1d81b1233a473c1f186070cda119431e91ab052e0a6c3fa86a51a8e177c2f4819704de32cc05992a9108906c62348d351ae2160c32a8657233a52048e783e30c56329c6a38b370cda18142e0845f23b20b440d88c5d0bd92cde33686550cae18ac19385c18c0a22842798ca88b07473c81083e3290246741f285cb0cda18141f2849b08ca32cc6e581a90b82160c59b4d478696351a352c6a50535361617988d905de241a1acc3c306b23412619d253114a30ca352c6a5052d35ce16583089a8b18ac0828d450d9903ee2f485e701f53236420829a935f496c0be49ab991a372a13cce2d04f237ea4d2c9a51356107c4d74d2b84da0a72648cc911bf6076471c4d1f980e323a661c57d0e9d228631e86cc8dd734ac0b28cc286971bac450834b1a3d2cde2e08b3715792ede5db8bad0afa3ec431b4c63991a318a416c82d060d13de27b84f50ade0e242d891f3244135c60a19295096535ae45784231171351e48f8dca96eb077c5f34b539986058c6c24abd957a2dd455e841f16a5351619381549a8701ec075815a9a6b13043364d3180de4be480e825d02b534be193818099933774698816519912d6e29b853516b5247e50384230842247a09ec13d20b900d601a85bc9a4f4c140c04b378af617cc9158b3693a7094412789d296272c4c8294d25862a38ba689c24f143134160128449069933ee9f485bc97d72fac6924cf9826e4c1267bcded19ee0fe46f34bb78a6a14dc5db4a5f94be093466cc5370399297e29b8a5e98bb2f840d48c5c99a7381c6a282791cdd33361da8fa2996741441da8c9e9963163c9924c8f8362462464749ab934a26aa0d4d111084206a2656d1a11ed9329e29e8ca6995313d4a414ca7848a3edc2594c4385a217b2615c411074e32725e0c1a31782310c62689bf18553296a058ca393be093c12889d7041227724e6c5370a6a2732631ce791ad60aa470f4827855236c207dc0fb104d032e27b900a80f3032c03c8c6322cd32861279312993f150c29d81e927c932762d88c9b882a10441e3838899330f942d99060992f4c5c30883e51e7a1262649c2c70bd932460ed81d708f63822647c4f90bd911ee0e7925908f532366db85b71ba1322e02181df00dd17062e08bac965b00fc5964c89808601ba643c0bf018e3412642c1e503d60a5a63fc82b1e15269621184211349170629b8abc8b7f07940f5829c8a8f17042a385be93bf094412789de98e7094412789d894f3093c4eb48458c5616ac7628844943329e450c8a7e98cb150ca22806e841b08340e644fd841a13f2631d2a90175206e128824f1035317e0688c1a9893035c21b4c45826e04925b9c4d30996256a18ec31d16e630a2514c3cd267d270651489c0987b12cc25a847508a2300e3c8912d06a12c361d39364863b2dcc18e8b0d0c5615cc2b48caf09be1374653841502822fd6066818e961b0c743148b0d16e6131c26283cd195e114423a84df194e121c2328c9319120fcc9694b738c5218ac3334b05899e13545824b25879a114498f4b0d8bc61764249902312ff15cc2b08629098a131c430c46521990c7664c886112fe2c340b6817118fe15cc7cb830f19320c745fa862b0bc618b45b182a920d230f48648c5e863b18b4267831d064229b2586cc990ae615a420a886190c2133426a862b0c5a1b145924861993218b443084cf160921864bf862b0c5a2dcc5868c4510c2300a622c62b0c5a2c340b5830f18fd25fe64c862b0bc617642b9856912fe31242498141261e3112624c133261e326431585730ad2311620a83af0bf626ca61fc55f0ade0fba61dc3f500061a6c3fc4a97998a058c6c3428b8c0e0a2c2f6447b88f6076c0e98e2088f738540ea8e3886ef11ec9408a9706ed30ce86f8024978f180c2c7934720a110f621e921e910310f44404b1386ba0092479d13d11ea0b8c46248a182c2058c65946eb8dd6349a002c39107e6001240fcec907ee0fcc689400d801a333440f45798af233523c4c14912551cce26789468dc7189c0fc859d262a4f8a24ac263092a130413185190dc64e3446446e384c617942ef85e90bd60a4c3628627271a15fc21188d1114e0ef410488cf27d6096490888c30b3a093c9f18c3f262912560a4845ba71a2332131c26b122a23cc48d8c1904ee17ac2f485df04c6179422d890b0afe108c48983bd0412244437187c1122e163c46382510e661df43bd87791fd21c7c76d82ad07a63d7c1a7891d115a12546bb93eb05160a4c12c8d388e6709442bf8b1311424df45e3890c8dc7231c211857f0f361e4c3a28edb16264f8c7af890d11be504448e445b84d6)) (q (ReplayFast.packedGroup 6 0x279466686a281bf117c23380a70952111c0f483b50c2636cc14084c70c52190c08286cd02b616b4040842f01be46c497b428189820c220f4d43b014e0a041f6851d08ca111c23383b523a6149c23584c70c52190c64f85110c2607a42f6446b88d62adc4d2451d87da11942238467014e0ed414091d3234614fa1f6c4c3014e0ed48dd80690a860a0429391eb23a642cc1f684c50c52384c28e85af0b5a207a2b0c3af195d14fe260853f0a8b14ec2c88d708a5703f459e4527814e0ed48d1828123a6149c233844708ca14ac89384c71c1618a432185ed03d214442a28065013d14ae232844708ce0ed426083ed0a7e35c2293c3b5216646ec2618069026e0fb42a184c50c52384c2d785ad0fb10a0605383b523460a0422f84a908f7362c6998d61201a30f222fc0a7239246ea140c0a7091204dc8dd87db1ba611ac3da828d050235dc2b0910c88630d041c7837483d307a40da419b875e37da053c0a71e1e029ca1d867703361a942638629085e0fc496a80d1017a0194232844708ce0ec48e9847508f612245868d1f0d3636bc66c419b8cee1194233943b014e0ec48d191d305be11d482284c1176e46844dd84310c262c34293852b0ad2066c22f49bb814e0b7ca1d8677208a130420d849b13752ede20d849b221626ee5db8df88d4b119482884c688f7029c1d891d3234650ec33b846508f519de053943b076242cc21b83df096a04dc98691a323a611ee23a843188623582053c67708d23474053943b0c161a940b3816f02da379c8d289bb282e369c6778be6814f347433b943b13d63acc22884690c1604ac07184750f221aac34f810904ee1aa435784a9094e30f401c802908ca2f9c352815f137605a4643847b014e317268ed43b1a3919de2618eb9287619dc957860b026e1f6c6d38be723be3d1c70b86a502ce05bc0b689bb1bce33ba70bc677091204dc3ed91df28763d1c5f392af0c16369c2418ebd08ce385c4dd815f1c3d3af685987650d493ae68d2943b0d4919dea1d86771d6746943524e8ba3d640ec0c14677a87627ac01c847517ce009c745845108ca11a4305812b0f22197c62e86ab0d5e1aa434f8e4104ee029c23dc1cf204211ea053c0a70ced3a2ea1d90b320461a9268ec1890d491f6e23287da99df057c6d6469b99de3b2c75e8d1d0ff201cc34d9002886310c401c8ccb1a6637e46e18de502561e440ed80c520a9029e053839b1da539fe1e092209cdf3ffc20849c3933613344ca45e5938627420cec5e50339066e0cd8f3e9cdb034c3b24e0981e244a24e6c3f1079a114423a9045221627347044ab7a20e14ec0f18f828bf723042a988ac875f17ec55b83af136521360b8884c994f0544653423183be08c2044c08902b5215e2c088569c9715f49f7454f806e153a724c2f12245390609591e09af7034c6bd457382725212284c1e90a110f762b983dc9c7316749ca4e29887e507a473c5f511cd38865bd841f16b1387e45b88c1099e22e24d2c9a51d0d385e6d981569c2b10446e88415008a1c82709c07d013137ae6f592d31bc9383e0c0934f01e20092705c48902f5382676592d31d79381e6d68ed09c0b15a42b984189bff154c4634dfb8822121c0bd4de78822121c0c14ddd81b610d229fc6130a7d2026404945290bf217c3c84dd18822104c2404c918c2219aa23dc47b1921372624481809b6718b487a485d90ba29026d8d40b2696133c4ef4dad9b5a36c449c84cf125d36c626684d512b536b64b1893109b6254a62ecebd18ba3952442c077110936ae3f983089b4f3b448da8e669b4b29441268aa696d7290c5b58a508bf317e43f64bdb9216461447b42e19ebe3d8c1704b4796b22d3c26c8b4693bb093c12889dc96e701040bd87c28e671ccc4b18b7312a11cce5ed8b730e6536862a98912852f0a5c24a829a86b3010c0cd83588b7b47e42de4d978af616040e64d878846275a6bdd28b239935c61da933d0a7535ae1da8f4c8a0f41241168506903f207c4c4824f1b85207e40f8df09ab3207c7618ec88287050c8e782b69aa7030c0648d089953411465440fba33a03ec8e791ab1ba5197e06280c71cbd197632f865c990f03146434d47864e0c1232fc65f0bbe443a69ccca109ed117e2b3845e99eb07ac8104cbd90820a7a654c9cd1bf1117e22f85ec994f054c1388024994b369467a83f51b41318e4598149115931762db8eb8988b4e1c46382f7123506660cc81c484f309e469c4c2b82be058467049eb9af6359c2db8d7490c344f417a89ea8ad715ac2ae886097cf335467785b719d1182e69f8d590b6e354a29fc30b0612182c3f9826b09ea2f24448853e93574f6c18446a59e3a370a143c46708be119461f85ec836b0a1c84340fb889611a407d413d8fe604f207dc44b0d4a03ea0cbc597022d03ee22580fb1356065c336860502ae3dbc9098245239e46ac23286410c7a3e543fa9071038a4c942088c2b220e0e9c30781b49357112c33689ab032e282c33691cf01f606248d5864109820d2c6b58dca966f0fbc26340fb889603ec352c9ab0cd913de6dc8cbd02ca348a07dcd35032e03ec8ce8cf908ce19b431e8ca7239e46ac59b83a709ee1a942d8862b1d8a33e461581810c1e351259bc19701f633e48ce91cf2356329c20886a582ee02d41f281cb0b96318a07dc0fb032e47ac5058f0f01ae) (q (ReplayFast.packedGroup 6 0x9249bb42fb8c3e188c17d846715ce2a945d28a4f0c960c84126843f0b021edc17083670a5e41145d744678b32292c4e085fd16f90bee2cc861f0322119c5d28adf153a2d3c17d911a8cef3aa46b784791d55119e26c8f9f0ced08861108808879f15fc1e74221972e088459584670b3219243db8f730982295a5cbc55308112dd65cb8ba31f5a2dba5aeca9d152a2a1c0a3943096b32a5480d8b9a844308842044b57976a330c5bd424581f6091259ec7511f8a4eca59dcba509ae2de2596cb2109ae2c1a586ca8b1e812af65ea810e8443154c58c8b2904422c824e7c5991579091612291cf233a19ac13089ce95fb258c4a489610442254a567cedb095d2af6260895315fa249a55bc32311d52ad61248f551b4904f6316813c951719041a54a5796322bec7eb8b208bfb0c842fe902c949712bc3db867921b63e7c56f49f5862649dc7c749e5953a40cc52047af9ef61ebc88d44338b3210cc324893b174926ee4dd8dda939f37dc6e189cd84a22daa4ddca4b198d26ae693817e934b087c1118e1a841b083471e497f99ae35040af8d94927715f4899489789462d72442c5d30bce51940d1487d875245f455a483f83460d3c61f482d89422d7240fc5e928b20a7a3ecc4a109462cea3ccc4a309422b3a351c6a31be908367498e0d041a3372034c0691ed91a961f3831d23b51a8e6fb84df1be111ae2358dc48d37221491e915485fb0bf47f646638cc63aaa33fc0eb004919de57e8b568bcb27d450b45d98946128449d43d981ae45dc84b83d88b074b945fc919e88ab1154326457b80ce504a2bcc535022d15a656a849d15b9158625184a1151515161d583a50699070e0e182408a7f17c48794191948228ec0c88a168a4f4af447d451da6ce12845c144a98b16225a241c583188911ee03593fc88d7371c1998db688cf46b45954307860e2ca222ec0d1281110366cf8d4d02be339203fd1eb013a45dc03f8414881736a4676815f1aad10263628b2a860f154c5da42cd96b2024452842cb8aa62452163cce71aa2057c6d1428788ba3742116c22d128908be2c89324845b052448e41ed807e011420841e5864e505a0dacf750c6a1e940cdcedb0f3102162a483130109033e33f84ae810b1edc43e40118022021492380cf03360f84253864104b251642ed85e91f02468c18291c70539066e2b3866d1e8d033e3358c26810b0044923819b08d613049b48641010a18a425386050c8611940da8df108a20fc423a81ed03ca00fc067822f081a194465f8de507a237aa0f2c411090a07920f6c259002107962da8dd10822385420a838316ea0c14163840a836b066c0088641036a412c12c41b5833611ac23280110c52129c22386050c8606d482884c10c82491c04282491be208cc55e85990a6e17cc2bd875e836b07b46b58e3f0c2614440da85ec81e703cc8b880a28337004423584a9094e0a1c59681e5007e033c328819b25f61a8a0cdc011050e066c12c822f1355066e0cd866d207e00441169151050f066c235866d002208b4204808508220e0c6b58ca9098d08d61be8024845b066c0428011248e08b42418e6e845b00440cd84830022491c0cd80851ae637ea0cdc2870022491c336822d03360b2c7918f47065d066ea0b819a845b131c1438011248e131433684a9094e021411680d50ec6096464581ed26ba32a2116c22d1e8e12a4253846908ce08d423d42878022131425484a7050e00fc0678b2d0ca2079416683090d4605448b642cd80220a1c8f18c4713550a1e008851d010a1314263904f248e111c14386071ae637246d98308850f2f4c1838f2b059a3724143451d8022491c26284471c1636ac008924702fe382c262844708ce2f4c649830688d70f84008440982823f1a1f0c53d21663edc25a4235891215849cf423388d638842108b3884631664966422da3be1194262408580220ec48ea80850a7a0ec4a2440df845a08dc2bb4085846a00441d8926904624c5c33480df23aa0f0406e82df0a3a101c20482331ad614f425a92d90bb202141f089cc8a3b0ec4934931723aa0f0428e80dd0836149a119c6131f064954119825e8a4f029c3348249006a204c2f286511d1d14761c185ad083108d600883b124d208c406f8235090702d412c42359e1e0602118c011046219a432a825921f20c22118c011076249a406e82311f06106c124849b090640fc18682df0469120e0088f0f01be35cc77e8258846b029c01a85e513a2295c4e440358afa00d206fc011076247549348483091204dc24380df0c520fb42f691ed10160f04243823487db181425a40df81be0fb400883b124d24c5c33481370082121c41f91d507be273425a43ed80220ec4934848723aa0f0411ad3fb04b1037e24380110762475493483c104b208d478540a78b32165c4e74011a87600440538bc91e1e309a053c011076a41aa008c3ed08ca111c23380df0282029c8d2818f00ca25fc29691070c2617b400884c70c8606d4288401188ce25fc2f680531e1e1194260856b0022164407b8577180e20b2235c4231c41117e688821b043e34021f6c0df014e05048dd428187222fda0f4c5791a7d037ea1d81e9014e037c140846708ca4c841f686130a890fb60f480df0502111c2338db300f630a49d14281a16640ea06fc1e9014e0ed48d1845f08ce119406f83b5193e) (ReplayFast.packedGroup 6 0x14d49e0851703760dac3ff40cf85f2033a0dac2f903690ab69d782e50a7109162f882b8844f24ec7af4191832208844a48519122a0c9c1f2895312be189421f84ed044e234c2cb85351ed61f1c3be89011e9e4f7c80d88ea844f064411382210a322454117c3270b41089e1108949032208bc498859b048a089c4af8fad0a6a3d3c3be8f6b11a5089e4a984d70b56183c1138bca848b24c44b0850312be3eb42f8876b0cf2257431a422f844224541108518844f1304a12854b124d08860c8822f044e0c9c12282ad11de0f942ef85dd04423d542738f990a7a077c9828b1b23f9088607e940b04b20b341818f37114a494c16b8565040a05141108b8f151e28cc17dc3150f450886a0584c10442160c94d82fb27622d6217dc2210b064a6c2dd877d0ef61de47a78f730da60bec21f9373142e29fc3ba8b5485f72e8c80d8a9c859b03f41588e371c5e0bec1668315151d0bee18a8a94859b38d423c84771ac638c492d8f1910b50ab60c8822f044e0c9c156932d1f9246fc07e940b059a13045c7918b15a6088421942cd885e0964a05822125360b346298c4f1cbe171c50c85e503e60bec2fe42bd8bee4862156c191045e089c280855701fa0af42ab8191045e0ab411345c7844218945cd8b65152a171c51d45fd944e2ddc56585810865171e1df84ed26350b365d185350c3d0ab6193863d0c8213044529253055a171c79b940b040a088494d85830b761df43bd87851e9e3dcc33e8b59284a0b322e3c327055a0ac42e38b9b152a402456c45c7885e171c26b8e7d1d0a0c5450c45c7950e2ddc8048aca8aaf06449dc8226859b2a1c51382f521850ab654e824f062a2dbc2178b4f083e39e483b8e4c844f0b3411382ad022e165c29a8a050b02094417a91948a1b3d242e3937e855b089c286853527ea051c134830f27661bc437786f30ede3fa439a8f7b055a38a430e450da71a2932166cb19271a28ea15ecb7f23162d7c5c78a8f1f5a14d47a7877d27e1089e1138b1903220b9413483e506520af454a42278322183c11383e5281e0c341668a6f049e1434a0683348a1b29bc30785ab0dfe1db450242cd85ca0b3478486f928160cd2160d38d13c1089e0c8822f0c1e16ac2ab83290582183c2d5822705ca188c16684d70de21434543455787ca0642160c0fd0bfa188c21f82c11622155c53742c1859a0b043798f7b16b9188e590833b1539187e5b78a4115be166c2c082510bee1d7a2fec2e516222c1c2608a5715f6152e1e7874c8583051c18881f905823a5c378854b049e38e22abc43f0aae1bc43a682c11f762c1a2abc5570ea23f141608b07079e130457d4557a84a143658383110eda289a233c2e5067709a415e42b9a08e0ae215fc2bf27550b3674184668573051c8bc85568567099415c422f83220cec193850d059a2ecc2fe826b149e16042d0859709da2e943128b9d16f20efc7d6876b1ee60acc9e1822e8bfb14d42768ba50c4a2e7421f87c715cd0b36286819106760c9c2d082cc8b0714bc29a8bad112a2c4a166c57d0be22574166450d83220cec281c32723950cee0c8850316520cec2868aa5065216845d28147167a08ba286cfe31e022eca281c1910a060ca419d85a1239614322abc6330f4a3e4c0a384bb097215642e686388a1b15f42f882cd8c661eb43b787ab244e0b32281c191067617c42818a6f0afa18cc3d6876f1e024bf408b45038be215f431987a51f263c241348502859b15f42f88b7517361dc45bb422f859a08ba281c467028e403c31c8a950ab200c2233d00f15390b3659d8b9c844f2cb458c42218b3a165c5514217862221620c8c2170322258c4a489cf1795085e57e81918322085c16684c128a5085e16683cd03222e7c1108467174e140c528826b26462a9c0f98277176a0c042c58da50b3a446c3a780350f5a1b3c36b8745042e439c8ff8857073e10a4397872b0d7a3f9498482270a6e4b0a281c191173e0884166846702a605440a28ba7176a2944180858b1132446c5ab87ad0f4a2ad43a28f93006215442dd852f0a1a14dc5d8446783222ed4528858b059a2e7c1108ae9174e10fc83c87a51f2650945bd84670aae1a42233cbb514a2162c83c87ad0d9e0c0455a902b21ce2ec40d080f709890b360c88221098e294416682f504a2119c33582cd14a209441588e3b26d2336a233c26b06064d8ca148259199d0bee1df8f4b284908be5ce8ba528622de20c8c221045e0bec181860703220d9e3359040814b030c052419184420bec117830326c6502c12c884503220bd46678091168e391a17dc36705f510ce2fb932e876f0f044274367845e08842cc843306ce270456989f315be1e8417a907b158a0edc1df85931596213c5988a5c86cf16641b38cc10f721b749638e49146510ce2cc822f0866270456f8649087e1edc7b98fd509822b12219c22f09824b1c0c84367a58e2902117c4c5045e2e7451d830105fb445c88d422f844208bc135895d05fa4c8c0a284c708660c8c0ff84dd1eaa0f048cf8f9703be3db217ec59912ba0bf41c28a4e85fb279426c8f9e845f08bc17dcad9258e28ea117c61f04420bec26385990646188c17e8ae71fde2e94324843f0f6e0d9c7b98baf0c120d8407b90450a0608bc92693c50b0605149c08b7885fb16642be8a4b0b3213744e08a4305fa0f047aa87ad1f2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a4048822101ea0804081815d09821e64949919d05ea15a480f83e70c6627c426589ee8ad308840ae82f5020613a2255c09107ca088407a815d05ca0bd416f810309d216c43fd92cf031e177c29e82d7182e2964122c50d022d08060ae82f905be0884081809104022b6c19392531f2a2b841f281c514c2132c2558aee82bb19b432081df02ba19b41109435048905763368221020605742609435233a1e647384549a4ae340a03cc0d300f2063c099818289d327bc4f688e113e10576260879902b90b0e06a81f5a12e476a081c09102060ac427481911ba646fc849816b02d203d497f81cb23523a3c71d845f1fa5040e336810305e20bfa081d43b012213a4091943502d60f948ce82c305e219b426092931ce639ac6b48d4103ea040c5c085f705524ce2274c09109d209540c844e985620bc4048822109d237143368d470b8d13a69ac919d05620b0c17880911a6a15242d991a909d238b22a4c091058618ac2a44557a4c604e45fa81828a9735246cc815f19b51526949943505e23164262859312fe01f499344e99ce2093c2b043e9827241721edc13323dd0f5669d8ccf02be3632161c2c304410ede19e86411bb6137c6ec433d8c82375a17fc64103bd0b0e26382f101220ac412a8245a84246740ac86411ce61adc73841f5856239c423c8d6883bf0ac46e240cf856216c419388ef0bbe160c12c864105ae0b5423581690aea3f7420a83a51c8502460ef80cf03ea2aec0488af305f227041228ae283eb02440c880cf03be2b7457982f915c6446c3d287b11f2619f4941814514e6298c19181ff27b5077e04882f10bfa024406781df17420bfc3d28f0917320bc41618b1f216207d451f42c3819e02440c88ff303be2e842c1854a83bf02440c880cf03be132c5d582ff07aa1eaa0efc09103be024418541df85e2198a067c2c303be02444e08adb019e2b5a161c19105860be442a42c38122077c4e089f71115080617282f91571077e0c88731099e134c2ab4091812208820bcc053179905762258dd8810b0b940424091812205740bc8add13822b8c4708209159a2b1c1558a6313f20c540c587010cf6138c260856882f30bc40ae8091040205e454d81df169a15fc211831507d1077e0ae8201012205e454d824f05e2099419e86fd0dba18042608b8282f30c8c1618f5509ce0aac0ef8b4d147e05e47dc8b1b08461b92161c32317aa2e647f98b6d0842166c1df84e50eb61d5c3948f7307fa49ac050814502fe060c099812484030bc40ae82c304020edc1048a81049e0cf437e83d58e6a3b921dbcaa116a215fc21183b684030b0c0ae85930402132c39184c105e21e1451b831521861b2c37e8b950c062b92100c2c305e20574550824f27aa0ce437f8a490b02093c2ce86cf0e8a080495f85bb03421bec5d443b7a7aa0fa2161c2f102ba02441db83d509960b0c7aa84e703be14f42f292e516363ea45f586411ba50b0e11982c287ab0f542c18ff287ab2d4421182f109ca1d8433e833d04923d54161c72f05850ede0ae8091055613043b8415d812205744e083b715ae16640cd8ac907aa296c59882f513dd0f567aa824905562b042bf83d4876f2c243de867b02ba270484842ab8b260eda0aec76b05e202442cc8731099e13740ae859905550576549815d25990f5621187a08557093c966409181220aac56e8b1f17320bc439342ab812216641558ab113822b5c17285490f6e193a155c2f1055646b4445419b884213940cd875485570bc42cc809104ce155c267814713e905664498fa481230564155809115762b1c4e08ae305ca108c2a48f8c81230564155862302b20aac17883050c3e02447f983d4858710bc1198ed08557056426082ab15762b542b489c107b62b8a155c77107820b0c274415982b21dac155415989a613043b581588c472d8c57f862308463ed2397c42f0e5d1e8667d84e48e4f051c393478595222a8426587228ee33fcc3918b8b11c22d823b5c4d30e630bc44454727861e4e2a0acc15915662abc21f849d0e27423c597415982b20c4c8558ad085571c4c0ac82ab15551c4e1558ac289d32d8c3918b1485870bc413382c30e4e127439187310e26132c784875909d2106c3cb8f9715410b0e5c582c3146d1c8e393849d113902465dc82f10c52461421183d516d6132c04882511542226c2da93dd199e3ee466f43d5884615fc272875b0eae1c8c3a285490b4229241ea85510b19187e57f8a1f0c3e2d42155c4d305562c223a7ca3901222d12397c6411d451cae268842122c51bce24e882c8ddf14d48908f651c951af6297836b27e6045a349c24d006911fe2f8847e8d23154c57c46398c8233a2319ced519d6355432081651d4d188e76d8f9328862bfa0bcd321225e05e230fc267058707d40a382c31f964a0a2d0c5a1149117f61858662813b0274a13809e8bcb096429e8abc8b8f4e140be92631515143629a83150a1916860488b508b070c8c05a8f5509ce14f40ef8b1b1355159618a83348aaf28e49638ad68a972b748c68a9a8a370c5472843ff86de1ca43b783ff2466146a0bcc09d013e47ac00c806302f1090e2d782428a730bd41c24519a71a0cec4eb41fda0ea48920acc2e5062605620e1c1fd0385145e059817a8a07093c2bf853505c113662f88616886715f434942cd89b210fc43f42b98b2e) (ReplayFast.packedGroup 6 0x3d48b0428d851a1d52416c82d053521360b690e4906320fc0d1834f09e613d46368b5b18f520be105820f177d1d560d1834f09e61d523e3cc0b190251ac0e645e1834613cc3e3428d8bb6179c2f084f30ba6079c1468c8e89fb068c2798bc5186213f463d482d83460d3c2af84f903ce435a404c09103111ffe93a8c108f8f302c60a8bbd137e30923d0c84d0cc11e6626984d510c51e1622b81088ee330545fd816117bd1dae02c8053086d1a3e07e868e8ec3005402a81108eab30dc5e881cc8e9301643a4472f83460d3c2b7855f166d1c9e6fe8d2b03891c0e1de90288e0344b472046ef8be21bba37dc7031ad91bce234844a8dd71bcc44b46cba6c236e230fc61f1b8905965de8c1502ca2f7a327cddf0d9634ca0fac1f51b7117f600880fa8b772a5c6ec45838e02377a089c11312fd0b7641782dc8a9330cc0a9802485b30b642a44557a196186a12bc64f1d9d024615880798e5e01e4048855707e211d412b81670db605a420b87268aaf1cbc12b8167012201e420b81690aae11d48db8e8f1a9235b46858cdb1d0e1e441fb807301863e2212bc09100f21cbc2ab81791f8603d412b86fb01a64b5c08e8e8a84af1cbc03c86eb0122155c3aa93a701ea11d40b781710b76294c18283230df6034c12b85830bf91d56260912f0a95155e23a92630db604e4a2e85571e7605c42fe473189be3a1a397c0791ba51c9e6a48cdb1ada217c68545578db6155a391c029005a353a381c2a91c451c069ab8d8a8df701e42a545fd9d0e3a3c6a98d991ada1bec685411b823605ac0a9925305aa177c2fe411b8922011408d46eb86161baa37dc0e707ee455434b86ad00c21e44746926d1a911bae1ea80791ced1b9679886b6801f0efc00746cb82c2362a35bcddf199605946994687888e0e941d5848f0ba23002331c4df0c9f16dc76b409d813a397a22fd4710d45080622f8e531c3a088c684409d9cb2342472a8c3b1b25018e04e84c100c5046e900864e822b046c10041138226058c0b28d20822732d40b08cba80c7045408980632691193e24985bb0bd620ca319c3d111c5046e223811a8c3f187c65f4623862e0c543628a768c3f058c6bf42d984360b620aecdd902ba376a167c62d059d104e20983ca846b07b411a84108c03137c0ce45fd8922011441845e58aa62c3a2e3c2d7183a30ca2ddc5d10baa124a242c05d062608ca240c4850901160e1f38c4926d649ec26188930032043c600456b82c6331a2b4c07b01324c8426090b28a47137c6df44e990fa148c29641f583ea35f2255cd9d02c6338a03cc0790cd5104e4dd83b709be33140b28d2c87db27e44f984cf13e10fa618b8feb1ead0f561798fe687971bac19e42d9843e33f20fac1611a45040e5a9833c80f319b404881030c2223bc15885b100f218ac31e863b03ea304436641f58206024433681f50986184408d807915160f9c50541f5812218ac308810311de111c336860524ca07d498b807904020b6431e817514aa124c1b491c51ae2309216cc4c1020616c403c807f151509d62668c20835314d429b8aa8820701e40fa81a90cda0ac413a83270206508213ac1f5035219b403c809127d609d408e864106ca0ac423582a7233612d413ccdcb1b9a137c6e741a98cda0ac40fa8079098206a42178dca84eb0f949f586111aba019c859844c8403498c936849283eb19b4158807905e250820cec39d0d0d046e08a8113226a046a0aec4df1bad01e604893eb0c2218ac03c931711de05ac0b8816f0562057433691a9033a4a4c32084c3203e0f9c4e9813d07a906767e180f52352111c30290690926150c0a08f0f234a104c1f486410fb632cc09e83d514be39d20aec09100f24c5c0b582b102de05c430888ef0cda067494986410986407c1f3815c833b0ac4308862b088e18142498f0f234a104c1f4864102b9033e929909a81970e9421a4079819e01e4193866d019602440b793a70206184424985e72526195c0b582b10c561904261897f01a607d2081c70305ca2ab455787471565032e3368fc301224fac03c865702de0c9c308862b088e181496c80cb070e13d478d82750c7a13041e5819c80f30ac4048861107ca19843368fc302064a4c9d3844d02ce01e4320856d05b225fc09ec2e510c1040e336809107ca03d47e193eb23520ac4067813d10861304081413d8c2219847e191a90562113478790230ad6040e4e981a91c65033e067832702d605bc158866d02064a4c9d3830505e2130c4bf8e711ce635a46a083e700664462081c0cf064e05ac0b7866d1f86024415886110c56111c30292d90926032c8d2838709ea0fa432082f112fd033e04886110cc215b41588103019e04f40b3864105b104f604883e501ea3f0c9f591a90c2219842b3862b089a05047879023096a4bcc1f68af525b215ac64b813d1b662f1c64782791a26334a081c0cf0c823f0c04880f505621844081816724c601e40aed13d12fd040e30883e5089a050425a83ed0c2219842b3862b088e4b642498a5502820e9c57a40cf8122184477740918322033c12a8090819f057411081030cda080426080ce84030ac43cc844b1b99057607a82010956033e081822102ba0b94048856905ea033c274456995622acc1048aaa8957024411080f5040205741728103098212ac1938ab115663ac455744ab8956)) (q (ReplayFast.packedGroup 6 0x33c22acc1f3049a38e22a8c5ad1f0615dc7bf8198858b051c46a88770b9a3dec8c085590aa20b123d9c2f505de0bcc48347018e5e0552369c5ed1fe10b0e16193688d930e949f946278e021e422d3c0411c55156e22386050ea912fe20c8c5f081d114e44a8fe312bd085607e800190ea189c5888001172608544db893f08670c9c048855b04410da617792bf2032167a10aca3317220bdc44e8a8f0496226c3bf4001936e10cc3138b1104d6181c00089b7113a2a3c2d38875032222845c8830306423e3c5c287b71ee608544248613028a1f3c3798dfd08723e0c25f83bf16bd0856000889d151e0c842d38f8f0f761b5c5c78369146500063138b11136e064449f809111422e441358303170a136c5af8a33113a2a3c2d3824b05ea08543d982990f9e016c45280e90002114c0f5913a842b2274547824b03e6462c0d08dfd042a3e0c3648b8f0da60da2450ca33113a40cc547489d913a24fc04889b6913b13143138b1127be181c18183670985189e3138b931f821edc376893f27662e12313c9b703224fac547833b05ca24fa2adc611108d14162d884250321135e313855a8867024449f43ff87fe0514128824f13ae10cc50f88a10652092426b80b524be0f9460b817f00da390a26bc251049e275c45083ff028a135c4fd830f0a09135e9e6809111910ffe128824f13ae10cc50f88a127d61a4419485b3049222744fd81ff1eaa2854507843f0b36135c1df84bf0e9a0ffc9cc8a1a913b094412789d70866287c45083290b660924187850524be0f945ee8c168a0b094450b8433143e093c4eb88a127d603ec3488329141e10bc21084a11d5d10ce12888c904a210cc4fd831305ca14140a38a148867094444e88c90866287244ec2511192227418182511f821ee439a86470f8243440e6489d812225ca270c4d5033512de270875b0eae1d147b984b727c5226617192168d2326a444c8b4d0d22248c04884c706064d8c53e83190c961efc33e818b1425021626780848e27133c3894899913226a244dc7b10cfa159244cc8991696226c57c832712460be488d87ad14261d142c5825126fa0f945a448999246024444e8af9064e4f7c181889914fa277412c83151c7922769c68a1291372d2c2f88fbf1425226617a8a12912f45047b0489591be4e3446148918846108459a488b8bd6118c14d488585ea40e237cc2510b320c4c8b282e30df20cd22abc5f704830c5c2ab40818102090243fc30f1239125e3039152845307c42b68575092e08a2349c59d0d2521ee286894290c314bc29a8b8c90bf154c4854857860621ea427c25114f120fe15b87f49063093c4ed482f85be440c14f482d85be440c09e481f828a429a40ec8c9258e23da372c6e50c9d1e263c4890c9013143449a48058612160a3ffc44727a10b3e38688da80f301e4167448180f21202161c07905850f6e03c83da8d4b01e4352428b80f20a2a1ecc07907b1037e03c80de8fe701e46d947c780f247ba3d0c0791a891b3603c86cc8f0f01e477043dd80f20f723b8c07910091d5603c881c827701e409d474980f24eb2397c0791d89196e03c865a8de701e43f9407d80f201f211cc0790471041603c81048d1f01e497a429380f20a4a343c07924c1191603c910c8bdb01e48f645e980f247c22f3c0791e7115de03c85768bc301e42f645db89ce51847aa45d78be2441216ec60704d60b722e9c1570ae301e43158655188515be1ae81b28acf2244774455f87424a722a4d2530a9114ae17c937a8a2b453c83344fd92d20bec47841fd83fa13ca27cc5f12452448227ac8a9022d04562eb85df022a409a279c5970f0d09f613e894487274da47a0437780f24f721b4c3151dbd0d961d88686853f04f447941c38b5e070a146d2f71a6108462bf8bfe836f383c0bf41a3807e2dca0b2c39306ed01e60b2817900f1059603c8749008a010c02085db0bce13d4a1e944717e61454441407982ca06dca2e81a302ca06dc14f884f0abe174c322828d0bb6159c2f484f309f203d40c4866b0366097441890c1227a0a6403c8210853f05940db81a30c82319c07a9156851b1d540db420b80da50520dbc1a3184e19041059471036d082e1059285253251ec612420b82ca176c2f386f323460e9c95784988347059443f945d03461cba0dbd28502ca1ffc2f041a382ca4a9c43f416583464e4c0b241a382ca13cc0d181b7041620b45e084fd105e17a4416829f10122182105c75502c906de2f484f309f2034c20b91c3053606dc5f0875506d2313463d8c3517da3024105816110c1068e0b281a30c820d94942828c86cb19041648c66834705942ed856703464a1414692c50f420622146c28d18cd068e164866d18cd05963e385710346217c0b29459103e215c40f945909e613d4a398cf5110a4a6434792b306c9068e0d1834f0bb6159c2b785e709ea51bc5b3946d110a4a6441f83a901fa2e3c295848f081e31445bf836f16bd15c63e384f309f248b442f85e9053e413c3b885710bd20b6c4798c1490ff19b4613487d81fa06444db486189e6073427a88c511ae14cc89f47c790be4a14416885f250a1f1a42fd43b184d216646982e31229215e5f0821192ca231463d8c3504222f3a06ec0dd07621942427c13901a644bc26093a48f8f068c1a784f30f8d20b62f484f309f220b40db47559f86) (ReplayFast.packedGroup 6 0x15d4044889504aa19040bb88ef064e278a044c1f3015a130c1e483c70ac606440f685b100fe1a7c12c80910e4206a4086808903e3190412a40898bba024426185750ac603ec99a865505aa022414d914503e1022692d810b011205f20f8c85b0ace332427b8c1b0b6e0f2a086c69f1f8603d40ac8389218232749718171031e4bfc0868641053506a604885b10c56097479686d50d9a19044458463228a470c54540ad83e606442d8807f0d3e096407d862b015a097479692cf0c8218f406781f1035222520f8c07f04b205dc0d4c6cd0d9616ec25089dc82ef09149c6850d11ad033e0ac91c0815b07cc34f85b10322033c056863d04a9033e78c84be815b16c43158577032207b42ee85df03e61a7c12c80fb098611cc92d8177082a103c05680b1178e14ec06783890046081c19392ff0c820b5c0b4815d03e222540d482f51b0e37ba0f8c24f062a07c2067cfc306f61a8c32a864102fa033c33f4177a4b607cc0c881ed0bba1a7c2d88159044a15141d2817702fa195412a41778b621064315927302ee03ac32085490f0d089621b91f301a20e24697851683e71a7c2d8862b07821fec2c9857701ee1744308860f01f607cc11284c108a6425c1f7842b267a327c11482590ac206a4731861d13ba277ca158830845310ac1e08329016a0aaca1780b302fe060c07a8842844b18440c841f38b621fec07b821904b2093c18a81d10caa07c671791c31b7503de2d8869f0b2618ac1e0857703e20974967940f061a08a49c680f7044a07cc17a879b0982291c48740f7a71a29bc07b82f5112903de9c68251066a1bfc37e86cf0e6a1f243e08773034229c407b8a6884534b3c186869f281e16c412e862b0ff609642c983c10aee07c484b833b044a08a4303829e867722547de89d48453164c1e08577049e089416f84c10d9a08a40a493068453281446389ff0d96128c9d380f5218238d2112c50d049e16740f8833b066a045c37f86d70e8a08a4112841b037643742a347278936187236ac607108217820f6c03f008a07b49fb876a8da7108c1de86e28d3f46cc34f441f85f23e2c90141f383e6160412786d71c72107a356c52f27751a7e336903f03211a4e2c8933c8d0b03ac3c3450386021a4a229cf1907be39fa20fc775022d0ff62cd83b9083e0ff2195c46f07d635ea02fc6110c524b3c2d8837d0656210402f83d914150b2e03e805e83cb09640e840fd85520af434280fd03ca424c7a393eb042a24542ae84c108a60b7c99a40fd8d0a03f400084c1124e258c165831711a61a7c99685410646257c28188948d3f0c5c165890105623e7455b8e808d3749947c1910b04da41fa342c5050cd5180605a832317aa494c2a4837d18fd141615e8bcb098206449f58601112a1a1448a8263064e14141588a07085e0c5473c468583224fac44a82bb10b20cea300c55b042915661588d248a730c0c89b44898da6122486742bd92fa0af49c6899c857b0af44e5853911710af630089c90ab2262c19293df07ca264415e89c68ab322e417a858104a21a1418687a3138e16ac30785590d331bfc2b2468587ca14344e3460184a218bc27482590cda0742274c66d1f410dc618988988553064445c428993ce0742111c25f03a107a614892e483a3370c00f8188827f47a48aa401f803e370a04ec3df0985025614485e0803f399c43a8d671186315404a8e6502820274684803f019a002c0b8809300de397c7298e59075a11f472a83570e161ac43c88e3b1a7e0aa48f28469256e387400f85e724ba184c225409d827e364c04a8e65028221d46b388c3013a11d423e8e59008a0e9c0499351095a02f40c884cb09a21a6c23481e8813b028409f80951cca07441d883ad074e02720e8c8751ace04fc6c980951cca050446181d100de3c3c05e8e5f07ee455434b86ad0f2222820e8c053237904fe04a8e65027e4bec69f413f82d2342409f8e5f07ee354c04a8e65028221d46b388c30256038c0028e59008a0e9c049935119aa4c2434b86a10d5a046423a8e3b258245342289354827f05ac72980951cca050443a8d671186036c1d88c890552387204ac8751ace11e41b88d9302d205ac68481d1027204fc69f879100661aac3578e5f0d1a1a6404a86d519a902567298d67118601cc05f930901460aa41f882191c3a11ec1e680950e4e02420e8cfc302f20dc46c988751ace11e409680391186088c0e8818f25ae479ca2e80bd19aa114472f80270c010dc643a8d6708f2076472f88751ace039c03086ab0d3e036c0a2849b1f8651743c28d3f06a20d0c57841d988f2137c34241d19c76088c24d88750ed238040ec81d11cd2387402185a51cbe137c0c884e90921088e0b58e5302d2342443a8d6708f2126c4618d3f01c600cc72f80db06e201bc64485a71c3a08f41118836918703d46e148a1a34634fa3c2d1d303d10dc669f838d07620eac1d28e651caa2bc472c812f06820fe423b83710e2e1a7c0838785113b09dc0484875913634240998189031e21d469f81671b26399c05e80d301b633540f48e5f07ee4c2ca1c91551caa0f34261869708a211943508e65025e45ea44dc13325b521d63c58d9301d204cc8f291cd08de39948728e5502da399c1cc8d09031e51740698e5f19aa0fdc1e884df01492126a3e900281e303c40b390b48dab01ac8e945cd8daa))) (q (q (ReplayFast.packedGroup 6 0x224639803f00a6011437f833880a7276423389fc808b1db49c68a66807f0b9417a89fc802b005401f404181ea3f0c2a1401f9b82148c6de4015803e01040448015271a0bec5334041803e0ca49f580fb04da0224020938d061e288c250853500873ad428a8e7a8083165c4fe858104a20bd429a9194807f007c08b8089271a28aa00fc0130122181c19393df060609ac21982d71e6e096404490eb01f6007c01f8b6914562dc4265824d0a3500fe00f82fb0029007e12c8fd3150631cc00bc4a11cc1005628689d880270164020803f008a01540d1801f0026104400a8017008612cc0bc826d076e0a5c17281a9109634bc3fe4043802e511400a803f008a007c20881a300861ff44368091237e215c41a884b10460934174831a8087004c0d1826d002e004c02184d101f6043a021c017288a004c00f80530086015c40191bf0842096c41b8225104a093470c40178026005c01f8045003e1044443828d002600fc022801f0822218c0bc86d0802f00fc022801f0822005c439803f008a007c2088013051a06b40098110835b004ca2340178346004c13680170026068c02a805904da12cc08740158026068c1368015007e011400f8411002606b4431842102f233da0d6c03f008a007c20881ad0996134443341ad802603ec088c03f008a007c2088179052d043e00f8045007e010421081ad0b99005e01f8045003e1044009828d110e13444394015807e011400f84110026068c00a886310e621c442a83011045005600f8045007e19a46ac401382f2007c0d1805500a6011400a8013007e010402b8059002e5114632810f02b605ec40788070fee14d40a38ca5040d043e02a805300ae016400b8c65288a05e401f8041045234bc021880f0fe214d40df8db4802f19ac00b80110b4d005e0bc801703460154029805700b2043c429864e802f043c00b805500ae20fa00bc01f0346011400a8013002e00fc04882351ab21ff2087c045002a01048b68490803f0154029818f021e1dac00f801500264d3c0aa8246821f043c08880150026056c00f92488223014c02c8435021e07b400f841b03460154021803f00ae204c40a87f70afa1664176831f006a50b43f8410f80a6016421a841b0346043c114822f10261fc428187ee821f014c00f8043007e015c3348261047a206c0e8401f80a6011402b8059061a043c0a284350ed60f0408893fb03da097c1558669003e033c4f3940b0eba277a155c05300ae016421a810f022201540d18853147a07b439c809082234074087c1790026068c9b58111021e014c02c84350ed62014022803f27ee19a2123c1a300264dac260824682230154029801500b20aac08884c1086d0aae15581a300264dac3208f40821f0c3408742ab83460d2c1f392a0821f00fc020817b00aa014c00a80570556043c13081a300a6004c04c87ef04a2404a155c03f008205ec0d180530026015c04c87ef04c209443658303083e204a14bc045008237a46af8df30da23fea146c1a30f3209b611082bc848f1d84586423b8b3216f2114c325048e246432d4225906e06fc4414223912e12ba103c03f008a10443fe41ad87763afa0d4c05500a6015c02c8c65099a06b42108535035106b6a22888c8353011401f8ec107f234520d1c17903461fb43e28207035a0c3402a80571f8209442c092c70f7e0b843e6867d0a5e0dc413182b70c0e06a43f38055002a005c02b8297053204440d9858f08de142a0d1c1ad00aa014c02b80590446195c32a828d0345088e02b805523ad081e3e287c3040e1f440d690070de21b5c111944506521f943ba889484471f0c2fc8207835a06a43f3805500a6015c02c832706460c0c3f688950f8a3e743e541ad82f24d3c3e141a98f8606b43178207112a19940d44207840e1f443eb857d035a1fb402184e71eee1f4a103c1ad0fda166425487c4835b17c4a2287e50a6a518c3e241a980a6015c10c824f044505de2cd938281a313347dd40afa45e3d7a005d10b076a3e0c0f186130b5a4f240689069026e01bc005841125c602bc3f1400b81a241a409b910b2376184c2d693c9076a3e0c0f1806f085a002c88391f31c0a18241e383c90bc217b436a802504e24992068d10b088e46ec223844f0baa442c7c186130b5a4f24068840f21de0d1c2b1882b032614449d040d18bc617548858f830b5a4e8444983c10b2210642bb823b0aa1033e12c934b03a102c61278894811307cc2d8807f0d3e022481f81ed27d64c5c21286110c56190431e863b09861b34223855b0d3602c40488721019e2a2c142861e816305dc44a408983221a7c0f9808907ca0ca42d880d10162328c849863b082a0f241e390a904b20c9ca22860f01f601fc26181a9021a12847308e5b1c6a20a4291410d919e4e3448840b181120f940b880b101a21a7c84983270652511430780fb03e616c431586410c7606440ae829f021a0d242618463089206b465e410d8bc21b54136837e81a302240f9810d01a218ac34f81f301120434103857b0b1e16c406d860f1126180c3e3817b0e5e1e841f242078d3e07cc0449093021a01941f283290c1e16c4315852927e60664200863d0a49043621b92ed0d9102260f985b101120ca405a810d1f722f92086c0b50652497c86a8c9c815b0c5444a40898d3e02242e8863b1e59022634f8191015a) (ReplayFast.packedGroup 6 0x1a8a0fdd0930af1078e0c48df8832f412c8df8998815f15fc3a283cf0af24e7200ac01514d9020e2659062802b00545358a6f099610fc25084e30e26261c3ab8a771ee603440448a66802b29bc0418a77032e29d444a8987002a166c2108a6d015e133488a40838106166453782b50f7629b4057c19714ea29bc3a2939714e21d1c0c581e314d1020e53780830a6a07ec53485f509460c5c05741fb94de07ec3dd85a314d907ee0cb8a750a6a29bc3a2921503c71304532408394de299c0cb8a750c5211d408b93bb0c2616b41c18f830a5e29b40f185a3099e1eec111874514d24854223860514ca178491b83c10e76020c1ac419788ea15f4537819714d247d447387ab0f4a1cd476d81fb14ee0ad43568f6083f7065c53488e7022e18bc780419794de15f42f8862f088e29b431887ad0f561e943b787450e6a3b6c2d18a770422299c34f81fb0fc6065a108c5f104ea1bbc35e8e4a83f7184434f87e309e907e612881e483ef176443e41619b06058469441a38afe108c9f1877b1ee6093c2ce83bd04223f5425d81f703f6110c2228672833704cc7fb413b8336068c09d81f9012226e415880910002062412a942105e2263a11dc83103c907e64a2800111f607e444a824f10f60c5415986fd0a4e15920fcc8fb0b262334293858104a2161c4a0860308b6243c32d83c1125605dc0d7cae50ef904ee0cd81a3035e2514466813b27be07e209dc89506422334128825903a200043148641047609ac18c813b05ae3cbc43d43218c1e21ea16bc8950c0e21ec18a92a50eda14bc3cd861d0bb2109403c423b919a07e69c6890e83e71d4c3be41af83f208ec1358303000219ac02193df1062096418c81f30c22195407d82d724a61f3c3f581af0642479c1b74321a80a22146df43198ada195c79b41f39062000418c940505ea25dc0f9842514422384517431984ba062211dc23b162a27fc2c0825100020c6437f874502ee2c040f98996863311644ff423b83f24c1c00080430cd6051c11d80150312055c7cd423b884250742668f0483f3164c91d800104aa457a0cdc1a30b26191c2cc80010cd607e491d882f0086133c44487bd0f7e19ec33e8321010a066c59884e51bee2c04534841b26de06220fcc1f90c8e19ac000858104a2074429e83e11e76010c267823b08361a8a0fcc8cd012225da0d1c1a303f229ec1278259054f19ac0e841f983f22d040d18b43054e28449638abf06064d8c4d342a7854e1edc3768af700864ecc49042a783463f045a141f983462d0c7e087b70cf215f485f89208347269c0d18329064e29ec57b84671241068e4d382a7034600043ec81f90cda03ec73d8315061e29ec57b93df06310a9e4d39145229e10dc00081a30fb203ec1ff8089238e2ccc2108e5a83f3269c8df8a7b212607e20d1c1a3000107e62868b3e8347269c0fc8b33084210bc0d141f9a7d629ec127859d0c2223bc18a850d15ee2cfc0fc899e8347269c9f58a7b049e0cec02184cd1cba0a9c0d18e84867737b4266804286330244490418b877a108c607404383162e2c18c8a8d136a4fac021418b8316179218cc18b063217945c5431984320d1a0c5c93d06e22e2c19d8a8d0c961efc33e8319031628c21b8c33b068f0d1c4da436fa1821fd21a4c9df03c90cee4da836f17160cec1a48b8886df24f44da809126c6308c51843498c5e13120fec5f106de07f2021c3490fbe0dc41a3833b00862c3a1b8c7df171217c430d87950cf23e4451843498c1e4aa41a34043a7d603ec1948b870a6a0c3c021433ba7be0cea1a3ca8d06922c3c19383e5068d0d26546846712790d1e2868b868677024449e4321921e0dc4466400b8706002a139c321117e09cc3d28edb00f23f044604321864222ac03c88c1258e229a190c2bd00f217ec03c88c1064222bc29c8145101a22da190c8a7064201e446086f904c50c8603c85fb00f2230418184c1057a22cc45b833b061a0c8482f8894867701e4460881f110109ce3bf88a680f309cc03c88bf05ee229a139c8a704e601e445f88a70b16094431b87ad0e8a4df445e860f0f6219f42b290f9112901e603c82bc867341348328ee480f3229c03c8273a71a22b203cc079057609cc455860704c64f7c78d88950a1a22f2139c2510b0201e431585f705de161c45d86030b1e486457288bd0dfa1df478d856502ee09c41398895116207fc0df4079867222dc19d88b30e8e01e4458433b916e22541278447116a03ec25084cb04b2398219cc8b70bba43e46318447116a082426088ae80f3114463185b1057a095419c88951f2a13a47cc863f00f20f049fc43398b620af418a850d117a183c3b9879b0eda229a19ac24f03c9004e00986d480bf004c02f431f8026180218dc01308650c06009854881bb004c06e42dd80260b7217dc0130b490ba600985c6857f004c64642ab8026329a14bc0131a090a360098aea84bf004c25e425b80261e3a123c013093d08d600988468453004c390422580261942103c01325ad07b6009883c837f004c41d41ad802620e20d4c0131065068e009878c82f3004c1e1411180261122087c0131e650096009802480df004c03740599ab6209c6e340578c56184432284c480ab113c3804053828e15f485f87a51f263c2415f4045802a19b201fc76d0d31005600a83e5061a0c9c19485ab0c1e)) (q (ReplayFast.packedGroup 6 0x2dc63a84df073a008427790ed08ee1c5439e8c5a816f304c01d8c71009e310427884ef09da03c40b7816d17fa31a463b8bd90502087c01b807718de02a48c1869501c203a4338802917c500ee01d8c75026e1f6a01dcc130756013c620802109e213bc099884301e2036c0e78bfd0252049c85a90e508ea00640708be30052315c146882118f230e41d0803b016e2f6406080771dd902de27880b9016e31ba094c0f117fa073c0278c4109e213b40b7816d18d22f64060821f25721a5c36181c11872078462b404f826a315a026c39909de13ac22b83548097074c0ea8c4104b631e2024c4ef09d60d542c4838d18de121c8dc40219826013c02684ef09d600840788bf102562f8c62b91e703e6114436086f7046100860108c56808f0fe409f402197fa00845f182b102562fc40978c7501ca012c0248047009a2eec27884ef09d609dc303848902de05b46348bd900ee19c433a86950d7e4ae497381ab043230e46fe8c2e8043013c5dd84ef09da098438b802117e2496c93184750c0e0a141ba868718dd00860248047009e013409484f109de13ac09680e718ea4bc411186b90d8219bc37b807700ea2f645e180cd224e0f341a98c6b08da0eb4763802100dd0986027804d09de13ac35d87070446498c93e8bf108a208c6096835518ea11b4635422389e213ac13b829103e107ce27884eb0db61da413b81f1835630ba07ec5bf04c100fe22384930932129c1c3400f805e02449f58611007e03f400a831b0de60c9c4778aa5088e0b745438a9d0afa0be4007800081fb4fac160403f805e03f401f82f512ba0c6c502400f828a003a01fc0fd03e2091450285ab062a093c308803e83e300bc048831b04d6015a07ec467005f03f433688d305c217c416b9219276e258c017895e836314bc29b82b8822b0c9c1394043864206c42cd804301a207c408a8f79060107c64b6818b85ae236208ac5f1059d03460218f0101a2010c19081b1022a062c17084f912bd062e22386110c5615fc0f8849b03e613b429a818b273a0dac3be877909321cd426c86170bde17dc3aa85ed120e098c405860d046107ce4b4841d12ad07c61dc859b0ffe0dac0c5896921a61eb439483fb099a255a068c3cd085e010c0d883b9064203ec78081f101a225220f8c1f109a20aa20f8c50f1d9a12844af418b8afe14d4279871b27390456264804383620c841e6862f03e210bc17081f30c5e0b8402182090c5e0b84266857f022a1f743f0894b192a09cc9f588950da6068a08ac62f05c2166c0c5875b0c5e088c1704043879a4fe431782e10772166c02189550c0a163c607875b0f361cac13989470ab64fac44a8b230ef61c7c387834f27ce142c24a852f0e4e04520f8c1f121a206c431782e1068e06c431782e103e707cc9cb43479412259a0f8c64106420f3421781f11c0d0cee4a282d7119907c631781f105c10c0646882d712b506c60d88301127108c69548894836309cc1188937064206c4465858d0efa1cd419d8a47126224bc1de8209014224b40a293eb113e22520d8c599127206c4307859d112a43e419dc90d271a232a118c30112720cec2ce81b10462225219dc3210be21c344654335899624ba190c3cd123d0c0616b88ca85c303f44b042d78b02094416b831705c10b5e29b82d7070a0b7c17191871e22245c1c282d70a6a14dc29782df05de461c0fc827306462f549b1905f0602240c482858f21090b5e12886470cca07e40e882d7062e471c74082ff864609ca16bc48307090ae6822896681ff12842f8847505720b7c07f42b985720bdc46d42b98c5e199c75481431ced0ad610c83348567503c1394275914a0c02118c60f255209ca068c2730afe0ee421082310c1e16ac954825d112a24449f186e30ef617247b980d1128d08c64a6859b0a6a10842bf85b90f0619ec4a38223899a13920ddc669019d05f6005921c8177060c0be80cd017502860f180a1046206ec04890e126b644920ddc231279e06ec1938615049e096411188db12120bbc8c741bb84624f3c87081ba84630c0c04882df0c0a08c419383231212236c30a826506d2259c2c78ae518c108c69e2823104ea21441288bd503fe0c0c04882df1212181431485870bee259c90c858f19620d844b58ae5125206fc3be8427127109d61818091037508c6181809111b621440ddc61504b202c42ac40a183c609d404882b305be0ad41918c2311a2231411883171f8209243dd87b91eaa1ca47f488cb200a136c0dd823d01420ff4260881c856b09d404882df016208c2159d3cf04ea024444a82750122078c26080fd0c961eec3a292c9103909d632382238cd644920fdc3cd098501e69f5807883c7130c1e6813a832f0c0c86840af87821dc202dd3e708de016a02fc1e303f6017c0cb8b1d094203ec58e8819015d065e02f8222815f268434f8b0a80bf07ec21180af00be07ec2bf832907ca045c2cb85350b721df43bd8f4f0e6a3dcc15c86190c3a17142508b0301a22c5a057c1fb00be266c104899880bf065c2d993eb0c22198405783cd27f2265c302855b088e1d242e98189115a017c09e82fe815f4fac0fd89c3079a017430893eb03f616cc4ca80af2229088e9f581e3134107ee0fd821183220af20fdd3eb0579078e317866d032f46fc0cb8475079a07ec0c482bd03c6424c2e5852d25da) (ReplayFast.packedGroup 6 0x1dc34b86b5261213340a7400789be0642001c1330092000c003811f1fed001e00183b1108603c46cd8049090e11d40998eab024205b40b78d0d1d3201346868e9f008e07440608007072a3ab4025c2fb1ced011e0f58e76800f343402380071cee07bc0f581e11d5a0b643638e24800703c46cd8049090e3a7c23a8eab1d4a0e44025816d023e343406180031876011c34a8e9b067e1a348f291a508ca352c6708a2906c5012e63e84890c0e063473b40498266049486781231b360124670807501d2352c61580e11d5605b40b788a51a1a02fc025404d9d560fc41fc94411d3d012e017810d09a2132c424404981a604cc0c7403d829e00bc265810c807703c46cd4039a296019478b403782f24f5a019c3a72619008e019806b004500ce1b08591208a18249268033076610b4037403386c216440a591eb208a008c1d4841080470d8430486928043008c2b7400980122fc401d8be301c6008463a808d00c21aac01b8c6b00660eac276803907e20594637805124f22f0a01cc4ef09e200245f8803b17c6038c02580390ce200dc635803307562fbc5e1807317b20f7c6b24021806600f40108bd9006e31ac1ef845c807b01c4637800917e200ec5f184ef09da0fc463b847d06f21c2c3588790804313bc278800917e200ec5f180e3009600e40268bc300e619c435586950cde01c463780330042013c3c880a308ea0db410c854f039e06f461c81c5003600f40248c40809f00245f8803b17c6038c0258039009a013c5e14071806e31ac722803280a300245f8803b17c6038c025803300720fc42038bd9009f02fc0398050807700cc01b8c6b00760272025c03718d600a45f1846f006e31ac019802917c6009c5e180d7075603bc0878c568067304c01b8c6b006631d41d68c7100122fc401c802109e213bc0a0804f17fa039c0478bc3004e031c03a86710cde1a74345807117b2033403781cf00961a045f18391267e45ec5928c6e80e300245f880e700e1012e27784f100122fc40278bfd01ce023c5e18027007201d43388c71018e00dc635803318ea0eb40108065039e1a04025839f18f1023e01991a518e9013e0198c75006e31ac232803718d600cc63a83ad009e11d4256404f80122fc401b8c6b006631d40478be301c600a401c84f109de1e4435586710282013c5ec80cd02d2061a047c46d23cd00ce6098c71006e31ac0048bf10072008427884ef00662f8c230846f065647345fe8bc301c2009c03a86710d560464046c00917e211e463b4071818600dc635800917e200e401084f109de19c402886ab07e20fd408c8c6f08ea420a019c03318ed014627884ef20ad013e01b8c6b00e201cc99b8bc2806700240198bf0807700dc2378c6a806f00dc01d8c7509d613bc1cc835508a207ec1a9403b806e13bc275804f18e20ec460981410076084c1aa404f89de13ac01b839706a60f445e1804da34a304a01dc03b182500de01b8c128097091c62b404981ba315a01ecbbb03a6076c0eb8c57187231e461787b503260a849988521050604442f04037805a00ec01b8451007a31d422b8be3027245fc0248bfc807b00ec37b8709005a00245f88039004213c4277803d017a036406680d300a231045ec8bc30096075c0398c3918ae30bc33781e901c62f8a01ec03d18e2050401d87090e2a00b40048bf1009a31bc1ab8c76809b1bdc0048bf1007200841d38093039e01440648c41044a315a01ec141007600dc2288c8280770e5c1cd8c7118f20bec62b40378dee1a9c383872d0e121c54016800917e200e427884ef09da00dc5f180e306a23904337827700e2024401d8bfd007a2f0c039808f011a2f6422080cd07e20dcc63780b918ee31c421484df0eca31d201ec0370dee1a9c0048bf117c60d44277802d0e1200e427880e30cde00ec20b8bfc80772f8c0af8077007500de384802d00122fc401c84f109de00dc07080eb0cde00f45fe4037806e479463a40498e1200245f8803909e213bc073866f007b01dc03a803b97b247ac5e1403798ee1c1c39f800917e2008423c84a509be5174638400980422eec27884ef09d600ec6358c1318ee00245f180e924b611d401e8c6f230612342458c75073200dc1aa87110e0e1afc39f84a509be31c41d29251108609dc14581cf03e100de0048be301d200dc609403d982600245f1925b08ea03a401d8c6b09da13ac21887170e0e162401bc4512399002660980f117fa04cc01d8c6b005a13c427780e5007a05b45ec803700ee19bc33887090d2a013463a804908a2002425684b1074e31c40018c6e801300ec63584ef005a304c0788bfd01ca00f40b68bd9006e13c403b866f0e12013463a80090e1613b423a8487086231ba01ecc1318ee04cc01d8c6b004213b40938475007a1c5c39f843118de121c63a839908ae129426f8ff718e100f660980f117fa039401d8c6b005a13c427784eb0e0e013463a848718de00f41c7867106a601dc03a83cd17b219645e1403b8152439401d8c71009e31046098133024e42d405b85b718f102de5dd8c57089e0abc04582930c2645a2054c0a901e2304a054cc7717fa00ec63880b718ea0e740278c4100422eec26f812918de0e8c1a28c1302de05b46348bd9043e0fdc05480a50d2e0f343a08bd7263e182422885b7094a31e423a83890a3e0f6a094c03b18e2)))) (q (q (q (ReplayFast.packedGroup 6 0x17c40d8861880130024260866d09d2014a011c4c111b201dc4b68009005e008c03c894f094203ec0c4866d1be901e626088d900ee25b422386110de61ecc185818903bd008e1938023129e4fac1f284fc804708bc03c400980ee00bc260802312da00240868273011201e6470893680131304011807712da002404989368013130424184c10046236403b896d0b02246c1df827327d622542d484d706120022011c0790d8a01e4017802305d6025c086843f099617c488d82690de9025e13982eb27d6085c44a402380f2008c01788cb0136025c467409b8be215f4408409784e64fac434889480f3008c03b88c7123a243401784cd0b1617c440885c3021a01e444a4023804601dc049891c804701dc04b83f1005e0f3422882eb04e6022488d80ff0f5a25443b7844702fa25ac011945712ce13fc96984f2812f236c049c08904e5023e267847e80ef175c03b408d90ee19ec267909080ef13040c54073828a0284139400b8706002c248406f80de242416b88c480df09cc0398505120e01bc47e869f11f207f4482860f0b560f94954825d061a225443288f480e701cc03788fd094203ec03ac2b11d1101ce03788fd099623fa038cd7919f23b52037c02f04e64fac44a824f00e223e42cd88ff077e1334312864700de09644628c4b269901c6038807311ee15fc47f83bd07e2184423a86470a0a01bc21193f911f6111c0be89050b2e223c3be877b1e9e1cd438f84f311520f4c1c783410be64b443fc40738c2203dc13940718d3e09ca037c9090a5e14dc29a8903120a183c037889500e223d40a488fb208a23dc159804280df14bc4848535120a183c2d585290a6e01bc4814071921214d49de890480df08646fe8f59120e17c415188c480db0964144406b81be0962030c00f0579014e12c80b103a1014646482d71251013e19b8a50809b389c728821d1a1d012e1768052809320bc241404782c23752001c5d5000500f639782ca8077133c162400f801e064201cc3b70d4500ce3799406801b1bec74040078086217a002c971028e25ea001c5dd088e1a3a000c0051d52001c000803d1d49000600280011ade000c6a586771bbe036c0248c030c4e09dc0488f171ced001e00280010cee00bc0028ea9000235bc0018d4b01c6001c904800526ce3aa2003c0051d52000c1ce83a11d4a3ab402586e4800b00046b780031a96038c0958039000a366c0068ddf000e041c7368c2a800f3aac0008d6f1bbe05040018d4b0d3a1aa40038790801b00046b78eab0072000c6a58ddf028200340488007180500360a080011ade3aac01c80031a9609dc313800788ea11f474f83a7096500167558039000e3a940018d4b000235bc0068ddf028205a468680c3000a3a7c1d38033012209dc04d86268067000c6a580011ade001c752800d1d56377c0b48d0d0186001474f83a7028230f2006cddf26223aac01c80071d4a00046b780031a96038c0958d0d018600141fb8e9f1bbe0504a42876519c2431c06c930900661a5c34a84650d421a3474d8109012e0e5c1e882770372003201cc451000e00046b780031a9600e41d683a71d3e00ec9b6879080773a6c75280011ade1abc38c83571d5500e6228930d1bbd001e7878dde8007377c01c8ddf0076000c6cd80bd019a34340038ea9000235bc0738eab0cee0fdc40b806080774aac6ef400381d6377c00191e51d5200ec0c8803d89be3aaa01dcddf01d6479400086771bbe04e40c380cd1a1a479c2378e9b0ae633840008d6f01d64794754812d08a200f475540039bbe06246ef803b0006001c8f3841719c211440008d6f1d5204b474d847502d23aac6868039007b02fc26f83f70c6500ee0038ea908ea00046b78d9b01ce0184358871d025a000c74d839918b6001c7548eab1bbe137c01c400788d2001a01cd45d1d49001e6ef8139000e01b49814007800e377a001cddf000611b41d68007827212d2001cddf000235bc7548eab09220d1495d84611d4a07646cd40019bbe3aac0008ea50006001c1fb884d1a19001e00190e518fa000c3c58d9b01d20004752800708ea05b468680c322aa1a5c38291cd08e249442378e9b01da3a7c73b82850d0d000e0018ea900023a941ce8eab09be352c01c803b1a1a0fdc01e81671b3630ac05283cd225d00ee01c8d4b23d600ea01ec0391a9604cc0c280d3007730ac01d40398006001c23a8ea900023a941ce8eab09be352c0788d9b01ca3fe44748451007a33841f58038807b000c00384751d520004752839d1d56137c6a580f11b3603947fc88e908a2031c01e9319079a00e698f80391d5600047528e9f07e6001c001816d02de0ba42088e99061e243201ec0f11b3601d4001800708ea3aa40008ea5073a3aac26f8d4b01ca3fe447484510d161acc01c816f05d2053474c9417062608b201cc0391ced000600380031d52036c01e8d9b009e066c08f91cd1a96012409780e50002013408386a1008e4e6c670404fa8ba001c228803d1b36000c7548d4b06ca04bc072804f020e00bc3508050808f3aac0b6804680a300f46cd81331d563fdc8e9816d19c2011e0238d0c809f474c615403d81b62002003c1270246366c0018ea91d5605b4686925b1a96001c75280db009200f4026d471185500f66a580e51d5204bc03b81070d3a1acc0a682bb007901261a188e8808f) (ReplayFast.packedGroup 6 0x462097c21904b202c401784cb08ea114424e8a34805b00bc48f802d094210fc25b412b83120ac4042c66b1ba5017602e88910466021448f4129800e274a093c1390262479c57a412585ea0b9450641238a62115208fc25913a6074208dc11b12a10426075826f00320afc060808b229e419c86b410384ee11ac14a8bea81c304244c940a9861e0c5400a407582060e12003c123000e01d4044832704ee0244054892f023e0384496411fa7d60f94404889481c318940038123001e3b94250843f0f2a3dcc3c085550e8502a60038123001e09dc0488075064e0ac407080a91dca1e7433d872a81c3003c9f583e5112a0384266850d12ad038644a83151cf902a61f880070246003c13b8091128e166c21080430e8e1a440f1859301e2181417785871f6606bc4a54075824a09dc091809101c2043425080a9000e03ec03a84cb1225038605482770246024409280070bee4fac00a824f0b3a03844868861048a099418a875f1f06153437440e1a7d6005404883f1023e13044898747121d02a613b8123012200bc0a4800704ee048c04880a91dca1e543768797112a0ca4158830f23324ab2054c2670576001c13b8123012217dc08693eb112a0c4468c8797013a1b9a003c2770246024401781270bee001c8d787931db6192c44a80e1025236b43999239015104a60938007235e2b3c3c940e18056038432640078d8a049c2cc80068153097c18f8f5512ae0b7c1248317099e02a2003c2770246024401781270aae4d9c00384a103ee069c4a380a1028a20342608690800f049c2ab93670a5e001c2bc8123024e155c24d86290142078c0a98605088e04a409585e104e206b2095c129024602840a8815308ea09dc0938557093617dc2ef812b06fa009410182651eae0fa43dc809d0dba3fa413f819f287d04ae2ef82b1092205d40b98fdd05aa0c5c8cc412983c6048c050815104ee0244158802f024e36b432487b90e6a3b8c24d812904ee048c0488dad01420ac424881671b9d04a63028f3d204e13049288f2508f609e2003c2770246024409386292216184c6d686490f721cd47718a470936001c05081e30c0a111c2f0848f07020aaa003d10b04ee048c048890f0982001a093c2770246024413e8277024602444ad802f08a2130449483bd0672254422381270a5e1b148d7891d0f361e5405087451ee6051425d8dad02fa223c4b541278c0a114413b81230122256c31285f705621b14132891d014204a47ac896709d604ac4b588db05de069409388e51c06254421c86130fe504ae13b812301223d644b385330cd63a42094c27702460244362891d08a202840a2826512b617dc0d0812912d63c5446d82ef0ece09ec4b386df0db2411436b8f9312521dd41de88950976139c6d64129824609dc048802f034209942fb827711b64b94177827b0dba1b8437e879f21863b9444a935d12a1049e31285f7087e173c34186e10f26167c7728bb0824b09dc0918091005d048e1398277056206241789422823f010c5ed411d860a0a7c000411b85ae233a08cc04300a1043e7c2898082130c4c4c6410385ea0b5a054cef70c9901264e285990be20c5c46e897a804f120c054400d863a02447e180f50026042400680890cd500362088383063a02447e180f500260124854903f004e003406781830b32040a013c219008220a41e080f5163644bc0e88e8f1eaa0c2433186391d9e3b4c68b80271ae90426854800b01223e5c20a85950b6219ac0068183020746a433581d110520cb47438e8f2476137c0dd872513bd003607a816b1052072c006401388220df4303848b023a1a1c24681670026081c11481028093042485483c1203e1054335856d0002046c0244109a152041e26384c32686111c85b4103882a15b481240bf93ba0742025c04b04e5017e02f8014809b02fc02640958c0e0252074c6a30b76040c26f80e880b74d6c0a28327061a02449b186072082096406781d113be502c42784cf0e0500860c48091004244940b5932c804306249ad8189012209ac07a9253018606240488f3704d6031c8708575114a105c9298275006e07b437980f50c7a016c1ae90d70042147c02040378fd6130c1ad803681ff117c7a040f78022112a078c009119903be0ca857681db4a0c21d874a81d305742b58d8881cf1a24941402d80862492003c0070059031652885531409028e05180e714a1028e582885c804f076c01380c50abe028a073ca49099a28b2072cf110365038e71e8d8f02c63342070c4cf1b41037e2688334807b16d401e40dda1221e9c90140d988a20282064c3331bb1031ea2e935e818706cc24b40c181d6022c0f3829a817f269467f821b1a0d0086010834c817b15d41028203052d02e60f081dd053102de0f5887881530c24000402d808624a2015c31710fd00a60138029005a32dc39183eb015200a4015802d1a6e009c65b872324f6142430540a9804e00a40168cb701521c8a016c02d016d02a61f59368805b00ac01680a9052238442378214816f02dc9538dd2816f009c66d40a9805e024415e40a58a5609ca04ec627113a300a04dc2510009025e9ff8b3880f33a343988e8e80ef3e04029402385ae2342004c00911a213044ac802f0be23e443d687450b1601dc4ad88d104a205dc049892e8013002403b802311b617c47c887ab0e6a)) (q (ReplayFast.packedGroup 6 0x3a201cc00f002e001400c90d52346006c03091d501d1006e0038607002e19ac82093690b0500660038017069632143b1400f800a003c003801700c2085433584c1008e0e4a007c005002e003c32080ff07c213041c9400f800a003c86a82590c82468c32186a30a0e0f5c7dc400f800a435412c86290cd6468c32186a31f720f5c260823900d604c40bd8c2d1bc5001600282a7000a07440038607002e18a432086cb03ea003c07d86110bce45b2007c06128e2007a002c01904a200140078971002e21ac6c5400f84a247ac6c5800f009e277c00d80391491006e1568016801f09440078d8b049e019400a8f9b066618f46c1805906522832002c24f04a2006400b8629000a003c00d83d900be019400a85b50b6627f42708a0c80bf001c00b80d722ee18a41ec841b04a2181c0a389df0b6a16cc2d791d117d228945248a4506be13541898d970246073200dc01b003100e6194817e8037005c1288005001e093c8f580390c7a006c032801500b2283404493eb13fa238450040598c5213844fe85b500c61fec1bb401b802e09441728147067a01644ef400f94822814007801a807337c4128824f007200545028421084627f49e989fa8073094400b8147069200e402cc421084628949e98a148033005c00380191e82160c023c28f1ba5006600c805900ca011c127807309820ffc02f866a80e7281400b89ff0cd61d1c02240478032016412580150cd6005c0238a8a80cb09445014059802e2a2c00c866b009e011c4ef404f90de005a023d3eb065226ba01cc2511481006e00b814705ca013a00cc019002e026c6024019802e026c65c8d81041e005c1728970800f005c0488189000e006400d8039027a0c146c0809b0d9500e600d8019007219ac7cc82b1008d00e600b809103123baa00dc259002e02440c48fab010a005c00c8007012206247cc83050c3d006600b809102ae006400d80390a02096201cc01b0032005c04880612426055c0c4805903fe16cc87c83251f2a3d4c11f86110c1e0b7c31f81c9239e196c201803880b304a400d86410032005c0488061000e062427b928f24963c942608893003d006e00c8017012201cc0ab4019802e02440954007800e19ac00b8019012201ec0aa9321000e18a4030801b0d4a194c31d81048037005c00c903b00ca02448a6801b1c1206240ff819905a6016200cc2b1000e006433540638c52027c04c859300f9006600c801b1f32011e00b8091031232846db4019802e02440c486290a7a43549b4903d01aa322c3b1859300320f140f5812100d6016200dc01701220624314813d060a055c0318d81013607d412c903d0ec60b0c00d81eb046e16cc08180e1008d001e00380730239001e003801723d602440c486291bee0ebc1f681f90b6a0f649e9807e80e7001c7d0811e80df18a4342405584520a1a021c43f09421c4a016c16b0815005e0168017005e234413980890086232c3a38022805b00bc016801700aa0aec6ff405580aa00b400b88c7087a01bc0114055802e2342016c8db002f01540f1802d00e61b1403982d7002e254448e854112d6065c90c85f312cd01ce00b807309821a44049804280e7156c13182e3098209cc04493eb01a21462037c073101901569fc859308a2005c01780a126ce02b402a810d089624b4057843d112a25441258089031209646df405584e602b4003806f0bea4d9c01780a127f2164c228805524761e24044822d099e491202ac0ad000e01bc9fc84510cd6022402a8788815b02843a3802e81434fe400b8947000e01bc0508b2700ab184430385930c520c0c135807706321bcc0d4842500a902862fa936712b61664120408d8cd6033a03ac259017d00ae03a81cc802f00ac00b8df700a608640178e8f0592470c67680db019a3b4468d842301e5005e00b802b805e11d4399809301bd005e015808d276a005a046c641011a005c1868475014246740a1846a8143001c0378475005e005c04684a10056306405081891f86031c84880890eb20e2c39a80ad0666291c74e8ea11266130448f40ad81423f0c1c58e571cb6247c86c84c1126502860648dbe8057005c18680ad0056001ca19806e811b11d429e90d509663cec01791c709423732016c00700dd005e0168301005a234400b802f08ea03ec12884a10162393a016c08d08ea005c050802d01f604bc01780b11c9e094401187470126232a058c53d1e763782016c02d011a028400b802f08ea232412880fb000e1284727806f04b24f7c485864105c63a52050c209005d0236335802d802e00bc2658eb6804703c44644017804600bc04680168047008c00bc01712b6234408a8895049609cc19387771225005e0178475099600b400b80b10942236c44a824b04b205140e881191cc2112c22880a1123a464c3208e46816300b400b8145000e01bc0588539134502c61919476802f00bc2658115005e09640588016825f00240fb401788ea005a08ac32904e5005e07d8016805b10fc01784cb09721d447e28115005a236c857891c805b00bc2658629025e022419488950162096402986550cae00b46c885930c761b32097c18902ae362208ac2ff112a0aec21f802f099612e43a686d704321674058822b025e078c08a81350fd2068c2608050826b086412c80b1005e132c04481198312370208ac009022a) (ReplayFast.packedGroup 6 0x56006842f000a27744ef8d13099637b2007c00700060c0c0078017001a08147ca8259108a00144518d38801f000c00383030c523cdc0078015063218f439740158006001c1818f37064e4764006800504d63c4400992fb00c2030c10586a28027001c00183030fea16140f380e4801f000c0038303064e476400684c304d6181c08881550ae203ac04580c101c9003600380030606181c31485932082004c18c800f001a1cbc79b86550f4100360078003000e0c0c00b80131f2a09642608005040608143f5800d002a13dc075917f114600940448fd1006d00560018203000e0c0c260800f0fd60b4c009860720760fac03383e50d2500360078145000e181c0018303002601847ca800d0b2613040f189dd01da277a007c00d000e000c18184c10026112c7ca825900c20014870800f064e51c4650801e8027001c001860706060d9a007c259001a000c00383030982078c00280170d9616ec4ee849d2815003600380030b260c0c2608607208209ac3148c910de606a407c800d23b21c043f58319032d0036003800304d6181c18181a9046a016c00b4005800e000c1818021002d000e009800f000a003400181891052006c308816f000e181c314864109824e9c2f491470535004e0028003001a003c32b802b002e0624414801b02d605bc7e186410c7a041c8d18112801f0014006801b1f860624001816f01121844849844d274e13049f580f51052003c58d81d11a263a1a006c003065a19ac00b80050312000c0b8801b001e20a40098e8f007242a4006882d009d004e00b80050312000c003866b02e205ac00d800f1f86181c31491a52346102c01c80551f2d000e0098003003600140c4808927d6505c01e801d016602ea009c013000a03d458d82a68027000c00d800f002e001407a8b1b0312004c044925f0016502c9a589df099e00640c1909b038e013400a86230075006600286230059004e001801b000a0624003801323d603340b4818f2386408c09c91470536190400c40138036004c01f9417007100fe00281890006060c059803c802700140c48003030602cc009803d8006006c0028fc30cd618441f2844d007e4e9a009c00510523a3a001c01b001e001407a8fc30312001c314813302ce226c0098207056e000ca0b8019024e130401c8eb7090a3b4201cc00501ea2c6c1538251014500662a580168007006c00281890cd64fac0548017000a062400d866b217215749f580f507ca010430880611f8604cc103800f0c52226c003801302ce2c6c3038019024e000c04a828b0982038c9998d1308de12ac1064019802e03d458d8189081a34f400c89de805b005c0c491eb019a05a4955840c8057034c031401b803600ac335802d002e00140c48191001e03d458d804508423974023800f002e001407a8b1b031216cc1948c9907ca02ac8f58169031e04e4163402d802e00140c48191008a13342688a39271a2c5a015c01b000a06240c880f5163600ac8df804703a100ae00d80051f8646e40c48191001e13747688ed500ba13043ef851d09c21baa00dc017000a06240c8800f01ea2c6c7e180070c520224153866b139a006c05a85b51f2e42a49e98c9b005615d426181c3021606fa015cf9724be0f74016401b8cd602341a4804313b9003e00280f516363f0c0c481591bba3c3ca2e83cd01120a9c33584c107be003c4e68ebb0275003e003860702b23f0c6ee83df01b6470c1e0859301ea210ca2e8f0f0c52002c8a384910d260a7420280ef03650016002800f05be006c0158569009e00ac00780f7003619ac00b800f000a00ac97d8df70c86055c059909b0c5211442608039019e016426684cb199634cc04b809d007a02d46b08175036d016600b85a1199500e600d866b002e003c0028007005637dc0ab86070c52133c2698349007237c402e8ccb1f2e02d402a874e807300441f1402b801e006c335864305be001401584c1009e1a8c01c842f1e4201bc2da808d0692133c747404f818a0e1420440398cd637dc26080070c0e1a8c7dc82a7139a409c8ee8c1a80570854007801b0cd6190c0028157028a00ac01c80eb00de04c416885b5061a02341a48881047500e633582150d46130c1ef8aed03c500ae33582150d46130c1ef81fb1fa245fc576813a8037003c002815700c2022432091bf00361a8c21783df1fa213048bf8aed0475006e2fe800e80331334022400f800a055c007801900c20224015801b04b214f486a8cad0b664fac2598005002e18f40378412803700ac00b800502ae00640448061001e006c27b863d01d645b40378657003e0b4421784c10261006e0158017000a055c00c808900c2003c059909b000e181c314801b0b26130401c80fb008e16cc3c386cd00de183c20983df0211011e4ef89dd11c231ca01cc01700c24fac02289df0e8e20c200dc017000a055c00c8089085e00ac030801b27d6011468989df099a37b200dc017000a055c00c8089085e0184015800f01f6328c2d9801b02b603ac209402b802e00140ab80190112018400780070c0e410421786b725f61a8a00dc329010d006600b866b1bbe3c4409284fb0055003e05980071a8601ec81d9145057d00160028259001e006c2d9801901aa018a00cc005001e005c00d80610032435429e80070c0e18a48d1803909821a3c2ef80b71eda))) (q (q (ReplayFast.packedGroup 5 0x5402f4019803200cc010800d061a512c06740218042000a019c003007e00860068323000d006600d80648007000c00c800d00b9006600c802100360af40018189005615043358df700ce17c401a9455014e23b2010c00d0032008430880570bd600ca010c32f185a018a00cc1890032006c335805a80330af41398019000626644cd84cb01b9006603393c70007008400c80030709007601f801b005e00744f4806b044d00d626780488037015400d808904b23284025401d801a07e200dc01b00c2013c00e8a85005e166c21089df00690076017801d008a00da00ec57d08421334289401b809e225400e804f0076006c32388e100720164010404f801a013a02ec2f300bd013e02e8647004201b42f881010c690056027801480bb017439b403d807a001a02cc61100b20242036c647005e0082022c05d064e0112013c0bd1e6d0086010802680cf019c00c404b801a0742010c021007f003401f402180aa00849c68018806f01bc01b806d005e18d43d8867d00960154539898880df01b401b91210f4a3b6c4d983af095d01b62f88036809726541878037009626b2035c315062e27a2033c2bd001a019c12a898480cf09cc4bd82cd12f206d44ba802f0be2446c60f87ab0f4a25bc39a8edb062e1864087852f2211017e0098000805f005c03282f705f200bc07888d1087a020c46d805f001a01da032c00d000d018e0c48de280bb1844108805d0942019403186210c22019c1938055001a0d2432e843f099605140388cab1d6e0a940734067800618d4837920a80cb17c4031c00d00aa00fa02fc611119d01763088055001a01d2018c3bd0f5e00c202dc9bd1bed00fe01f81e480b31bcc223802a805b0b5c01640038006029202bc00300ad015600184e8809f000c1ea404d80060c1a023c00312b901160018eee8087000c9ed403f8006279a01ec0030cd100ee0018a9e8073000c54c4037800626c2016c00311b100ae00184c4804f000c4e84025800625b2010c0031341007e0018b78803b000c552401b80062a2200cc0031305005e00184c6802b000c6c2401380060c2a007c12d03390036001866c800f000c0134005800619a40364003800e000c181826b001a001489290e105b6130c0f680d90de6195489b4005801a130c00a800f000e000c00b830300b60cc400180070606005c00a805b001e004c4de800f000a19ac6fb40138006001c1818017002a016c8ec82d3001e003413586290c8a32440cb93430026030c2ae88a3016e02e40404015801e001c1738002801f001c001801706060034422800504d6130c7ca855b04b201840078089085e005427b92fb003d) (ReplayFast.packedGroup 4 0x19ac001816919e6059c0488015042a00a4110845108ea1504020882901ea336c58d865f03a227ac1298257001e3a1a00ac0010cd620a403c4003831200060018065003619ac048826b056a007499180650122006c00c80170cd6005411082b5003a0094023826b0c0e18b400081810bfe007c8d091d68003006c33580470002004410a8541088e05cc248801b0cd6011c0008607042a0ad400e80251e7a00b4239401f82e61a1c6ac8411003e0bf45bd40158006019400d866b1bee0194048801b0032005c011802525d609ac991866b0056005430384dd0022409c016cf211ba500962ed85b50ff5008e00d866b000a0d24047808c802b11941ef86a2801b018402685f10d8a2cac590800304da427c27c94510faa045c12f8b0680130194006800300120c8c0294009804a0054032801b005e00b40ff811b00860514180803100a21ccc01188db181a00244a2402d801a014a011c2d70f52008a00ac003005a019400d8025001a00d446d85f1006e005413580cf264600bc90c814512d630342a0833a806f0094032801b006a17c446d800d019e48644b5825f1b5900d60328025001a005400c805325d60b7c17e402d80ca006c180402580ca006c01680248027004c07e82430b81005600680148067003412a40218cd6356463981d0802b)) (q (ReplayFast.packedGroup 2 0x5c1ef9159032200140b4816b01b609ac00880bd004e20a4a2e80f51eda008c009823c8023036c06585db0045003e0078005807a000c048866b00024f348d4801d000a02340e8824d0afa36c4035853e801f000c0488607000205a401e862d04d6003c8ce9247050e120400893630041003e000803d082e) (q (ReplayFast.packedGroup 1 0xc000800502d205ac0b3800f01b6024433591a728ba20a47e1818f1bba002c2e08069047a080400e8006802319ac003800f000249bc00180910056) (ReplayFast.packedGroup 0 0x48001003600cc00640018022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28784 : (runProg 6 (evenMask 217) (s28784,get4 s28784 0) p28784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h27 h32 h46 h56 h60 h64 h78 h86 h91 h96 h109 h110 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u28 := (R u60 (R u32 (R u27 Z1401 27) 32) 60)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s28784 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4086 u15 15),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1065 117),(R Z5106 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2004,Z6270,Z2004,Z2004⟩,⟨(R u57 Z2956 57),(R Z7511 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4598,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1315,Z5257,Z1315,Z1315⟩,⟨Z2217,Z6602,Z2217,Z2217⟩,⟨Z3351,(R (R Z7704 u28 28) u64 64),Z3351,Z3351⟩⟩,⟨⟨Z453,(R (R Z4792 u78 78) u112 112),Z453,Z453⟩,⟨Z1520,Z5532,Z1520,Z1520⟩,⟨Z2582,(R Z6970 u64 64),Z2582,Z2582⟩,Z3618⟩,⟨⟨(R Z756 u111 111),(R (R Z4916 u15 15) u86 86),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1805,Z5756,Z1805,Z1805⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z7297 u16 16),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4142 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1143,(R Z5138 u86 86),Z1143,Z1143⟩,⟨(R u56 Z2038 56),(R Z6330 u16 16),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7586 u28 28),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z281,Z4692,Z281,Z281⟩,⟨Z1340,(R Z5291 u109 109),Z1340,Z1340⟩,⟨(R u60 Z2248 60),(R Z6678 u111 111),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3415,Z7754,Z3415,Z3415⟩⟩,⟨⟨(R Z540 u91 91),(R Z4839 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u27 Z1571 27),(R (R Z5559 u109 109) u112 112),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2648,(R Z7057 u28 28),Z2648,Z2648⟩,Z3674⟩,⟨⟨Z864,(R Z4977 u15 15),Z864,Z864⟩,⟨(R u4 Z1838 4),Z5816,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2818 53),Z7381,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4246,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1178,(R (R (R Z5165 u86 86) u109 109) u112 112),Z1178,Z1178⟩,⟨(R u57 Z2097 57),Z6453,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u110 Z3200 110),Z7645,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4750 u15 15) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1471,Z5354,Z1471,Z1471⟩,⟨(R u110 Z2391 110),(R Z6783 u16 16),(R u110 Z2391 110),(R u110 Z2391 110)⟩,⟨Z3496,Z7821,Z3496,Z3496⟩⟩,⟨⟨(R u68 Z590 68),(R Z4862 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1663 1),Z5670,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2716 u124 124),(R Z7118 u28 28),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3727⟩,⟨⟨Z940,(R (R (R Z5029 u15 15) u109 109) u112 112),Z940,Z940⟩,⟨(R u117 Z1900 117),Z5982,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u56 Z2885 56) u64 64),(R (R Z7431 u16 16) u111 111),(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩,(R (R Z3974 u15 15) u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4518,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z5206,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2164,(R Z6513 u28 28),Z2164,Z2164⟩,⟨(R Z3263 u111 111),(R Z7679 u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z387,(R Z4772 u78 78),Z387,Z387⟩,⟨(R u32 Z1501 32),(R Z5395 u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6847 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3570⟩,⟨⟨Z658,(R (R Z4887 u78 78) u112 112),Z658,Z658⟩,⟨Z1755,Z5716,Z1755,Z1755⟩,⟨(R u117 Z2739 117),(R (R Z7201 u16 16) u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3764⟩,⟨⟨(R u68 Z1004 68),(R (R Z5066 u86 86) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1962,(R Z6126 u28 28),Z1962,Z1962⟩,⟨(R u121 Z2939 121),(R Z7456 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4027 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4094 u15 15) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,(R Z5110 u86 86),Z1082,Z1082⟩,⟨Z2013,Z6286,Z2013,Z2013⟩,⟨(R u121 Z2980 121),(R Z7520 u28 28),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4622 u109 109) u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1320,Z5266,Z1320,Z1320⟩,⟨Z2225,(R Z6628 u64 64),Z2225,Z2225⟩,⟨Z3359,(R (R Z7724 u28 28) u111 111),Z3359,Z3359⟩⟩,⟨⟨Z464,(R Z4798 u78 78),Z464,Z464⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z5537,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2602,(R Z6981 u64 64),Z2602,Z2602⟩,Z3632⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4926 u15 15),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1815,(R Z5766 u109 109),Z1815,Z1815⟩,⟨(R u53 Z2761 53),(R (R Z7304 u16 16) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4164 u86 86) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1153,(R Z5142 u86 86),Z1153,Z1153⟩,⟨Z2052,(R (R Z6348 u16 16) u64 64),Z2052,Z2052⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7603,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4734 u15 15) u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u27 Z1358 27),Z5298,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2272,(R Z6702 u111 111),Z2272,Z2272⟩,⟨Z3422,(R Z7762 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z546,(R Z4848 u78 78),Z546,Z546⟩,⟨Z1599,(R Z5570 u112 112),Z1599,Z1599⟩,⟨Z2661,(R Z7073 u16 16),Z2661,Z2661⟩,Z3684⟩,⟨⟨Z887,(R Z4993 u15 15),Z887,Z887⟩,⟨(R u68 Z1854 68),(R Z5827 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2822 53),(R (R Z7396 u64 64) u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4310,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1182,(R (R Z5171 u86 86) u109 109),Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z6466,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3232 u59 59) u64 64),Z7650,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4756 u78 78) u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1475,Z5364,Z1475,Z1475⟩,⟨(R u110 (R (R Z2399 u78 78) u109 109) 110),(R Z6791 u16 16),(R u110 (R (R Z2399 u78 78) u109 109) 110),(R u110 (R (R Z2399 u78 78) u109 109) 110)⟩,⟨Z3527,(R (R Z7831 u64 64) u111 111),Z3527,Z3527⟩⟩,⟨⟨Z618,(R (R Z4869 u78 78) u112 112),Z618,Z618⟩,⟨(R u65 Z1700 65),Z5675,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2722 53),(R (R Z7127 u28 28) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3735⟩,⟨⟨(R Z967 u91 91),(R (R Z5040 u15 15) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1913 117),Z6006,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2926 57),(R (R Z7436 u16 16) u28 28),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4526 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5225,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u110 Z2175 110),Z6533,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7687 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4776 u78 78) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1508,(R Z5402 u112 112),Z1508,Z1508⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6873 u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3577⟩,⟨⟨Z733,(R Z4896 u78 78),Z733,Z733⟩,⟨Z1763,Z5720,Z1763,Z1763⟩,⟨(R u117 Z2743 117),(R Z7238 u28 28),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3784⟩,⟨⟨(R u68 Z1012 68),(R Z5072 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1966,Z6150,Z1966,Z1966⟩,⟨(R u121 Z2943 121),(R (R Z7471 u16 16) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4045 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4114 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1093,(R Z5128 u86 86),Z1093,Z1093⟩,⟨(R Z2025 u111 111),(R (R Z6306 u16 16) u28 28),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z3037 121),(R Z7545 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z248,(R Z4650 u112 112),Z248,Z248⟩,⟨Z1328,Z5276,Z1328,Z1328⟩,⟨(R Z2237 u111 111),Z6646,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3376,(R (R Z7732 u28 28) u64 64),Z3376,Z3376⟩⟩,⟨⟨(R Z488 u78 78),(R Z4817 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1555 32),(R Z5544 u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2611,(R Z7008 u64 64),Z2611,Z2611⟩,Z3639⟩,⟨⟨(R u1 Z814 1),(R (R Z4945 u15 15) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),(R Z5772 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2785 117),(R Z7340 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4190,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1160,(R (R Z5149 u86 86) u109 109),Z1160,Z1160⟩,⟨(R Z2078 u112 112),Z6362,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7636 u28 28),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z322,(R (R Z4740 u15 15) u78 78),Z322,Z322⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5331,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R Z2292 u124 124),(R Z6710 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3430,(R Z7784 u111 111),Z3430,Z3430⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4852 u78 78) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5580,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u56 Z2667 56),(R Z7080 u16 16),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3707⟩,⟨⟨(R Z911 u86 86),(R Z5010 u15 15),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1862 68),(R Z5842 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2846 117),(R (R Z7412 u16 16) u28 28),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4414,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z5177 u86 86) u112 112),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨Z2136,(R Z6490 u64 64),Z2136,Z2136⟩,⟨(R Z3237 u59 59),(R Z7657 u111 111),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4760 u78 78) u86 86) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1485,(R Z5374 u109 109),Z1485,Z1485⟩,⟨Z2406,Z6820,Z2406,Z2406⟩,⟨Z3534,(R (R Z7841 u64 64) u111 111),Z3534,Z3534⟩⟩,⟨⟨Z637,(R Z4875 u78 78),Z637,Z637⟩,⟨Z1734,(R Z5686 u109 109),Z1734,Z1734⟩,⟨(R u53 Z2728 53),(R Z7160 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3741⟩,⟨⟨(R u4 Z973 4),(R Z5056 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1937,(R Z6026 u64 64),Z1937,Z1937⟩,⟨(R u121 Z2930 121),(R (R Z7442 u16 16) u28 28),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨Z175,Z4548,Z175,Z175⟩,⟨(R u121 Z1279 121),Z5229,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 Z2181 110),Z6545,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨Z3319,(R Z7692 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),(R Z4782 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1512 32),Z5411,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6914 u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3594⟩,⟨⟨Z739,(R (R Z4907 u15 15) u86 86),Z739,Z739⟩,⟨Z1787,(R Z5727 u109 109),Z1787,Z1787⟩,⟨(R u117 Z2748 117),(R Z7275 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3801⟩,⟨⟨Z1023,(R (R Z5080 u86 86) u109 109),Z1023,Z1023⟩,⟨Z1977,Z6193,Z1977,Z1977⟩,⟨(R u60 (R u57 Z2947 57) 60),(R (R Z7478 u16 16) u64 64),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩,(R Z4056 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4122 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R Z5132 u86 86),Z1129,Z1129⟩,⟨(R Z2029 u111 111),(R Z6318 u16 16),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),Z7572,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4672 u112 112),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1336,Z5283,Z1336,Z1336⟩,⟨(R Z2241 u111 111),(R Z6664 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3386,(R Z7740 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R Z515 u15 15),(R Z4821 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1562 32),(R Z5552 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2635 u59 59),(R Z7028 u111 111),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3645⟩,⟨⟨(R u65 Z849 65),(R Z4970 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1833 4),(R Z5795 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u56 (R u53 Z2808 53) 56),(R (R Z7352 u28 28) u64 64),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4222 u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1165,(R (R Z5157 u86 86) u109 109),Z1165,Z1165⟩,⟨Z2083,Z6409,Z2083,Z2083⟩,⟨(R Z3183 u46 46),(R Z7641 u28 28),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z329,(R (R (R Z4744 u15 15) u78 78) u112 112),Z329,Z329⟩,⟨(R (R Z1446 u96 96) u124 124),Z5338,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2318 u46 46),(R Z6764 u16 16),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3488,(R Z7807 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u68 Z583 68),(R Z4858 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5662,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2696,(R Z7107 u28 28),Z2696,Z2696⟩,Z3715⟩,⟨⟨(R Z916 u86 86),(R Z5020 u15 15),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u53 Z1874 53),Z5856,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R u56 Z2880 56) u64 64),(R Z7424 u16 16),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4486 u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),Z5194,(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R Z2157 u46 46),(R Z6494 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3258 u111 111),(R Z7672 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4766 u78 78) u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1497,(R Z5383 u112 112),Z1497,Z1497⟩,⟨Z2413,(R Z6830 u28 28),Z2413,Z2413⟩,⟨Z3563,(R (R Z7852 u64 64) u111 111),Z3563,Z3563⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4881 u78 78) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1743,(R Z5692 u112 112),Z1743,Z1743⟩,⟨(R u53 Z2735 53),(R Z7172 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3760⟩,⟨⟨(R u4 Z986 4),(R Z5062 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1954,Z6061,Z1954,Z1954⟩,⟨(R u121 Z2935 121),(R Z7448 u16 16),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4022 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4582,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1305,Z5247,Z1305,Z1305⟩,⟨Z2196,Z6561,Z2196,Z2196⟩,⟨Z3331,(R Z7699 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z431 65),(R Z4788 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1516 32),Z5523,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6943 u16 16) u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3614⟩,⟨⟨Z752,(R (R Z4912 u15 15) u86 86),Z752,Z752⟩,⟨Z1791,(R Z5736 u112 112),Z1791,Z1791⟩,⟨Z2753,(R (R Z7291 u64 64) u111 111),Z2753,Z2753⟩,Z3826⟩,⟨⟨(R u53 Z1038 53),(R Z5087 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1995,(R Z6222 u111 111),Z1995,Z1995⟩,⟨(R u57 Z2951 57),(R (R Z7488 u16 16) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4074 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4088 u15 15),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1067 117),(R (R Z5107 u86 86) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2007,Z6272,Z2007,Z2007⟩,⟨(R u121 Z2977 121),(R Z7512 u28 28),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4604,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1316,Z5259,Z1316,Z1316⟩,⟨Z2219,Z6606,Z2219,Z2219⟩,⟨Z3352,(R (R Z7711 u28 28) u64 64),Z3352,Z3352⟩⟩,⟨⟨Z459,(R Z4793 u78 78),Z459,Z459⟩,⟨Z1533,Z5533,Z1533,Z1533⟩,⟨Z2599,Z6972,Z2599,Z2599⟩,Z3619⟩,⟨⟨(R Z757 u111 111),(R (R Z4919 u15 15) u86 86),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1808,Z5760,Z1808,Z1808⟩,⟨(R u53 Z2758 53),(R Z7298 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4148 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1146,(R Z5139 u86 86),Z1146,Z1146⟩,⟨(R u56 Z2044 56),(R (R Z6338 u16 16) u111 111),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7587 u28 28) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z302 u15 15),Z4702,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u27 Z1352 27),(R Z5293 u112 112),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u60 Z2254 60),Z6682,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3417,(R Z7756 u111 111),Z3417,Z3417⟩⟩,⟨⟨Z541,(R Z4840 u78 78),Z541,Z541⟩,⟨Z1593,(R Z5561 u109 109),Z1593,Z1593⟩,⟨Z2649,(R Z7070 u16 16),Z2649,Z2649⟩,Z3675⟩,⟨⟨Z877,(R Z4978 u15 15),Z877,Z877⟩,⟨(R u68 Z1848 68),(R (R Z5818 u109 109) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2819 53),(R Z7385 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4250,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1179,(R (R Z5166 u86 86) u109 109),Z1179,Z1179⟩,⟨(R u57 Z2100 57),Z6454,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u110 Z3204 110),Z7646,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4751 u78 78) u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1472,(R Z5355 u109 109),Z1472,Z1472⟩,⟨(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112),(R Z6787 u16 16),(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112)⟩,⟨Z3501,(R Z7822 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u68 Z592 68),(R Z4863 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1680,Z5671,Z1680,Z1680⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7119 u28 28),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3729⟩,⟨⟨Z956,(R (R Z5034 u15 15) u109 109),Z956,Z956⟩,⟨(R u117 Z1903 117),Z5989,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2916 57),(R (R Z7433 u16 16) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z3976 u15 15) u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4520,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1235,Z5207,Z1235,Z1235⟩,⟨(R u110 Z2169 110),(R Z6526 u28 28),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),Z7680,(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4773 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1502 32),(R Z5396 u109 109),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6850,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3572⟩,⟨⟨Z660,(R (R Z4888 u78 78) u112 112),Z660,Z660⟩,⟨Z1760,(R Z5717 u109 109),Z1760,Z1760⟩,⟨(R u117 Z2740 117),(R Z7227 u28 28),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3776⟩,⟨⟨(R u68 Z1006 68),(R Z5067 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1963,Z6129,Z1963,Z1963⟩,⟨(R u121 Z2940 121),(R (R Z7460 u16 16) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4030 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4098 u15 15),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1087,(R Z5113 u86 86),Z1087,Z1087⟩,⟨Z2016,(R Z6294 u16 16),Z2016,Z2016⟩,⟨(R u121 Z2981 121),(R (R Z7521 u28 28) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z225,(R Z4626 u109 109),Z225,Z225⟩,⟨Z1322,Z5268,Z1322,Z1322⟩,⟨Z2230,Z6630,Z2230,Z2230⟩,⟨Z3372,(R Z7725 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z476,(R Z4814 u78 78),Z476,Z476⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z5540,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2607,(R (R Z6991 u28 28) u64 64),Z2607,Z2607⟩,Z3633⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z4930 u15 15) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1816,(R Z5767 u109 109),Z1816,Z1816⟩,⟨(R u53 Z2762 53),(R (R Z7306 u16 16) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4166 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1154,(R Z5143 u86 86),Z1154,Z1154⟩,⟨Z2057,Z6354,Z2057,Z2057⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7604 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z315,(R (R Z4735 u15 15) u78 78),Z315,Z315⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z5328,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R (R Z2289 u112 112) u124 124),(R (R Z6705 u64 64) u111 111),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3424,(R (R Z7767 u64 64) u111 111),Z3424,Z3424⟩⟩,⟨⟨(R u4 Z548 4),(R Z4849 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5571 u112 112),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2663,(R Z7076 u16 16),Z2663,Z2663⟩,Z3689⟩,⟨⟨Z888,(R (R Z4995 u15 15) u112 112),Z888,Z888⟩,⟨(R u68 Z1857 68),(R Z5837 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2843 117),(R Z7397 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4380,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u32 Z1184 32),(R (R Z5172 u86 86) u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2119 121),(R Z6481 u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3233 u59 59) u64 64),(R Z7651 u64 64),(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4757 u78 78) u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1476,(R Z5366 u112 112),Z1476,Z1476⟩,⟨Z2402,(R (R Z6792 u16 16) u64 64),Z2402,Z2402⟩,⟨Z3528,(R Z7832 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z619,(R Z4870 u78 78),Z619,Z619⟩,⟨(R u65 Z1703 65),Z5678,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2724 53),(R Z7136 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3737⟩,⟨⟨(R Z968 u91 91),(R (R Z5041 u15 15) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1919 u109 109),Z6010,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2927 57),(R (R Z7438 u16 16) u28 28),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4530,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1268 121),Z5226,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2176,Z6537,Z2176,Z2176⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R Z7688 u28 28),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4777 u78 78) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1509,Z5403,Z1509,Z1509⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6875 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3589⟩,⟨⟨Z734,(R Z4897 u78 78),Z734,Z734⟩,⟨Z1765,Z5723,Z1765,Z1765⟩,⟨(R u117 Z2744 117),(R Z7242 u28 28),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3786⟩,⟨⟨(R u68 Z1013 68),(R Z5074 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u110 Z1968 110),(R Z6158 u111 111),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u121 Z2944 121),(R (R Z7473 u16 16) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4046 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4116 u15 15),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,(R Z5129 u86 86),Z1095,Z1095⟩,⟨Z2026,(R Z6309 u16 16),Z2026,Z2026⟩,⟨(R u121 Z3039 121),(R Z7556 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z249,(R Z4654 u112 112),Z249,Z249⟩,⟨Z1329,(R Z5277 u109 109),Z1329,Z1329⟩,⟨(R Z2238 u111 111),(R Z6652 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3382,Z7733,Z3382,Z3382⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4818 u78 78) u109 109),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u32 Z1557 32),Z5546,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2613,(R Z7021 u64 64),Z2613,Z2613⟩,Z3641⟩,⟨⟨(R u65 Z840 65),(R Z4951 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),(R Z5773 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2787 117),(R Z7342 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4198,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1161,(R (R Z5150 u86 86) u112 112),Z1161,Z1161⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6390 u111 111),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R Z3180 u64 64),(R Z7637 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z323,(R (R Z4741 u15 15) u78 78),Z323,Z323⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5332 u109 109),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6733 u16 16),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3441,(R Z7788 u111 111),Z3441,Z3441⟩⟩,⟨⟨(R u68 Z577 68),(R Z4853 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1608 32),Z5653,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u60 Z2668 60),(R (R Z7081 u16 16) u64 64),(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3708⟩,⟨⟨(R Z913 u86 86),(R Z5011 u15 15),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1863 68),(R Z5845 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2847 117),(R Z7418 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4418,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z5178 u86 86),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨Z2140,(R Z6491 u64 64),Z2140,Z2140⟩,⟨Z3242,(R Z7659 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4761 u78 78) u86 86) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1487,(R Z5375 u112 112),Z1487,Z1487⟩,⟨Z2407,Z6827,Z2407,Z2407⟩,⟨Z3536,(R Z7842 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z639,(R (R (R Z4876 u78 78) u109 109) u112 112),Z639,Z639⟩,⟨Z1735,(R Z5687 u112 112),Z1735,Z1735⟩,⟨(R u53 Z2729 53),(R Z7162 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3756⟩,⟨⟨(R u4 Z976 4),(R Z5057 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1945 u46 46),(R Z6042 u16 16),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2932 121),(R (R (R Z7443 u16 16) u28 28) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4552,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),Z5230,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2186,Z6546,Z2186,Z2186⟩,⟨Z3323,(R (R Z7694 u28 28) u111 111),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z427 65),(R Z4783 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1513 32),Z5417,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6916 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3595⟩,⟨⟨Z742,(R (R Z4909 u15 15) u86 86),Z742,Z742⟩,⟨Z1788,(R Z5731 u109 109),Z1788,Z1788⟩,⟨(R u117 Z2749 117),(R Z7280 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3803⟩,⟨⟨(R u53 Z1027 53),(R (R Z5081 u86 86) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1982,Z6206,Z1982,Z1982⟩,⟨(R u60 (R u57 Z2948 57) 60),(R (R Z7480 u16 16) u111 111),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩,(R Z4058 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4124 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,(R Z5133 u86 86),Z1134,Z1134⟩,⟨Z2030,(R Z6322 u16 16),Z2030,Z2030⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R Z7575 u111 111),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z277 u86 86),Z4674,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1337,Z5284,Z1337,Z1337⟩,⟨Z2242,Z6666,Z2242,Z2242⟩,⟨Z3390,(R Z7747 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z523,(R Z4824 u78 78),Z523,Z523⟩,⟨(R u27 Z1564 27),Z5554,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2639 u59 59),(R (R Z7035 u64 64) u111 111),(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3647⟩,⟨⟨(R u65 Z851 65),(R (R Z4971 u15 15) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1834 4),(R Z5797 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u56 (R u53 Z2809 53) 56),(R Z7361 u64 64),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩,Z3862⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4226 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1167,(R (R Z5158 u86 86) u112 112),Z1167,Z1167⟩,⟨(R u57 Z2086 57),Z6422,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u110 Z3196 110),(R (R Z7642 u28 28) u64 64),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨Z330,(R (R Z4745 u15 15) u78 78),Z330,Z330⟩,⟨Z1447,Z5339,Z1447,Z1447⟩,⟨(R Z2319 u46 46),(R Z6768 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3489,(R (R Z7816 u64 64) u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z586 68),(R Z4859 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z5663,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64)⟩,⟨(R (R Z2713 u120 120) u124 124),Z7108,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3719⟩,⟨⟨Z917,(R (R Z5021 u15 15) u109 109),Z917,Z917⟩,⟨(R u53 Z1877 53),Z5914,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R (R u56 Z2881 56) u64 64),(R Z7425 u16 16),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4490,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1231 u86 86) u120 120),Z5199,(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R Z2159 u46 46),(R Z6502 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3259,Z7673,Z3259,Z3259⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4767 u78 78) u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1498,Z5388,Z1498,Z1498⟩,⟨Z2415,(R (R Z6838 u28 28) u64 64),Z2415,Z2415⟩,Z3564⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4882 u78 78) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1744,Z5693,Z1744,Z1744⟩,⟨(R u53 Z2736 53),(R (R Z7191 u16 16) u28 28),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3761⟩,⟨⟨(R u4 Z989 4),(R Z5063 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u110 Z1955 110),Z6078,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u121 Z2936 121),(R (R Z7450 u16 16) u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4586,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1310 u28 28),Z5248,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2198,Z6562,Z2198,Z2198⟩,⟨Z3337,(R Z7700 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z436,(R Z4789 u78 78),Z436,Z436⟩,⟨Z1517,(R Z5525 u112 112),Z1517,Z1517⟩,⟨Z2560,(R (R Z6945 u16 16) u64 64),Z2560,Z2560⟩,Z3615⟩,⟨⟨(R Z753 u111 111),(R (R (R Z4913 u15 15) u86 86) u109 109),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1792,(R Z5737 u112 112),Z1792,Z1792⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z7292 u64 64),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,Z3827⟩,⟨⟨(R u53 Z1039 53),(R Z5103 u86 86),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1998,(R Z6234 u16 16),Z1998,Z1998⟩,⟨(R u57 Z2952 57),(R Z7501 u28 28),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4078 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4090 u15 15) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1069 117),(R (R Z5108 u86 86) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2009,Z6274,Z2009,Z2009⟩,⟨(R u121 Z2978 121),(R Z7513 u28 28),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4614,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1317,(R Z5260 u109 109),Z1317,Z1317⟩,⟨Z2223,Z6622,Z2223,Z2223⟩,⟨Z3353,(R (R Z7720 u28 28) u111 111),Z3353,Z3353⟩⟩,⟨⟨Z461,(R Z4794 u78 78),Z461,Z461⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5534 u109 109),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2600,Z6976,Z2600,Z2600⟩,Z3620⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4920 u15 15) u86 86),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1813,(R (R Z5761 u109 109) u112 112),Z1813,Z1813⟩,⟨(R u53 Z2759 53),(R Z7301 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4156 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1151,(R (R Z5140 u86 86) u109 109),Z1151,Z1151⟩,⟨(R u56 Z2047 56),(R Z6342 u16 16),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7596 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4730,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u27 Z1353 27),(R Z5296 u112 112),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2264,(R Z6686 u64 64),Z2264,Z2264⟩,⟨Z3418,(R Z7758 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4841 u78 78) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1594,(R Z5565 u109 109),Z1594,Z1594⟩,⟨Z2658,(R (R Z7071 u16 16) u28 28),Z2658,Z2658⟩,Z3680⟩,⟨⟨Z882,(R Z4991 u15 15),Z882,Z882⟩,⟨(R u68 Z1851 68),(R (R Z5821 u109 109) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2820 53),Z7386,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4290,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1180,(R (R Z5167 u86 86) u109 109),Z1180,Z1180⟩,⟨(R u57 Z2102 57),Z6456,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3206,Z7647,Z3206,Z3206⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4752 u78 78) u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1473,(R Z5356 u112 112),Z1473,Z1473⟩,⟨(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112),(R Z6788 u16 16),(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112)⟩,⟨Z3505,(R Z7824 u111 111),Z3505,Z3505⟩⟩,⟨⟨Z599,(R Z4867 u78 78),Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z5672 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7122 u28 28),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3732⟩,⟨⟨(R Z964 u91 91),(R (R Z5035 u15 15) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1907 117),Z5990,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2917 57),(R (R Z7434 u16 16) u28 28),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z3980 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4522 u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5223,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u110 Z2173 110),(R (R Z6529 u28 28) u64 64),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7681 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4774 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1503 32),(R Z5397 u112 112),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6853 u111 111),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3574⟩,⟨⟨Z669,(R Z4889 u78 78),Z669,Z669⟩,⟨Z1761,(R Z5718 u112 112),Z1761,Z1761⟩,⟨(R u117 Z2741 117),Z7228,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3778⟩,⟨⟨(R u68 Z1008 68),(R Z5068 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u110 Z1964 110),Z6142,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u121 Z2941 121),(R (R Z7467 u16 16) u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4102 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R Z5114 u86 86),Z1088,Z1088⟩,⟨Z2022,(R Z6298 u16 16),Z2022,Z2022⟩,⟨(R u121 Z2982 121),Z7522,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z230,(R Z4632 u109 109),Z230,Z230⟩,⟨Z1325,(R Z5269 u109 109),Z1325,Z1325⟩,⟨Z2235,Z6634,Z2235,Z2235⟩,⟨Z3373,(R (R Z7726 u28 28) u64 64),Z3373,Z3373⟩⟩,⟨⟨Z482,(R Z4815 u78 78),Z482,Z482⟩,⟨Z1553,Z5541,Z1553,Z1553⟩,⟨Z2608,(R Z7000 u64 64),Z2608,Z2608⟩,Z3635⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4938 u15 15),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1818,(R Z5768 u112 112),Z1818,Z1818⟩,⟨(R u53 Z2763 53),Z7333,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4182 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1157,(R Z5147 u86 86),Z1157,Z1157⟩,⟨Z2060,(R Z6358 u28 28),Z2060,Z2060⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7633 u28 28),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z316,(R (R Z4737 u15 15) u78 78),Z316,Z316⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z5329,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R Z2290 u112 112),(R (R Z6706 u64 64) u111 111),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3425,(R Z7768 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u4 Z555 4),(R Z4850 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5572,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2665,(R Z7077 u16 16),Z2665,Z2665⟩,Z3690⟩,⟨⟨Z899,(R (R Z5004 u15 15) u109 109),Z899,Z899⟩,⟨(R u68 Z1859 68),(R Z5838 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2844 117),(R (R Z7400 u16 16) u28 28),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4382,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u56 Z1186 56),(R (R Z5173 u86 86) u112 112),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u121 Z2123 121),Z6486,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3234 u59 59) u64 64),Z7654,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4758 u78 78) u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1479,Z5372,Z1479,Z1479⟩,⟨Z2403,(R Z6805 u64 64),Z2403,Z2403⟩,⟨Z3530,(R Z7834 u111 111),Z3530,Z3530⟩⟩,⟨⟨(R Z620 u15 15),(R Z4871 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1706,Z5679,Z1706,Z1706⟩,⟨(R u53 Z2725 53),(R Z7142 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3738⟩,⟨⟨(R Z969 u91 91),(R Z5042 u15 15),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1924,(R Z6018 u111 111),Z1924,Z1924⟩,⟨(R u57 Z2928 57),(R (R Z7439 u16 16) u28 28),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4536,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1270 121),(R Z5227 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,Z6538,Z2177,Z2177⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R Z7689 u28 28),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4778 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1510,Z5407,Z1510,Z1510⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6882 u64 64) u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3591⟩,⟨⟨Z736,(R Z4903 u78 78),Z736,Z736⟩,⟨Z1770,Z5724,Z1770,Z1770⟩,⟨(R u117 Z2745 117),(R (R Z7247 u28 28) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3787⟩,⟨⟨(R u68 Z1015 68),(R Z5077 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u110 Z1970 110),Z6162,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u121 Z2945 121),(R (R Z7476 u16 16) u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4048 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4118 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,(R (R Z5130 u86 86) u109 109),Z1098,Z1098⟩,⟨(R Z2027 u111 111),(R Z6310 u16 16),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u60 Z3066 60),(R Z7567 u28 28),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z250,(R Z4656 u112 112),Z250,Z250⟩,⟨Z1330,(R Z5278 u112 112),Z1330,Z1330⟩,⟨Z2239,(R Z6661 u111 111),Z2239,Z2239⟩,⟨Z3384,Z7736,Z3384,Z3384⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4819 u78 78) u112 112),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z5550,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2623,Z7025,Z2623,Z2623⟩,Z3642⟩,⟨⟨(R u65 Z843 65),(R Z4968 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1828 4),Z5778,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2806,(R Z7343 u28 28),Z2806,Z2806⟩,Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4212,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1163,(R Z5151 u86 86),Z1163,Z1163⟩,⟨(R (R Z2081 u112 112) u120 120),Z6394,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7638 u28 28),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z327,(R (R Z4742 u15 15) u78 78),Z327,Z327⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5333 u112 112),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6737 u28 28),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3445,Z7789,Z3445,Z3445⟩⟩,⟨⟨(R u68 Z580 68),(R Z4854 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z5655 u109 109),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R u60 (R u56 Z2671 56) 60),(R Z7084 u28 28),(R u60 (R u56 Z2671 56) 60),(R u60 (R u56 Z2671 56) 60)⟩,Z3710⟩,⟨⟨Z914,(R (R Z5013 u15 15) u109 109),Z914,Z914⟩,⟨(R u68 Z1864 68),(R Z5852 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2848 117),(R Z7421 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4470,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R Z5181 u86 86),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨Z2145,(R Z6492 u64 64),Z2145,Z2145⟩,⟨Z3244,(R Z7666 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4762 u78 78) u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1495,Z5381,Z1495,Z1495⟩,⟨Z2409,(R Z6828 u64 64),Z2409,Z2409⟩,⟨Z3539,(R (R Z7847 u64 64) u111 111),Z3539,Z3539⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4877 u78 78) u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1736,(R Z5688 u112 112),Z1736,Z1736⟩,⟨(R u53 Z2731 53),(R Z7164 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3758⟩,⟨⟨(R u4 Z980 4),(R Z5059 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1948 u46 46),Z6054,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2933 121),(R Z7444 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4018 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4564 u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1282 u91 91),Z5233,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2189,Z6549,Z2189,Z2189⟩,⟨Z3325,(R Z7695 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z428 65),(R Z4785 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1514 32),Z5521,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6930,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3596⟩,⟨⟨Z743,(R (R Z4910 u15 15) u86 86),Z743,Z743⟩,⟨Z1789,(R Z5732 u112 112),Z1789,Z1789⟩,⟨(R u117 Z2751 117),(R Z7282 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3806⟩,⟨⟨(R u53 Z1032 53),(R Z5082 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1984,Z6212,Z1984,Z1984⟩,⟨(R u60 (R u57 Z2949 57) 60),(R (R Z7482 u16 16) u64 64),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩,(R Z4066 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4126 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,(R Z5136 u86 86),Z1135,Z1135⟩,⟨Z2032,(R Z6326 u16 16),Z2032,Z2032⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R Z7577 u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4686,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1338,(R (R Z5285 u109 109) u112 112),Z1338,Z1338⟩,⟨Z2243,(R Z6669 u64 64),Z2243,Z2243⟩,⟨Z3412,Z7749,Z3412,Z3412⟩⟩,⟨⟨Z526,(R Z4825 u78 78),Z526,Z526⟩,⟨(R u27 Z1566 27),Z5557,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2645,(R Z7036 u64 64),Z2645,Z2645⟩,Z3651⟩,⟨⟨(R u65 Z854 65),(R (R Z4972 u15 15) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1836 4),(R Z5800 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z7364,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,Z3863⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4230,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1176,(R Z5159 u86 86),Z1176,Z1176⟩,⟨(R u57 Z2089 57),Z6428,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u110 Z3198 110),Z7643,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨Z334,(R (R Z4746 u15 15) u78 78),Z334,Z334⟩,⟨Z1469,Z5352,Z1469,Z1469⟩,⟨(R Z2320 u46 46),(R Z6781 u16 16),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3491,(R Z7817 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4860 u78 78) u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z5665 u112 112),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩,⟨(R (R Z2714 u120 120) u124 124),Z7109,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3725⟩,⟨⟨(R u27 Z922 27),(R (R Z5022 u15 15) u112 112),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u53 Z1879 53),(R Z5970 u16 16),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R u56 Z2883 56) u64 64),(R Z7428 u16 16),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4506,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5201 u112 112),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R Z2161 u46 46),(R Z6510 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3260 u111 111),(R Z7675 u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4768 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1499,Z5389,Z1499,Z1499⟩,⟨Z2418,Z6839,Z2418,Z2418⟩,Z3566⟩,⟨⟨(R Z651 u109 109),(R (R Z4883 u78 78) u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1746,Z5708,Z1746,Z1746⟩,⟨(R u117 Z2737 117),(R Z7197 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3762⟩,⟨⟨(R u68 Z999 68),(R Z5064 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u110 Z1959 110),Z6094,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u121 Z2937 121),(R Z7451 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4025 u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4590 u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1311 u28 28),Z5249,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2207,(R Z6568 u64 64),Z2207,Z2207⟩,⟨Z3339,(R (R Z7702 u28 28) u111 111),Z3339,Z3339⟩⟩,⟨⟨Z440,(R Z4790 u78 78),Z440,Z440⟩,⟨Z1518,Z5527,Z1518,Z1518⟩,⟨Z2576,Z6961,Z2576,Z2576⟩,Z3616⟩,⟨⟨(R Z754 u111 111),(R (R (R Z4914 u15 15) u86 86) u112 112),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1802,(R Z5753 u109 109),Z1802,Z1802⟩,⟨(R u56 (R u53 Z2755 53) 56),(R Z7295 u16 16),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,Z3828⟩,⟨⟨(R u117 Z1062 117),(R Z5104 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2001,Z6253,Z2001,Z2001⟩,⟨(R u57 Z2953 57),Z7502,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4080 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4092 u15 15) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1070 u86 86),(R Z5109 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2010,(R Z6282 u111 111),Z2010,Z2010⟩,⟨(R u121 Z2979 121),(R Z7516 u28 28),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4620,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1319,(R Z5261 u112 112),Z1319,Z1319⟩,⟨Z2224,(R Z6626 u64 64),Z2224,Z2224⟩,⟨Z3355,(R (R Z7722 u28 28) u64 64),Z3355,Z3355⟩⟩,⟨⟨Z462,(R Z4797 u78 78),Z462,Z462⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5535 u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2601,(R Z6979 u111 111),Z2601,Z2601⟩,Z3625⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4923 u15 15),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1814,(R Z5763 u109 109),Z1814,Z1814⟩,⟨(R u53 Z2760 53),(R Z7302 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4162 u86 86) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1152,(R (R Z5141 u86 86) u112 112),Z1152,Z1152⟩,⟨(R u56 Z2050 56),(R (R Z6346 u16 16) u64 64),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7602 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z304,(R (R (R Z4733 u15 15) u78 78) u86 86),Z304,Z304⟩,⟨(R u27 Z1355 27),(R Z5297 u112 112),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2270,(R Z6688 u64 64),Z2270,Z2270⟩,⟨Z3420,(R Z7760 u111 111),Z3420,Z3420⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4842 u78 78) u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1595,(R Z5567 u112 112),Z1595,Z1595⟩,⟨Z2660,(R Z7072 u16 16),Z2660,Z2660⟩,Z3683⟩,⟨⟨Z885,(R Z4992 u15 15),Z885,Z885⟩,⟨(R u68 Z1853 68),(R (R Z5822 u109 109) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2821 53),(R Z7387 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4306,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1181,(R (R Z5170 u86 86) u109 109),Z1181,Z1181⟩,⟨(R u121 Z2112 121),Z6462,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3211,(R Z7649 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4754 u78 78) u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1474,Z5362,Z1474,Z1474⟩,⟨(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112),(R (R Z6790 u16 16) u111 111),(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112)⟩,⟨Z3506,(R Z7826 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z609,(R (R Z4868 u78 78) u109 109),Z609,Z609⟩,⟨(R u65 Z1692 65),(R Z5673 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2721 53),(R Z7126 u28 28),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3733⟩,⟨⟨Z966,(R (R Z5037 u15 15) u112 112),Z966,Z966⟩,⟨(R u117 Z1909 117),Z6002,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2918 57),(R (R Z7435 u16 16) u28 28),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4524 u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1242 57),Z5224,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u110 Z2174 110),(R (R Z6530 u28 28) u64 64),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z7686 u64 64) u111 111),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4775 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1504 32),(R Z5401 u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6871 u111 111),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3575⟩,⟨⟨Z732,(R Z4893 u78 78),Z732,Z732⟩,⟨Z1762,Z5719,Z1762,Z1762⟩,⟨(R u117 Z2742 117),(R Z7237 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3780⟩,⟨⟨(R u68 Z1010 68),(R Z5071 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u110 Z1965 110),Z6146,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u121 Z2942 121),(R Z7468 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4044 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4104 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1090,(R Z5127 u86 86),Z1090,Z1090⟩,⟨(R Z2024 u111 111),(R Z6302 u16 16),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z3036 121),(R Z7530 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z237,(R Z4642 u109 109),Z237,Z237⟩,⟨Z1326,(R Z5270 u112 112),Z1326,Z1326⟩,⟨(R Z2236 u111 111),(R Z6642 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3375,(R (R (R Z7731 u28 28) u64 64) u111 111),Z3375,Z3375⟩⟩,⟨⟨(R Z487 u78 78),(R Z4816 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z5543 u109 109),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2610,(R Z7006 u111 111),Z2610,Z2610⟩,Z3637⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4942 u15 15),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1822 4),(R Z5769 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2784 117),Z7334,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4186 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1158,(R Z5148 u86 86),Z1158,Z1158⟩,⟨(R (R Z2077 u112 112) u120 120),Z6361,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3158,(R Z7634 u28 28),Z3158,Z3158⟩⟩,⟨⟨Z317,(R (R Z4739 u15 15) u78 78),Z317,Z317⟩,⟨(R (R Z1441 u91 91) u96 96),Z5330,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R Z6708 u64 64) u111 111),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3427,Z7782,Z3427,Z3427⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4851 u78 78) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5579,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2666,(R (R Z7079 u16 16) u111 111),Z2666,Z2666⟩,Z3691⟩,⟨⟨Z905,(R (R Z5005 u15 15) u112 112),Z905,Z905⟩,⟨(R u68 Z1860 68),(R Z5841 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2845 117),(R (R Z7410 u16 16) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4398,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R Z5176 u86 86) u112 112),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨(R u121 Z2125 121),(R Z6489 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3235 u64 64),Z7655,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4759 u78 78) u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1481,Z5373,Z1481,Z1481⟩,⟨Z2404,Z6819,Z2404,Z2404⟩,⟨Z3531,(R Z7836 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R Z621 u15 15),(R Z4874 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1712,(R (R Z5680 u109 109) u112 112),Z1712,Z1712⟩,⟨(R u53 Z2726 53),(R Z7151 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3739⟩,⟨⟨Z970,(R Z5050 u15 15),Z970,Z970⟩,⟨Z1931,Z6022,Z1931,Z1931⟩,⟨(R (R u57 Z2929 57) u59 59),(R (R (R Z7441 u16 16) u28 28) u111 111),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4546,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1271 121),(R Z5228 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u110 Z2180 110),Z6541,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3317,(R Z7691 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z422 65),(R Z4779 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1511 32),Z5410,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6883 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3593⟩,⟨⟨Z737,(R (R Z4904 u15 15) u86 86),Z737,Z737⟩,⟨Z1782,(R (R Z5725 u109 109) u112 112),Z1782,Z1782⟩,⟨(R u117 Z2747 117),(R Z7256 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3789⟩,⟨⟨(R u68 Z1016 68),(R Z5079 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1973,(R Z6174 u16 16),Z1973,Z1973⟩,⟨Z2946,(R Z7477 u16 16),Z2946,Z2946⟩,(R (R Z4052 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4120 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1100,(R (R Z5131 u86 86) u112 112),Z1100,Z1100⟩,⟨(R Z2028 u111 111),(R Z6314 u16 16),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),Z7568,(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨Z251,(R Z4666 u112 112),Z251,Z251⟩,⟨Z1335,Z5280,Z1335,Z1335⟩,⟨(R Z2240 u111 111),(R Z6662 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3385,Z7739,Z3385,Z3385⟩⟩,⟨⟨Z493,(R Z4820 u78 78),Z493,Z493⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z5551 u109 109),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R Z2634 u59 59),(R Z7026 u64 64),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3644⟩,⟨⟨(R u65 Z845 65),(R Z4969 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1831 4),(R (R Z5789 u109 109) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z7344 u28 28),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4220,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1164,(R Z5156 u86 86),Z1164,Z1164⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6398 u64 64),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7640 u28 28) u111 111),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z328,(R (R (R Z4743 u15 15) u78 78) u109 109),Z328,Z328⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5335,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2316 u46 46),(R Z6747 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3446,(R (R Z7795 u64 64) u111 111),Z3446,Z3446⟩⟩,⟨⟨(R u68 Z581 68),(R Z4857 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z5657,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩,⟨(R u60 (R u56 Z2677 56) 60),(R Z7094 u64 64),(R u60 (R u56 Z2677 56) 60),(R u60 (R u56 Z2677 56) 60)⟩,Z3713⟩,⟨⟨(R Z915 u86 86),(R (R Z5014 u15 15) u112 112),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1871,Z5855,Z1871,Z1871⟩,⟨(R u56 Z2878 56),(R (R Z7423 u16 16) u28 28),(R u56 Z2878 56),(R u56 Z2878 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4482 u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5182 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2151,(R Z6493 u28 28),Z2151,Z2151⟩,⟨Z3246,Z7668,Z3246,Z3246⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4763 u78 78) u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1496,(R Z5382 u109 109),Z1496,Z1496⟩,⟨Z2412,(R Z6829 u28 28),Z2412,Z2412⟩,⟨Z3540,(R Z7848 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4878 u78 78) u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1738,(R Z5691 u112 112),Z1738,Z1738⟩,⟨(R u53 Z2732 53),(R (R Z7171 u64 64) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3759⟩,⟨⟨(R u4 Z982 4),(R Z5061 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u110 Z1952 110),(R Z6058 u28 28),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u121 Z2934 121),(R Z7447 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4020 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4566,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1288,Z5234,Z1288,Z1288⟩,⟨Z2194,(R Z6557 u111 111),Z2194,Z2194⟩,⟨Z3327,(R (R Z7696 u28 28) u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z430 65),(R Z4787 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1515 32),Z5522,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6940 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3613⟩,⟨⟨Z745,(R (R Z4911 u15 15) u86 86),Z745,Z745⟩,⟨Z1790,(R Z5733 u112 112),Z1790,Z1790⟩,⟨(R u117 Z2752 117),(R Z7286 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3823⟩,⟨⟨(R u53 Z1036 53),(R Z5086 u86 86),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1986,Z6214,Z1986,Z1986⟩,⟨(R u60 (R u57 Z2950 57) 60),(R (R (R Z7487 u16 16) u64 64) u111 111),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩,(R Z4068 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4134 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,(R Z5137 u86 86),Z1137,Z1137⟩,⟨(R u56 Z2033 56),(R Z6329 u16 16),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7582 u28 28),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4690,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1339,(R Z5290 u109 109),Z1339,Z1339⟩,⟨(R u60 Z2245 60),(R Z6670 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3413,(R Z7753 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z532,(R Z4838 u78 78),Z532,Z532⟩,⟨Z1568,Z5558,Z1568,Z1568⟩,⟨Z2647,(R Z7053 u16 16),Z2647,Z2647⟩,Z3672⟩,⟨⟨Z859,(R Z4974 u15 15),Z859,Z859⟩,⟨(R u4 Z1837 4),(R Z5801 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2817 53),(R Z7367 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3864⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4234,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1177,(R Z5164 u86 86),Z1177,Z1177⟩,⟨(R u57 Z2095 57),(R Z6449 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3199,Z7644,Z3199,Z3199⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4749 u15 15) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1470,Z5353,Z1470,Z1470⟩,⟨Z2321,(R (R Z6782 u16 16) u28 28),Z2321,Z2321⟩,⟨Z3495,(R Z7820 u111 111),Z3495,Z3495⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4861 u78 78) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1659,Z5667,Z1659,Z1659⟩,⟨(R Z2715 u120 120),(R Z7117 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3726⟩,⟨⟨(R u27 Z935 27),(R Z5028 u15 15),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u53 Z1885 53),Z5974,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R u56 Z2884 56) u64 64),(R Z7429 u16 16),(R (R u56 Z2884 56) u64 64),(R (R u56 Z2884 56) u64 64)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4510,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5202,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u110 Z2163 110),(R Z6512 u28 28),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R Z3261 u111 111),(R Z7677 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z384,(R Z4770 u78 78),Z384,Z384⟩,⟨Z1500,(R (R Z5390 u109 109) u112 112),Z1500,Z1500⟩,⟨Z2459,Z6842,Z2459,Z2459⟩,Z3568⟩,⟨⟨Z657,(R (R Z4884 u78 78) u112 112),Z657,Z657⟩,⟨Z1750,(R Z5710 u112 112),Z1750,Z1750⟩,⟨(R u117 Z2738 117),(R (R Z7199 u16 16) u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3763⟩,⟨⟨(R u68 Z1002 68),(R (R Z5065 u86 86) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u110 Z1961 110),(R Z6110 u16 16),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u121 Z2938 121),(R (R Z7452 u16 16) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4594 u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1312 u28 28),(R Z5251 u112 112),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2210 u59 59),Z6580,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3341,(R Z7703 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z447,(R (R Z4791 u78 78) u109 109),Z447,Z447⟩,⟨Z1519,Z5531,Z1519,Z1519⟩,⟨Z2581,(R Z6968 u111 111),Z2581,Z2581⟩,Z3617⟩,⟨⟨(R Z755 u111 111),(R (R Z4915 u15 15) u86 86),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1803,(R Z5754 u112 112),Z1803,Z1803⟩,⟨(R u56 (R u53 Z2756 53) 56),(R (R Z7296 u16 16) u28 28),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,Z3829⟩,⟨⟨(R u117 Z1064 117),(R Z5105 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2003,Z6266,Z2003,Z2003⟩,⟨(R u57 Z2955 57),Z7510,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4082 u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28784 ok28784)
