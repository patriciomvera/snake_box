import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s35817 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 882808893406216252) (lf 90117)) (node (lf 15369412773) (lf 963865983809404974) (lf 15369412773) (lf 15369412773)) (node (lf 5973352521) (lf 1022408384944848918) (lf 5973352521) (lf 5973352521)) (node (lf 16040911023) (lf 891813890819145742) (lf 16040911023) (lf 16040911023))) (node (node (lf 1646745) (lf 13691297868) (lf 140752253911108) (lf 1646745)) (node (lf 1062952877965000844) (lf 102260621869114) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1071971074416656582) (lf 1022420480646676518) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1007675) (lf 990896381558767636) (lf 1007675) (lf 1007675))) (node (node (lf 14027071633) (lf 112155823800348) (lf 14027071633) (lf 14027071633)) (node (lf 134702591025301) (lf 126457662455886) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696389844703002650) (lf 1022425980218163268) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326223) (lf 7010609509406131847194) (lf 3326223) (lf 3326223))) (node (node (lf 10404224881745549475850) (lf 963882481047224396) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 140200551866527) (lf 9372081023002843512934) (lf 140200551866527) (lf 140200551866527)) (node (lf 1908841) (lf 1153009474932572172) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 990883188492779556) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1204359) (lf 10603429895) (lf 972886383511928902) (lf 1204359)) (node (lf 3288670247) (lf 9372080992216517935150) (lf 3288670247) (lf 3288670247)) (node (lf 6107537483) (lf 101165405331482) (lf 6107537483) (lf 6107537483)) (node (lf 958515) (lf 1153030365788028942) (lf 958515) (lf 958515))) (node (node (lf 7453250302387237781643) (lf 14362001413) (lf 140752254009424) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 12483166266) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027448465) (lf 124809335144496) (lf 14027448465) (lf 14027448465)) (node (lf 139104127525053) (lf 140747421237268) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 7748434236364146507923) (lf 7516880924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416516248) (lf 139646433181780) (lf 12416516248) (lf 12416516248)) (node (lf 14832771233) (lf 1044959922079203408) (lf 14832771233) (lf 14832771233)) (node (lf 3178785) (lf 6125057710773940551712) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 139648580960340) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 1022420478901846028) (lf 4765294659) (lf 4765294659)) (node (lf 893003) (lf 1044936278015803404) (lf 893003) (lf 893003)) (node (lf 3244369) (lf 855785095410728998) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1613957) (lf 10604306516) (lf 1153029269363392572) (lf 1613957)) (node (lf 1400875) (lf 98962086985780) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1022408385615937568) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 6493974571253223391252) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723237347941498886) (lf 1144052852743716988) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1450033) (lf 112157702963276) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 16846127288) (lf 1761367) (lf 1761367)) (node (lf 9445881521099734106302) (lf 972878684648833046) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1237015) (lf 15435874332) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 125358687682646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876195) (lf 7010402336126691033100) (lf 1876195) (lf 1876195)) (node (lf 3326247) (lf 855785095008075808) (lf 3326247) (lf 3326247))) (node (node (lf 720663361889681550) (lf 139648580960368) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8412634141899923931268) (lf 1022413881966198798) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958059) (lf 990910674673270796) (lf 1958059) (lf 1958059)) (node (lf 3473755) (lf 882806693846089776) (lf 3473755) (lf 3473755)))) (node (node (node (lf 335897) (lf 95666437783598) (lf 1153040264614051902) (lf 335897)) (node (lf 11879669901) (lf 9371972909123995729972) (lf 11879669901) (lf 11879669901)) (node (lf 1695823) (lf 140754333990944) (lf 1695823) (lf 1695823)) (node (lf 16443547829) (lf 990888684977258516) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288473615) (lf 837768490630152220) (lf 3288473615) (lf 3288473615)) (node (lf 12550824099) (lf 13825114190) (lf 12550824099) (lf 12550824099)) (node (lf 1108004270019068102) (lf 138003474776124) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3383707) (lf 6936696432321592819738) (lf 3383707) (lf 3383707))) (node (node (lf 5972893717) (lf 1135002774213197870) (lf 5972893717) (lf 5972893717)) (node (lf 16980091067) (lf 1144040757645852762) (lf 16980091067) (lf 16980091067)) (node (lf 9003074083391570215076) (lf 8559955859918876213260) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359035) (lf 990896382364074016) (lf 3359035) (lf 3359035))) (node (node (lf 11476967587) (lf 918829987535618094) (lf 11476967587) (lf 11476967587)) (node (lf 127007486173379) (lf 124806918995988) (lf 127007486173379) (lf 127007486173379)) (node (lf 16980484301) (lf 828750301896114190) (lf 16980484301) (lf 16980484301)) (node (lf 3359083) (lf 990896383437815856) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548871) (lf 3416479) (lf 103366441812028) (lf 548871)) (node (lf 6912598055) (lf 9371909855430677545006) (lf 6912598055) (lf 6912598055)) (node (lf 14027399367) (lf 1022424877619511318) (lf 14027399367) (lf 14027399367)) (node (lf 1144045712428351662) (lf 1044936278150021134) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1006739467) (lf 963883579015348302) (lf 990906280519008326) (lf 1006739467)) (node (lf 34637904994343) (lf 963872580879171642) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071971074416623758) (lf 1022435873809694758) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2072701) (lf 7969876226739257507860) (lf 2072701) (lf 2072701))) (node (node (lf 1543675923) (lf 13690830876) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 138552290541646) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16980353229) (lf 124807723860036) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 990896381961420826) (lf 3277077) (lf 3277077))) (node (node (lf 837756402512576650) (lf 113260301549646) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139650796044446) (lf 138001326563388) (lf 139650796044446) (lf 139650796044446)) (node (lf 62129454243881) (lf 990883186882166796) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227975) (lf 120958628429860) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 102263507337244) (lf 1044949475108126800) (lf 1597579)) (node (lf 7046832169) (lf 918833285667848244) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 1022421579353014298) (lf 13758980235) (lf 13758980235)) (node (lf 811091) (lf 120955809284110) (lf 811091) (lf 811091))) (node (node (lf 9887580933094851559428) (lf 1106010) (lf 1044956074325377112) (lf 9887580933094851559428)) (node (lf 131404458762415) (lf 139650460008506) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 140752723509296) (lf 5839167571) (lf 5839167571)) (node (lf 9335178535360133824700) (lf 6493974572352735019030) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 46731190542357) (lf 117653784674332) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665770) (lf 917588) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17248755873) (lf 1044959922616074328) (lf 17248755873) (lf 17248755873)) (node (lf 3326241) (lf 828753601639006240) (lf 3326241) (lf 3326241))) (node (node (lf 10478020867438799962124) (lf 14362591318) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14161600707) (lf 1022431474018287628) (lf 14161600707) (lf 14161600707)) (node (lf 909355) (lf 990895281510252556) (lf 909355) (lf 909355)) (node (lf 3424597) (lf 140749837746214) (lf 3424597) (lf 3424597)))) (node (node (node (lf 581639) (lf 10604290160) (lf 1153040264479834172) (lf 581639)) (node (lf 3959775267) (lf 1135006070466052148) (lf 3959775267) (lf 3959775267)) (node (lf 130306960662733) (lf 846764697520144416) (lf 130306960662733) (lf 130306960662733)) (node (lf 1859763) (lf 7231844334202947633172) (lf 1859763) (lf 1859763))) (node (node (lf 96217938911371) (lf 112160789856284) (lf 96217938911371) (lf 96217938911371)) (node (lf 11216124826914795094032) (lf 125358016593996) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232641470487) (lf 17181925560) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249067261) (lf 140749837615126) (lf 17249067261) (lf 17249067261))) (node (node (lf 118208171548823) (lf 16912449564) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124085) (lf 9371981935014948159574) (lf 4094124085) (lf 4094124085)) (node (lf 1876069) (lf 639588119208902668) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 101165807943712) (lf 3178801) (lf 3178801))) (node (node (lf 855771350710796430) (lf 810743596075876398) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630279) (lf 1022431474152505358) (lf 1630279) (lf 1630279)) (node (lf 1663147) (lf 1153049057351761932) (lf 1663147) (lf 1663147)) (node (lf 3244383) (lf 101166881685552) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1187975) (lf 11678031918) (lf 140750239809598) (lf 1187975)) (node (lf 12685025445) (lf 1135006070466281524) (lf 12685025445) (lf 12685025445)) (node (lf 43435743043599) (lf 1022420480512458788) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523800663) (lf 972878684514615316) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957261) (lf 1035926877187244060) (lf 5435957261) (lf 5435957261)) (node (lf 33538661720085) (lf 8412679181188222074958) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108004270018969750) (lf 1044959920737026108) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3260681) (lf 1153009475872096282) (lf 3260681) (lf 3260681))) (node (node (lf 12416393367) (lf 98966650437684) (lf 12416393367) (lf 12416393367)) (node (lf 516155) (lf 16912449626) (lf 516155) (lf 516155)) (node (lf 108203214782563847118798886) (lf 6936669403027247153164) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 990899680899006496) (lf 3506491) (lf 3506491))) (node (node (lf 8338730055520019054755) (lf 927837186790375470) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 1022425976996937748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211047) (lf 6494001589552452780046) (lf 7584211047) (lf 7584211047)) (node (lf 3285391) (lf 990900781484392496) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3539325) (lf 972881985465417790) (lf 286739)) (node (lf 127005338427555) (lf 1144009971320176686) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270277) (lf 124809334931478) (lf 14564270277) (lf 14564270277)) (node (lf 13577312605488510992464) (lf 7231979438893234110478) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403029131) (lf 125351037140997) (lf 120959567380550) (lf 10403029131)) (node (lf 34637770711055) (lf 9371909862027747311674) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434569) (lf 140752723427366) (lf 62127843434569) (lf 62127843434569)) (node (lf 1711436586065690684) (lf 891794096388620308) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10403094675) (lf 963883575726948380) (lf 10403094675) (lf 10403094675)) (node (lf 4228177943) (lf 1026938369496236116) (lf 4228177943) (lf 4228177943)) (node (lf 69825364451407) (lf 1022435875957178438) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227927) (lf 891797394923503642) (lf 3227927) (lf 3227927))) (node (node (lf 102264984453258) (lf 13825720398) (lf 102264984453258) (lf 102264984453258)) (node (lf 4094042145) (lf 1022401787203895308) (lf 4094042145) (lf 4094042145)) (node (lf 128108541542600) (lf 7674638245168773726220) (lf 128108541542600) (lf 128108541542600)) (node (lf 3375437) (lf 990896382632509476) (lf 3375437) (lf 3375437)))) (node (node (node (lf 7158066364012550996100) (lf 125353251864604) (lf 1044953873154637912) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 927840484922605620) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 1022435873004388378) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 990874391325884436) (lf 2023669) (lf 2023669))) (node (node (lf 9731940491) (lf 15301910628) (lf 17181671518) (lf 9731940491)) (node (lf 131403384938639) (lf 9371873843126332932172) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107586579) (lf 124807187726396) (lf 6107586579) (lf 6107586579)) (node (lf 14093884496544902398014) (lf 8560009908611962896406) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 83418980840614172431630340) (lf 125351037190172) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124557991190806554) (lf 17046683732) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140752254075040) (lf 17181671523) (lf 140752254075040) (lf 140752254075040)) (node (lf 3260709) (lf 6936768493214165762080) (lf 3260709) (lf 3260709))) (node (node (lf 105014166282395) (lf 1294426) (lf 105014166282395) (lf 105014166282395)) (node (lf 46734412161093) (lf 124803965763596) (lf 46734412161093) (lf 46734412161093)) (node (lf 109412288176133264657432618) (lf 7674701295563557027852) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3178841) (lf 1153025969352065062) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1630343) (lf 138549069389948) (lf 1044938474623057980) (lf 1630343)) (node (lf 1532075) (lf 9298122882434240004148) (lf 1532075) (lf 1532075)) (node (lf 130305886822541) (lf 1022425977802244128) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389566565) (lf 8560009907512451268628) (lf 8389566565) (lf 8389566565))) (node (node (lf 6420178585566483398790) (lf 10603937820) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466419) (lf 9298194953222417596492) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 891816086956720188) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3227907) (lf 1153025968278323222) (lf 3227907) (lf 3227907))) (node (node (lf 963853893275631750) (lf 918829992099020846) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570860085) (lf 138552827412566) (lf 68723570860085) (lf 68723570860085)) (node (lf 134705812644037) (lf 828743704692031500) (lf 134705812644037) (lf 134705812644037)) (node (lf 3424565) (lf 7231970441589584003104) (lf 3424565) (lf 3424565))) (node (node (lf 1297054836503805968) (lf 9371756733043346669614) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 98531217785703672605851654) (lf 1044959917650018318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389533805) (lf 6124994650483552600078) (lf 8389533805) (lf 8389533805)) (node (lf 3514795) (lf 7231970450385677025328) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187973) (lf 12080685108) (lf 8560181070686570725444) (lf 1187973)) (node (lf 15906250893) (lf 9372080995515052818484) (lf 15906250893) (lf 15906250893)) (node (lf 100949364644899552838074382) (lf 1022431475628900388) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974935) (lf 7010609506107596963860) (lf 974935) (lf 974935))) (node (node (lf 9731956877) (lf 1144013269854748700) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 9298122896727891165262) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691760790363645214744) (lf 140754334220348) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195149) (lf 6936768489915630878746) (lf 3195149) (lf 3195149))) (node (node (lf 14563877013) (lf 1144013272002838580) (lf 14563877013) (lf 14563877013)) (node (lf 1040447) (lf 15301738596) (lf 1040447) (lf 1040447)) (node (lf 135805324288167) (lf 6493974566855176880140) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408193) (lf 990906277968871456) (lf 3408193) (lf 3408193))) (node (node (lf 10773348921001831055364) (lf 9371873826633658515502) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 138003474448404) (lf 1646665) (lf 1646665)) (node (lf 8523735143) (lf 1153012773601722382) (lf 8523735143) (lf 8523735143)) (node (lf 3457393) (lf 1153035865627951152) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 120959433900100) (lf 1204357)) (node (lf 1035923583082487942) (lf 126455514972206) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638143177) (lf 1022405086678351898) (lf 15638143177) (lf 15638143177)) (node (lf 13577312605488242360368) (lf 7674728318260832927758) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11476787339) (lf 1089620) (lf 972891875030270032) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 8486529196882861523002) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396716465226540187664) (lf 1130506872374657072) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141304224653533) (lf 990910675210141716) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12013723795) (lf 1144027563506122780) (lf 12013723795) (lf 12013723795)) (node (lf 101716906541208) (lf 126450683035732) (lf 101716906541208) (lf 101716906541208)) (node (lf 14832836817) (lf 140752723689542) (lf 14832836817) (lf 14832836817)) (node (lf 3162395) (lf 120956614590490) (lf 3162395) (lf 3162395))) (node (node (lf 33537319477275) (lf 125354929586260) (lf 33537319477275) (lf 33537319477275)) (node (lf 1441185969645944864) (lf 1022413881831981068) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 128108541313192) (lf 855785093665898508) (lf 128108541313192) (lf 128108541313192)) (node (lf 3457359) (lf 990888686185218086) (lf 3457359) (lf 3457359)))) (node (node (node (lf 565253) (lf 229383) (lf 17181671608) (lf 565253)) (node (lf 12416589993) (lf 113261777895476) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531386380) (lf 1044959918455324698) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007219) (lf 6936669407425293664276) (lf 2007219) (lf 2007219))) (node (node (lf 1171471) (lf 138547391594608) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 1144026463994544204) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972254741) (lf 124807858815046) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304358953151) (lf 6936768487716607623190) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 83572884127876) (lf 15301640220) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015911276699) (lf 14362034262) (lf 105015911276699) (lf 105015911276699)) (node (lf 827491) (lf 17181728862) (lf 827491) (lf 827491)) (node (lf 3211559) (lf 792721501656055840) (lf 3211559) (lf 3211559))) (node (node (lf 87421577519247) (lf 126454441312358) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926681115941660810297348) (lf 1022399588314824718) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941675) (lf 7674728317161321299980) (lf 1941675) (lf 1941675)) (node (lf 3342681) (lf 990906278371524646) (lf 3342681) (lf 3342681)))) (node (node (node (lf 335877) (lf 810743599364210734) (lf 882809986878046270) (lf 335877)) (node (lf 11745452171) (lf 12080332852) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 138003474546720) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852564533) (lf 990882087907393556) (lf 7852564533) (lf 7852564533))) (node (node (lf 7600842271574514024582) (lf 139648580960284) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3959840787) (lf 139651667968076) (lf 3959840787) (lf 3959840787)) (node (lf 119311441649815) (lf 972880880249536572) (lf 119311441649815) (lf 119311441649815)) (node (lf 3416479) (lf 140752253534230) (lf 3416479) (lf 3416479))) (node (node (lf 1677910037) (lf 95668115554350) (lf 1677910037) (lf 1677910037)) (node (lf 8389107741) (lf 15301640282) (lf 8389107741) (lf 8389107741)) (node (lf 9003074085041039229124) (lf 7674512144379207122956) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408183) (lf 846764697184600096) (lf 3408183) (lf 3408183))) (node (node (lf 1335331) (lf 837765195719196718) (lf 1335331) (lf 1335331)) (node (lf 113812943986883) (lf 1022407285298987028) (lf 113812943986883) (lf 113812943986883)) (node (lf 8389501005) (lf 990876589946519566) (lf 8389501005) (lf 8389501005)) (node (lf 3408231) (lf 990895283926171696) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1253521) (lf 12483338298) (lf 8560226106682844512324) (lf 1253521)) (node (lf 15906349197) (lf 927843783860142138) (lf 15906349197) (lf 15906349197)) (node (lf 114912858267791) (lf 140752723410980) (lf 114912858267791) (lf 114912858267791)) (node (lf 139654554501334) (lf 846758100114833428) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 10805715085) (lf 102262098051100) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447589) (lf 1135020364117262414) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384921) (lf 138003474792510) (lf 14564384921) (lf 14564384921)) (node (lf 3162383) (lf 855785094605422618) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 12483543098) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 15435956326) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870068535266394310) (lf 7674566187574735667212) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178821) (lf 1044956070567280672) (lf 3178821) (lf 3178821))) (node (node (lf 125905424130211) (lf 95665028497454) (lf 125905424130211) (lf 125905424130211)) (node (lf 7047028807) (lf 140754333892628) (lf 7047028807) (lf 7047028807)) (node (lf 8523735087) (lf 990888684574605326) (lf 8523735087) (lf 8523735087)) (node (lf 3424627) (lf 1044956071641022512) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 936852088934760508) (lf 155653)) (node (lf 8412526037914533249156) (lf 963865985285799982) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 124806919012374) (lf 7047094345) (lf 7047094345)) (node (lf 17114718415) (lf 936849887092932622) (lf 17114718415) (lf 17114718415))) (node (node (lf 1646761) (lf 13690830855) (lf 140750642462788) (lf 1646761)) (node (lf 1062952877562298508) (lf 102262098264122) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 936862535504150670) (lf 1022424878693253158) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2072827) (lf 1153025968144105492) (lf 2072827) (lf 2072827))) (node (node (lf 14027202705) (lf 963882476215304220) (lf 14027202705) (lf 14027202705)) (node (lf 103915996881045) (lf 13825343566) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696389844702937114) (lf 1022431477776384068) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3178773) (lf 7674692296060883664922) (lf 3178773) (lf 3178773))) (node (node (lf 10404368996933625331722) (lf 112160789971020) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 140200551768223) (lf 16912449648) (lf 140200551768223) (lf 140200551768223)) (node (lf 62129454243941) (lf 828752500785184780) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342661) (lf 828759099465662500) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335431) (lf 95666437472284) (lf 120959568117830) (lf 1335431)) (node (lf 7046766631) (lf 837768492375031860) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 124806919045146) (lf 6107553867) (lf 6107553867)) (node (lf 974947) (lf 990906276760911886) (lf 974947) (lf 974947))) (node (node (lf 1155085) (lf 14362402902) (lf 140751447769168) (lf 1155085)) (node (lf 97318524477583) (lf 1135009369001164858) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432137) (lf 138003474677808) (lf 14027432137) (lf 14027432137)) (node (lf 9445872513900345131228) (lf 1153049057888632852) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1220629) (lf 688156) (lf 1220629) (lf 1220629)) (node (lf 101716906541208) (lf 15301640276) (lf 101716906541208) (lf 101716906541208)) (node (lf 17248788641) (lf 140752723771472) (lf 17248788641) (lf 17248788641)) (node (lf 3211553) (lf 990882088712699936) (lf 3211553) (lf 3211553))) (node (node (lf 33537319477269) (lf 117658348109910) (lf 33537319477269) (lf 33537319477269)) (node (lf 13356277955) (lf 1022421578413490188) (lf 13356277955) (lf 13356277955)) (node (lf 892971) (lf 140749837533196) (lf 892971) (lf 892971)) (node (lf 3260753) (lf 936849888703545382) (lf 3260753) (lf 3260753)))) (node (node (node (lf 122887) (lf 117658348478550) (lf 1153030368875036732) (lf 122887)) (node (lf 3154468899) (lf 1035926877187506228) (lf 3154468899) (lf 3154468899)) (node (lf 121509793849485) (lf 1022413883174158368) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056419) (lf 828750302298767380) (lf 2056419) (lf 2056419))) (node (node (lf 9961593105863934074886) (lf 1144052852877934716) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 7583703087) (lf 13690945612) (lf 7583703087) (lf 7583703087)) (node (lf 52232775721031) (lf 127558584041576) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153061709118619838) (lf 120958628315158) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10256777027746147745798) (lf 1135033558256893980) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224218816401005428890) (lf 9371972927815693402198) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892579) (lf 7305550241306580729868) (lf 1892579) (lf 1892579)) (node (lf 3408175) (lf 936849888300892192) (lf 3408175) (lf 3408175))) (node (node (lf 855771900802187414) (lf 16912728188) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1026930679425286276) (lf 124806918946830) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859787) (lf 120955675066380) (lf 1859787) (lf 1859787)) (node (lf 3490139) (lf 936849889374634032) (lf 3490139) (lf 3490139)))) (node (node (node (lf 598041) (lf 95666437832750) (lf 120959030509630) (lf 598041)) (node (lf 12684976293) (lf 126455917625396) (lf 12684976293) (lf 12684976293)) (node (lf 52232238784583) (lf 1022408385884373028) (lf 52232238784583) (lf 52232238784583)) (node (lf 138554908639412) (lf 1153018271562596372) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 5435957263) (lf 918833285130780700) (lf 5435957263) (lf 5435957263)) (node (lf 12550824083) (lf 1135020364117213262) (lf 12550824083) (lf 12550824083)) (node (lf 972895731106496662) (lf 103360737558588) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3178761) (lf 7674566195271317061658) (lf 3178761) (lf 3178761))) (node (node (lf 5972959257) (lf 837768497341087796) (lf 5972959257) (lf 5972959257)) (node (lf 16980091061) (lf 917594) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 1153002877862707212) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 8560145022098342395936) (lf 3391803) (lf 3391803))) (node (node (lf 12013838499) (lf 112161863598126) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 846758100450377748) (lf 127008023044291) (lf 127008023044291)) (node (lf 2072813) (lf 6936696425724523053070) (lf 2072813) (lf 2072813)) (node (lf 3391851) (lf 1153025970023153712) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 155659) (lf 3441021) (lf 1044938479991849020) (lf 155659)) (node (lf 88859811084653856798556166) (lf 95665028546606) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 1022425977131155478) (lf 14564270279) (lf 14564270279)) (node (lf 62129856913489) (lf 140749837549582) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812045835) (lf 113258624057422) (lf 8560226107782356140102) (lf 1812045835)) (node (lf 26941189316623) (lf 963872582355566650) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071970524325265550) (lf 124809335062566) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1711436586065756268) (lf 990899680093700116) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1812111379) (lf 1135019264605519900) (lf 1812111379) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 139651802185806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16913244364) (lf 1044959921273897028) (lf 16913244364) (lf 16913244364)) (node (lf 3326229) (lf 1153025968546758682) (lf 3326229) (lf 3326229))) (node (node (lf 86871821664394) (lf 963883580558852174) (lf 86871821664394) (lf 86871821664394)) (node (lf 139650795946142) (lf 1022395190134030348) (lf 139650795946142) (lf 139650795946142)) (node (lf 62129454227529) (lf 828759097855049740) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260743) (lf 1044936279626416164) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 5637373959) (lf 140751448506448) (lf 1335443)) (node (lf 11342766245) (lf 8486421107193269551156) (lf 11342766245) (lf 11342766245)) (node (lf 13893198019) (lf 1022424877887946778) (lf 13893198019) (lf 13893198019)) (node (lf 811059) (lf 140752253468686) (lf 811059) (lf 811059))) (node (node (lf 81000833945388945089052676) (lf 139646433181703) (lf 140752254074968) (lf 81000833945388945089052676)) (node (lf 131403519221903) (lf 9372080998813587701818) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107603027) (lf 140749300523056) (lf 6107603027) (lf 6107603027)) (node (lf 2089087) (lf 828750302432985110) (lf 2089087) (lf 2089087))) (node (node (lf 46732801187861) (lf 14362001436) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665754) (lf 138546787516500) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248690337) (lf 140752723837016) (lf 17248690337) (lf 17248690337)) (node (lf 3178789) (lf 990883188224344096) (lf 3178789) (lf 3178789))) (node (node (lf 10478020865789331144716) (lf 1144031963700510806) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14161633475) (lf 1022435872064864268) (lf 14161633475) (lf 14161633475)) (node (lf 811083) (lf 846753702068322316) (lf 811083) (lf 811083)) (node (lf 3473749) (lf 990895283255083046) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1171591) (lf 10604306544) (lf 120958896291900) (lf 1171591)) (node (lf 3959775243) (lf 1144013269855010868) (lf 3959775243) (lf 3959775243)) (node (lf 121510062301325) (lf 1022420480244023328) (lf 121510062301325) (lf 121510062301325)) (node (lf 1728691) (lf 7674566191972782178324) (lf 1728691) (lf 1728691))) (node (node (lf 113810124955787) (lf 113260301500444) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879702697) (lf 9298185946023162839116) (lf 11879702697) (lf 11879702697)) (node (lf 52232641372183) (lf 855787289937690684) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249059068) (lf 990895282181341206) (lf 17249059068) (lf 17249059068))) (node (node (lf 118208171532435) (lf 17046683676) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124061) (lf 14362214486) (lf 4094124061) (lf 4094124061)) (node (lf 57731139018789) (lf 5682263784414951669772) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244337) (lf 1044936279357980704) (lf 3244337) (lf 3244337))) (node (node (lf 1318945) (lf 810743596478529582) (lf 1318945) (lf 1318945)) (node (lf 47834057990211) (lf 1022435872199081998) (lf 47834057990211) (lf 47834057990211)) (node (lf 9224444023323630321834) (lf 828743704826249230) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3277151) (lf 1044936280431722544) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1253511) (lf 1135002772535476270) (lf 1153049060707205182) (lf 1253511)) (node (lf 11879620749) (lf 1144013269855240244) (lf 11879620749) (lf 11879620749)) (node (lf 52232104501263) (lf 1022421580024102948) (lf 52232104501263) (lf 52232104501263)) (node (lf 1040503) (lf 120958628298772) (lf 1040503) (lf 1040503))) (node (node (lf 3288604689) (lf 98963563118620) (lf 3288604689) (lf 3288604689)) (node (lf 11363716799950764785700) (lf 8486466157483194499150) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1108003719927611542) (lf 140750105632828) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293449) (lf 990882088310046746) (lf 3293449) (lf 3293449))) (node (node (lf 14563877015) (lf 98966650617908) (lf 14563877015) (lf 14563877015)) (node (lf 4228341807) (lf 17046683738) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563297027211302) (lf 990876589812301836) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522875) (lf 8560172043696106668064) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 927837188266770478) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 1022431474555158548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523751535) (lf 828753600431046670) (lf 8523751535) (lf 8523751535)) (node (lf 3375473) (lf 1153030368069730352) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548899) (lf 3359103) (lf 120959031246910) (lf 548899)) (node (lf 783718705347707014) (lf 8486529190285791756334) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012101) (lf 124804636852246) (lf 15638012101) (lf 15638012101)) (node (lf 13577312605488510992432) (lf 990896381156114446) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11476770955) (lf 125353251864660) (lf 140752253927494) (lf 11476770955)) (node (lf 91276186993368266130636814) (lf 102262098313274) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843434513) (lf 124806919225392) (lf 62127843434513) (lf 62127843434513)) (node (lf 14020088513050675347516) (lf 990906277163565076) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013707411) (lf 113255738097692) (lf 12013707411) (lf 12013707411)) (node (lf 1396180759832051750) (lf 1035945568885194836) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 69825364418639) (lf 124809335324742) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277079) (lf 990906277566218266) (lf 3277079) (lf 3277079))) (node (node (lf 837756402512576650) (lf 1144027565653999694) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1441185969645944864) (lf 1022405085738827788) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 128108541542568) (lf 990888684440387596) (lf 128108541542568) (lf 128108541542568)) (node (lf 3457357) (lf 140752253648932) (lf 3457357) (lf 3457357)))) (node (node (node (lf 106501) (lf 8926396444) (lf 140751985377368) (lf 106501)) (node (lf 11879653541) (lf 7896134304032744914996) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 124809334964250) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056437) (lf 1153003977911222292) (lf 2056437) (lf 2056437))) (node (node (lf 13758472331) (lf 1135032459349426276) (lf 140753059414120) (lf 13758472331)) (node (lf 131404458745999) (lf 112157702914124) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134467) (lf 104465953480766) (lf 14430134467) (lf 14430134467)) (node (lf 14093884496544365527102) (lf 7305658333195195957270) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 83418980840616371656237060) (lf 737308) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105016045559987) (lf 1144052852273938516) (lf 105016045559987) (lf 105016045559987)) (node (lf 140752254009504) (lf 17181728988) (lf 140752254009504) (lf 140752254009504)) (node (lf 3309861) (lf 7305703374689027883040) (lf 3309861) (lf 3309861))) (node (node (lf 88521357582479) (lf 139648580960346) (lf 88521357582479) (lf 88521357582479)) (node (lf 55531042086981) (lf 1044959917515800588) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958125) (lf 990896381021896716) (lf 1958125) (lf 1958125)) (node (lf 3211609) (lf 990899681301659686) (lf 3211609) (lf 3211609)))) (node (node (node (lf 139271) (lf 138549069406332) (lf 140750105591868) (lf 139271)) (node (lf 1400971) (lf 9371909858729212428340) (lf 1400971) (lf 1400971)) (node (lf 130306960629901) (lf 1022431475360464928) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389566549) (lf 1153009475469443092) (lf 8389566549) (lf 8389566549))) (node (node (lf 7600770206283894702214) (lf 126454441230364) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 434227) (lf 13691125836) (lf 434227) (lf 434227)) (node (lf 119311441748167) (lf 1022425979681292348) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260675) (lf 7674737329858134196246) (lf 3260675) (lf 3260675))) (node (node (lf 963857191877664902) (lf 927837191353778222) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 68723570860061) (lf 139652339056726) (lf 68723570860061) (lf 68723570860061)) (node (lf 134705812644005) (lf 6936642381429482881036) (lf 134705812644005) (lf 134705812644005)) (node (lf 3506485) (lf 7305757417884556427296) (lf 3506485) (lf 3506485))) (node (node (lf 10805829785) (lf 837765193840148526) (lf 10805829785) (lf 10805829785)) (node (lf 98531217821732469624815622) (lf 1022399588717477908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194637) (lf 828744804337893390) (lf 7584194637) (lf 7584194637)) (node (lf 3424613) (lf 7305757426680649449520) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1253509) (lf 1026922978548154426) (lf 1153030369411907652) (lf 1253509)) (node (lf 12684927117) (lf 918836586081779770) (lf 12684927117) (lf 12684927117)) (node (lf 114912858300615) (lf 124809335046180) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114783975) (lf 7231970434992514236436) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805715087) (lf 918836583665713180) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740181) (lf 1026933971449757774) (lf 101716973740181) (lf 101716973740181)) (node (lf 1549287205854838808) (lf 1022424880303865918) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3244301) (lf 990888685379911706) (lf 3244301) (lf 3244301))) (node (node (lf 12416458905) (lf 918836589168787514) (lf 12416458905) (lf 12416458905)) (node (lf 8523341871) (lf 138553766936676) (lf 8523341871) (lf 8523341871)) (node (lf 128108608413863) (lf 828750301761896460) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440961) (lf 8560226086891635212320) (lf 3440961) (lf 3440961))) (node (node (lf 88255274414891845003001860) (lf 963865983540953134) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 124804502634516) (lf 4899528773) (lf 4899528773)) (node (lf 7449927759) (lf 828759097989267470) (lf 7449927759) (lf 7449927759)) (node (lf 3482023) (lf 990910677089189936) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1044942878038360132) (lf 1335429)) (node (lf 1035923583015338118) (lf 11677859886) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8560262142083443769540) (lf 1022407285701640218) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 974965) (lf 882783598598979598) (lf 974965) (lf 974965))) (node (node (lf 13624270987) (lf 138546787287045) (lf 8560262142076933308496) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 125356808634426) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396716465226405969936) (lf 1022424879364341808) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141304224653501) (lf 120956211937300) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14161207443) (lf 117653516222492) (lf 14161207443) (lf 14161207443)) (node (lf 12416614568) (lf 7516930132) (lf 12416614568) (lf 12416614568)) (node (lf 17248788697) (lf 1022435876628267088) (lf 17248788697) (lf 17248788697)) (node (lf 3277083) (lf 1044956070164627482) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 10604118100) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926021586976) (lf 101164465807372) (lf 175926021586976) (lf 175926021586976)) (node (lf 128108407095464) (lf 936849886958714892) (lf 128108407095464) (lf 128108407095464)) (node (lf 3490127) (lf 8560081975002093977638) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1155205) (lf 1105948) (lf 17181376606) (lf 1155205)) (node (lf 15637815465) (lf 9298086853637220974644) (lf 15637815465) (lf 15637815465)) (node (lf 12249124496039062568972) (lf 140752723329050) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056439) (lf 7674539170375017906196) (lf 2056439) (lf 2056439))) (node (node (lf 43433863553039) (lf 16912449541) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715651726) (lf 8486466156383682871372) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308436063486623812) (lf 124808529903696) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141304358887615) (lf 1153018271696814102) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 810731505810817156) (lf 1135032458745249820) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911211163) (lf 1135024762163773526) (lf 105015911211163) (lf 105015911211163)) (node (lf 843875) (lf 140753059471464) (lf 843875) (lf 843875)) (node (lf 3227943) (lf 8560081971703559094304) (lf 3227943) (lf 3227943))) (node (node (lf 105014032031895) (lf 15436333158) (lf 105014032031895) (lf 105014032031895)) (node (lf 97926681115943860034904068) (lf 1022401787338113038) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1958115) (lf 8560172032700990390284) (lf 1958115) (lf 1958115)) (node (lf 3359067) (lf 140752253665318) (lf 3359067) (lf 3359067)))) (node (node (node (lf 204817) (lf 837765197128482862) (lf 1153029269497610302) (lf 204817)) (node (lf 12550758563) (lf 1135006070466101300) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 124805307940896) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852433461) (lf 990883187419037716) (lf 7852433461) (lf 7852433461))) (node (node (lf 1187857) (lf 95663149137948) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 9372081008709192351820) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415255) (lf 1022435875286089788) (lf 135804250415255) (lf 135804250415255)) (node (lf 3482023) (lf 1153049058022850582) (lf 3482023) (lf 3482023))) (node (node (lf 2214797335) (lf 1035923582410866734) (lf 2214797335) (lf 2214797335)) (node (lf 68723570810909) (lf 1144039658134208602) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003074085041039229092) (lf 7969660049559096819724) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424567) (lf 8560136014899087638560) (lf 3424567) (lf 3424567))) (node (node (lf 2617548835) (lf 102266258800686) (lf 2617548835) (lf 2617548835)) (node (lf 118211393167559) (lf 1022408384810631188) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980484325) (lf 1153006176531857422) (lf 16980484325) (lf 16980484325)) (node (lf 3424615) (lf 846773493277622320) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1384593) (lf 1135009369605242938) (lf 8560262135479863541828) (lf 1384593)) (node (lf 846773498378748044) (lf 927843785336537146) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 131405666967695) (lf 1022413883576811558) (lf 131405666967695) (lf 131405666967695)) (node (lf 1024123) (lf 8560136008302017871892) (lf 1024123) (lf 1024123))) (node (node (lf 11879456909) (lf 12482723868) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447573) (lf 1144027563506221134) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311374549144) (lf 1044959920871243838) (lf 119311374549144) (lf 119311374549144)) (node (lf 3211535) (lf 936849887898239002) (lf 3211535) (lf 3211535))) (node (node (lf 32437539397651) (lf 1135009371282964538) (lf 32437539397651) (lf 32437539397651)) (node (lf 8523341871) (lf 1135033558256975974) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394278) (lf 990879888347234316) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195205) (lf 140752253616160) (lf 3195205) (lf 3195205))) (node (node (lf 12148056227) (lf 11677630510) (lf 12148056227) (lf 12148056227)) (node (lf 5436416069) (lf 1022401787874983958) (lf 5436416069) (lf 5436416069)) (node (lf 7449731119) (lf 1153018271159943182) (lf 7449731119) (lf 7449731119)) (node (lf 3539315) (lf 140752253747248) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 972880885953790012) (lf 548869)) (node (lf 1368103) (lf 117659421818926) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 846759199962005526) (lf 7047159881) (lf 7047159881)) (node (lf 17114718383) (lf 120958628249614) (lf 17114718383) (lf 17114718383))) (node (node (lf 7379454317793767374980) (lf 113258623828046) (lf 1153049061109858372) (lf 7379454317793767374980)) (node (lf 1062952877964951692) (lf 12482936890) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 8781587041621250719886) (lf 1022425978204897318) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2089211) (lf 7305793440084505690132) (lf 2089211) (lf 2089211))) (node (node (lf 7674638256168252850316) (lf 112156226453532) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 6936804533563976614036) (lf 1135020364117442638) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696388194831515674) (lf 1022435875822960708) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195157) (lf 990895282449776666) (lf 3195157) (lf 3195157))) (node (node (lf 102815008776339) (lf 13691502668) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015844126878) (lf 17046683760) (lf 105015844126878) (lf 105015844126878)) (node (lf 57731273498665) (lf 990882087370522636) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162439) (lf 6936768495413189017636) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 98964972404764) (lf 108863999950918) (lf 1204363)) (node (lf 3288670245) (lf 102266661453876) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 846761398985261082) (lf 13893214411) (lf 13893214411)) (node (lf 974931) (lf 1153035863346249742) (lf 974931) (lf 974931))) (node (node (lf 15944059559947) (lf 125353251864666) (lf 1153049061915164752) (lf 15944059559947)) (node (lf 131403519221927) (lf 1144016568390123578) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027432081) (lf 1044959919931719728) (lf 14027432081) (lf 14027432081)) (node (lf 9445872513900345131196) (lf 990876590483390486) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 46731190509587) (lf 138546787287068) (lf 46731190509587) (lf 46731190509587)) (node (lf 1531963) (lf 1144039658134208596) (lf 1531963) (lf 1531963)) (node (lf 17248755921) (lf 124809335472216) (lf 17248755921) (lf 17248755921)) (node (lf 3244321) (lf 8560027928508030550048) (lf 3244321) (lf 3244321))) (node (node (lf 33537319477261) (lf 1026938373388664918) (lf 33537319477261) (lf 33537319477261)) (node (lf 13624713411) (lf 1022424876948422668) (lf 13624713411) (lf 13624713411)) (node (lf 909411) (lf 7010609501709550452748) (lf 909411) (lf 909411)) (node (lf 3342673) (lf 120958628446246) (lf 3342673) (lf 3342673)))) (node (node (node (lf 188423) (lf 10604306522) (lf 936852082894962748) (lf 188423)) (node (lf 3959808043) (lf 98963563380788) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301381) (lf 101165807984672) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056403) (lf 6936696429023057936404) (lf 2056403) (lf 2056403))) (node (node (lf 113810124972175) (lf 98966650126364) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583703081) (lf 1144026463994593356) (lf 7583703081) (lf 7583703081)) (node (lf 52232775720983) (lf 17181376611) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153061709118554302) (lf 101165136855062) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 87421443301523) (lf 917532) (lf 87421443301523) (lf 87421443301523)) (node (lf 9224227823600260169882) (lf 126458199326806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859779) (lf 7674485122781442850828) (lf 1859779) (lf 1859779)) (node (lf 3440943) (lf 972878685319921696) (lf 3440943) (lf 3440943))) (node (node (lf 855771900802187406) (lf 17046945918) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1026932878448541828) (lf 846754801915494414) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859755) (lf 1044956069225103372) (lf 1859755) (lf 1859755)) (node (lf 3539291) (lf 972878686393663536) (lf 3539291) (lf 3539291)))) (node (node (node (lf 598057) (lf 1026916381478387758) (lf 1044956072580546622) (lf 598057)) (node (lf 11476967565) (lf 9298194940028278063156) (lf 11476967565) (lf 11476967565)) (node (lf 44535523106831) (lf 124806919127076) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023543) (lf 846777894948012052) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 98961684070428) (lf 2214731789) (lf 2214731789)) (node (lf 837768498751226002) (lf 1144027563506171982) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108004270019068054) (lf 124807186989116) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211529) (lf 990879889286758426) (lf 3211529) (lf 3211529))) (node (node (lf 10268893333) (lf 918833290633904180) (lf 10268893333) (lf 10268893333)) (node (lf 138551150198964) (lf 138546787516506) (lf 138551150198964) (lf 138551150198964)) (node (lf 57731273252903) (lf 990874390789013516) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 1153025968949411872) (lf 3440955) (lf 3440955))) (node (node (lf 12013854883) (lf 927837186387722286) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 1022420479438716948) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941709) (lf 7674566188674247294990) (lf 1941709) (lf 1941709)) (node (lf 3457387) (lf 990899681972748336) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286731) (lf 3473789) (lf 140750106329148) (lf 286731)) (node (lf 96218610196643) (lf 11677679662) (lf 96218610196643) (lf 96218610196643)) (node (lf 15638012103) (lf 1022431474689376278) (lf 15638012103) (lf 15638012103)) (node (lf 62129722695761) (lf 990895281644470286) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1812062219) (lf 113258758275150) (lf 1153035867104346182) (lf 1812062219)) (node (lf 34637904994319) (lf 117660227125306) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 124805710594086) (lf 1712209) (lf 1712209)) (node (lf 14020088513050675347516) (lf 882786897133862932) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1812127763) (lf 1144026463994478620) (lf 1812127763) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 9372081009808703979598) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232909938767) (lf 140752723673156) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162391) (lf 990899680496353306) (lf 3162391) (lf 3162391))) (node (node (lf 102265185853586) (lf 113260301598798) (lf 102265185853586) (lf 102265185853586)) (node (lf 4228358177) (lf 1022398488668962828) (lf 4228358177) (lf 4228358177)) (node (lf 62129454227497) (lf 6936768482219049484300) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293511) (lf 140749837729828) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 117656804573212) (lf 120960776077400) (lf 1597587)) (node (lf 11879653543) (lf 112162266251316) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 1022425977399590938) (lf 13893197963) (lf 13893197963)) (node (lf 679987) (lf 140747018584078) (lf 679987) (lf 679987))) (node (node (lf 9887797105876965343236) (lf 1035953267547095140) (lf 140751984640088) (lf 9887797105876965343236)) (node (lf 105015105904783) (lf 113263388508236) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107619411) (lf 140754334122032) (lf 6107619411) (lf 6107619411)) (node (lf 14093884496544902529118) (lf 7674566193072293806102) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 83417800140907063963435012) (lf 1135024762163740700) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124558541550600218) (lf 139646433362004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140752254075088) (lf 15235514462) (lf 140752254075088) (lf 140752254075088)) (node (lf 3195173) (lf 8560036935707285307424) (lf 3195173) (lf 3195173))) (node (node (lf 88521357615255) (lf 125354929586266) (lf 88521357615255) (lf 88521357615255)) (node (lf 8338874188302428700867) (lf 124809334849548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811051) (lf 8560136003903971360780) (lf 811051) (lf 811051)) (node (lf 3490133) (lf 1153024869840420902) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1237127) (lf 1294469) (lf 1044956072446328892) (lf 1237127)) (node (lf 1433771) (lf 963869283820683316) (lf 1433771) (lf 1433771)) (node (lf 130306155323533) (lf 1022421579755667488) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224480056518695862450) (lf 990879888884105236) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 113811198697611) (lf 10603888668) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879702673) (lf 1035940071998275660) (lf 11879702673) (lf 11879702673)) (node (lf 65427317907479) (lf 882808887701962812) (lf 65427317907479) (lf 65427317907479)) (node (lf 3162371) (lf 1153024868766679062) (lf 3162371) (lf 3162371))) (node (node (lf 711652314142883974) (lf 1144052852273938460) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8389107771) (lf 1135024762163953750) (lf 8389107771) (lf 8389107771)) (node (lf 107598678076773038304280644) (lf 5903624713299868942348) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 140749837697056) (lf 3309873) (lf 3309873))) (node (node (lf 2214830105) (lf 98967723868206) (lf 2214830105) (lf 2214830105)) (node (lf 56630687948871) (lf 124809334865934) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 990873291411587086) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 140749837828144) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1384583) (lf 98964972716084) (lf 7674737355146901635140) (lf 1384583)) (node (lf 12685025421) (lf 138550545711156) (lf 12685025421) (lf 12685025421)) (node (lf 100949364644900102929465414) (lf 1022424878559035428) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986798679) (lf 1044936278552674324) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436088337) (lf 12080021532) (lf 5436088337) (lf 5436088337)) (node (lf 11363716799950764785684) (lf 963883577471844430) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1777753) (lf 140752723607612) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 990883187821690906) (lf 3326217) (lf 3326217))) (node (node (lf 10805780629) (lf 12080889908) (lf 10805780629) (lf 10805780629)) (node (lf 8523341883) (lf 1144052852273938522) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777095) (lf 8559982881516640485388) (lf 131407277777095) (lf 131407277777095)) (node (lf 3350935) (lf 7674737335355692335136) (lf 3350935) (lf 3350935))) (node (node (lf 55528894308389) (lf 113261375242286) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489772093574) (lf 1022435872601735188) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584211023) (lf 7305658328797149446158) (lf 7584211023) (lf 7584211023)) (node (lf 3408241) (lf 990906279042613296) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 1044939579503476798) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 125356003328046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564335817) (lf 1044959918186889238) (lf 14564335817) (lf 14564335817)) (node (lf 111225344864161882050265136) (lf 1153025967741452302) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13624254603) (lf 8926396500) (lf 140750776680518) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 12482986042) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396576851988690042896) (lf 846773493613166640) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141304224719069) (lf 936830092662407188) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161191059) (lf 113257214492700) (lf 14161191059) (lf 14161191059)) (node (lf 1396180759832051734) (lf 14362001492) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 1576312102422495310) (lf 124807858077766) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3293463) (lf 1153035864151556122) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236565) (lf 117658348077140) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926021685296) (lf 1022407284762116108) (lf 175926021685296) (lf 175926021685296)) (node (lf 1049465172316979368) (lf 1153018271025725452) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490125) (lf 828759099599880230) (lf 3490125) (lf 3490125)))) (node (node (node (lf 172037) (lf 229381) (lf 14765457502) (lf 172037)) (node (lf 12416524453) (lf 927840485325258804) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386436) (lf 138003474497562) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2007267) (lf 5903651739295679725588) (lf 2007267) (lf 2007267))) (node (node (lf 13758505101) (lf 15435874309) (lf 140753058463838) (lf 13758505101)) (node (lf 7010555477762724118670) (lf 13690896460) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 124807321944126) (lf 14430134419) (lf 14430134419)) (node (lf 115457101795695841518534718) (lf 990883187553255446) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99516071190675) (lf 138546787336220) (lf 99516071190675) (lf 99516071190675)) (node (lf 105016045559963) (lf 1026938369496268886) (lf 105016045559963) (lf 105016045559963)) (node (lf 140751985574048) (lf 17181925596) (lf 140751985574048) (lf 140751985574048)) (node (lf 3326245) (lf 7674638256163890004000) (lf 3326245) (lf 3326245))) (node (node (lf 105014166282391) (lf 1035953269224816740) (lf 105014166282391) (lf 105014166282391)) (node (lf 97926090784102505085681668) (lf 140752723214348) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941731) (lf 855760901323079692) (lf 1941731) (lf 1941731)) (node (lf 3227993) (lf 891803991993270310) (lf 3227993) (lf 3227993)))) (node (node (node (lf 204807) (lf 139648581017726) (lf 1153049060572987452) (lf 204807)) (node (lf 11745452195) (lf 1035926877187555380) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132676) (lf 1022435873407041568) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389566517) (lf 828752501322055700) (lf 8389566517) (lf 8389566517))) (node (node (lf 7600842263877932630150) (lf 1294364) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959857203) (lf 1135019264605814860) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 936852083230507068) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293443) (lf 8560181045397803286550) (lf 3293443) (lf 3293443))) (node (node (lf 963857191810515078) (lf 95668115505198) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074909) (lf 9372081014206750490710) (lf 4094074909) (lf 4094074909)) (node (lf 128108474179749) (lf 7010429357724455305228) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522869) (lf 7674692299359418548256) (lf 3522869) (lf 3522869))) (node (node (lf 10805829777) (lf 7896044228741662457902) (lf 10805829777) (lf 10805829777)) (node (lf 98531217821735768226848774) (lf 1022401787740766228) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8389501029) (lf 7305586271203111387150) (lf 8389501029) (lf 8389501029)) (node (lf 3457381) (lf 7674692308155511570480) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1384581) (lf 102263507779642) (lf 7969930296323065118788) (lf 1384581)) (node (lf 15906349221) (lf 112162668904506) (lf 15906349221) (lf 15906349221)) (node (lf 114912858300559) (lf 124805576376356) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114783959) (lf 7674692292762348781588) (lf 17114783959) (lf 17114783959))) (node (node (lf 11879456911) (lf 927843783054671900) (lf 11879456911) (lf 11879456911)) (node (lf 103915996995749) (lf 113257214591054) (lf 103915996995749) (lf 103915996995749)) (node (lf 1549287205720621080) (lf 1022431477373730878) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3260685) (lf 1153018271965249562) (lf 3260685) (lf 3260685))) (node (node (lf 14563942553) (lf 102265185271866) (lf 14563942553) (lf 14563942553)) (node (lf 4228341807) (lf 139653278580836) (lf 4228341807) (lf 4228341807)) (node (lf 131407143297191) (lf 6936696424625011425292) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522881) (lf 1153035864554209312) (lf 3522881) (lf 3522881))) (node (node (lf 10773348927598900822020) (lf 95663552102446) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436416071) (lf 1044959918052671508) (lf 5436416071) (lf 5436416071)) (node (lf 7449927727) (lf 6936768483318561112078) (lf 7449927727) (lf 7449927727)) (node (lf 3359091) (lf 1153040263674527792) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 140750643200068) (lf 1597573)) (node (lf 1384489) (lf 138550143057966) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1022408385213284378) (lf 1663051) (lf 1663051)) (node (lf 958563) (lf 7969885230639977381902) (lf 958563) (lf 958563))) (node (node (lf 11476885643) (lf 139646903238740) (lf 120960238469200) (lf 11476885643)) (node (lf 105015240155307) (lf 9298185936127558189114) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027448525) (lf 936845486160740400) (lf 14027448525) (lf 14027448525)) (node (lf 141304224522429) (lf 1044956069761974292) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12013756563) (lf 6040485916) (lf 12013756563) (lf 12013756563)) (node (lf 12416614552) (lf 737364) (lf 12416614552) (lf 12416614552)) (node (lf 14832836769) (lf 124809335406672) (lf 14832836769) (lf 14832836769)) (node (lf 3375389) (lf 140752253567002) (lf 3375389) (lf 3375389))) (node (node (lf 33537051025429) (lf 1294420) (lf 33537051025429) (lf 33537051025429)) (node (lf 175925887369248) (lf 124806918930444) (lf 175925887369248) (lf 175925887369248)) (node (lf 909421) (lf 972878683977744396) (lf 909421) (lf 909421)) (node (lf 3178833) (lf 1153018272770555942) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1220741) (lf 95668115193861) (lf 140753059119208) (lf 1220741)) (node (lf 15637881001) (lf 9371873829932193398836) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301387) (lf 140754333941786) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023651) (lf 990876590349172756) (lf 2023651) (lf 2023651))) (node (node (lf 9961448974183116652550) (lf 16912523388) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715618958) (lf 117661435084876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308436063486623764) (lf 124809066774616) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 140204310388927) (lf 891813891356016662) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 98966046916740) (lf 1144039658134208540) (lf 98966046916740) (lf 98966046916740)) (node (lf 9224227824150620029098) (lf 1144031961552732246) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 811075) (lf 5903597691702104670220) (lf 811075) (lf 811075)) (node (lf 3260711) (lf 1153018272367902752) (lf 3260711) (lf 3260711))) (node (node (lf 105014032031887) (lf 1294448) (lf 105014032031887) (lf 105014032031887)) (node (lf 125907840311491) (lf 1022405085873045518) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056431) (lf 990906276626694156) (lf 2056431) (lf 2056431)) (node (lf 3391835) (lf 846777896827060272) (lf 3391835) (lf 3391835)))) (node (node (node (lf 335889) (lf 918829990421299246) (lf 990906279982137406) (lf 335889)) (node (lf 12550758539) (lf 1144013269855060020) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 1044959918857977888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980549861) (lf 828759098391920660) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140973581) (lf 11677319196) (lf 1140973581) (lf 1140973581)) (node (lf 12148170915) (lf 963883575726997582) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 120958896332860) (lf 118211661586583) (lf 118211661586583)) (node (lf 3514795) (lf 6493974574551758274586) (lf 3514795) (lf 3514795))) (node (node (lf 5972893719) (lf 95668115734574) (lf 5972893719) (lf 5972893719)) (node (lf 12685107381) (lf 126451354222682) (lf 12685107381) (lf 12685107381)) (node (lf 8707908163813707907236) (lf 990873291277369356) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3473719) (lf 1153024869437767712) (lf 3473719) (lf 3473719))) (node (node (lf 2885984291) (lf 918829987132964910) (lf 2885984291) (lf 2885984291)) (node (lf 127008023060679) (lf 1022413882368851988) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676941) (lf 6125039686479826386958) (lf 15906676941) (lf 15906676941)) (node (lf 3457383) (lf 8560136023695180660784) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1646737) (lf 1026932874152804428) (lf 120959433162820) (lf 1646737)) (node (lf 1062952877965000868) (lf 113262180548666) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 113813078204559) (lf 124806919143462) (lf 113813078204559) (lf 113813078204559)) (node (lf 1040507) (lf 1153024868632461332) (lf 1040507) (lf 1040507))) (node (node (lf 14026940557) (lf 1135009369000722460) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 125358150811726) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232909840411) (lf 140752723623998) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 120958628347930) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 1144016570537721914) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911243935) (lf 138553901154406) (lf 105015911243935) (lf 105015911243935)) (node (lf 9076843046387410583718) (lf 720652912501719052) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227973) (lf 1153049058693939232) (lf 3227973) (lf 3227973))) (node (node (lf 15369281699) (lf 1135002771931168814) (lf 15369281699) (lf 15369281699)) (node (lf 5973286981) (lf 1022405086409916438) (lf 5973286981) (lf 5973286981)) (node (lf 17114718439) (lf 846777894545358862) (lf 17114718439) (lf 17114718439)) (node (lf 3252619) (lf 140749300285488) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 120958897029180) (lf 90119)) (node (lf 3154452519) (lf 9298122879135705120814) (lf 3154452519) (lf 3154452519)) (node (lf 13490512069) (lf 1022420479572934678) (lf 13490512069) (lf 13490512069)) (node (lf 16040714415) (lf 101164599984142) (lf 16040714415) (lf 16040714415))) (node (node (lf 1138699) (lf 963883575726948357) (lf 7969930297422576746566) (lf 1138699)) (node (lf 1433647) (lf 1144016568389894202) (lf 1433647) (lf 1433647)) (node (lf 1071971074416656526) (lf 1022431475763118118) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2056379) (lf 7674728321559367811092) (lf 2056379) (lf 2056379))) (node (node (lf 1204243) (lf 112157702848540) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 1144027563506401358) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 104576584825607806998102042) (lf 124809335308356) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227925) (lf 1153024869035114522) (lf 3227925) (lf 3227925))) (node (node (lf 102815008776331) (lf 1144026466142371916) (lf 102815008776331) (lf 102815008776331)) (node (lf 139650796044462) (lf 139654889193596) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454243913) (lf 828753600296828940) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211591) (lf 882806693040783396) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 98965106622492) (lf 120960239206480) (lf 1335435)) (node (lf 7046766629) (lf 9297996781644673400884) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 1022420479841370138) (lf 13758980291) (lf 13758980291)) (node (lf 974899) (lf 972855591146553358) (lf 974899) (lf 974899))) (node (node (lf 42333143932939) (lf 737285) (lf 120960775340120) (lf 42333143932939)) (node (lf 105015240155279) (lf 138550948364346) (lf 105015240155279) (lf 105015240155279)) (node (lf 941365585509941392) (lf 140749300326448) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9445872513899808129212) (lf 1153006177068728342) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 29139004497941) (lf 139646433132572) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638710399003) (lf 15435874388) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564335777) (lf 124809066037336) (lf 14564335777) (lf 14564335777)) (node (lf 3277089) (lf 6494001599448057430048) (lf 3277089) (lf 3277089))) (node (node (lf 33537050976269) (lf 117658348290134) (lf 33537050976269) (lf 33537050976269)) (node (lf 13624729795) (lf 1022425976460066828) (lf 13624729795) (lf 13624729795)) (node (lf 909387) (lf 7674692288364302270476) (lf 909387) (lf 909387)) (node (lf 3375445) (lf 1044936279760633894) (lf 3375445) (lf 3375445)))) (node (node (node (lf 319495) (lf 126454441500774) (lf 1153035866433257532) (lf 319495)) (node (lf 3154468875) (lf 12080283700) (lf 3154468875) (lf 3154468875)) (node (lf 114912724033677) (lf 124806919094304) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 7010483405318030360596) (lf 1859795) (lf 1859795))) (node (node (lf 113811198713999) (lf 102265185058844) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703057) (lf 1026932872743518284) (lf 7583703057) (lf 7583703057)) (node (lf 48934106488855) (lf 17181728952) (lf 48934106488855) (lf 48934106488855)) (node (lf 1148555360443678910) (lf 1044936278686892054) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 118207768879251) (lf 138546787516444) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548349) (lf 9298194958719975735382) (lf 1548349) (lf 1548349)) (node (lf 1859747) (lf 990869992742436876) (lf 1859747) (lf 1859747)) (node (lf 3457327) (lf 120958628397088) (lf 3457327) (lf 3457327))) (node (node (lf 855771900802154638) (lf 1144052854421438588) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1026932878649892996) (lf 1022424877082640398) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2056395) (lf 140752253452300) (lf 2056395) (lf 2056395)) (node (lf 3162463) (lf 120958628528176) (lf 3162463) (lf 3162463)))) (node (node (node (lf 79791760605869320014184452) (lf 95666572230702) (lf 140752253861950) (lf 79791760605869320014184452)) (node (lf 12684976269) (lf 12080513076) (lf 12684976269) (lf 12684976269)) (node (lf 52232238784527) (lf 846766896543399972) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523800679) (lf 855785094202769428) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473613) (lf 1026919677798285340) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 963883575995449422) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 1044938474623098940) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227913) (lf 8560009910810986151962) (lf 3227913) (lf 3227913))) (node (node (lf 10805780631) (lf 98966650388532) (lf 10805780631) (lf 10805780631)) (node (lf 1564735) (lf 139646433362010) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798918) (lf 5903651734897633214476) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473723) (lf 7674728328156437577760) (lf 3473723) (lf 3473723))) (node (node (lf 12013887651) (lf 7896134300734210031662) (lf 12013887651) (lf 12013887651)) (node (lf 7896134315035445444742) (lf 1022424877485293588) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 990879888481452046) (lf 1957999) (lf 1957999)) (node (lf 3539307) (lf 1153029268558086192) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548875) (lf 3506557) (lf 936853188446388286) (lf 548875)) (node (lf 127005338443943) (lf 1135002771931217966) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399365) (lf 1022435872735952918) (lf 14027399365) (lf 14027399365)) (node (lf 62129454063665) (lf 1153024868229808142) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9597722763) (lf 13825531982) (lf 972886377472131142) (lf 9597722763)) (node (lf 34637770743823) (lf 9298122885732774887482) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843434573) (lf 1044959919260631078) (lf 62127843434573) (lf 62127843434573)) (node (lf 1711436586065756220) (lf 1153029266679037972) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10134659219) (lf 113255335444508) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 117653784674388) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825364451415) (lf 1022431477910601798) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211543) (lf 990900780007997466) (lf 3211543) (lf 3211543))) (node (node (lf 102265185853578) (lf 113260301779022) (lf 102265185853578) (lf 102265185853578)) (node (lf 4228259873) (lf 1022399588180606988) (lf 4228259873) (lf 4228259873)) (node (lf 128108608659625) (lf 7231916387398939181068) (lf 128108608659625) (lf 128108608659625)) (node (lf 3342663) (lf 1153024869706203172) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 8926216220) (lf 118759604600920) (lf 1597603)) (node (lf 12416524455) (lf 9371864822732938641460) (lf 12416524455) (lf 12416524455)) (node (lf 927853687049044106) (lf 1022431474957811738) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 111830139851395718072385586) (lf 828744804740546580) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9887797112474236461060) (lf 15301640197) (lf 127558113624158) (lf 9887797112474236461060)) (node (lf 105015105872015) (lf 9298086866831360507980) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107586627) (lf 103366441852988) (lf 6107586627) (lf 6107586627)) (node (lf 14093884496544902529086) (lf 990879889018322966) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 83418980732527781374738436) (lf 1144031961552699420) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178115550791936065562) (lf 16912449620) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 120960776274080) (lf 127558584336488) (lf 120960776274080) (lf 120960776274080)) (node (lf 3227941) (lf 828759099197227040) (lf 3227941) (lf 3227941))) (node (node (lf 88521357615247) (lf 10604118106) (lf 88521357615247) (lf 88521357615247)) (node (lf 1613893) (lf 138003474382860) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 1153024868095590412) (lf 614443) (lf 614443)) (node (lf 3424599) (lf 990896382766727206) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1368199) (lf 1294471) (lf 140752253845564) (lf 1368199)) (node (lf 1400995) (lf 117659824472116) (lf 1400995) (lf 1400995)) (node (lf 121509793800333) (lf 1022424878290599968) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007157) (lf 720657310548230164) (lf 2007157) (lf 2007157))) (node (node (lf 113811198828687) (lf 117658348077084) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318457376912) (lf 126457528238156) (lf 97318457376912) (lf 97318457376912)) (node (lf 103367511432038939215151174) (lf 1022424880169648188) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195139) (lf 990896381692985366) (lf 3195139) (lf 3195139))) (node (node (lf 7895918115861830975622) (lf 810743601041932334) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33539064504349) (lf 1144031961552912470) (lf 33539064504349) (lf 33539064504349)) (node (lf 107598678076771388835266596) (lf 6051198665889813790732) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375413) (lf 7010609512704666730528) (lf 3375413) (lf 3375413))) (node (node (lf 2214830097) (lf 9297969756748374245422) (lf 2214830097) (lf 2214830097)) (node (lf 98530627489893313900199942) (lf 124804099981326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194661) (lf 666610816484802574) (lf 7584194661) (lf 7584194661)) (node (lf 3342687) (lf 7010609521500759752752) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1646727) (lf 12080021509) (lf 891820484667686980) (lf 1646727)) (node (lf 15906349233) (lf 139650057355316) (lf 15906349233) (lf 15906349233)) (node (lf 100949364644900102929465358) (lf 1022425978070679588) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974951) (lf 140749837598740) (lf 974951) (lf 974951))) (node (node (lf 5436219409) (lf 1135006070465789980) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447603) (lf 117661569302606) (lf 103916265447603) (lf 103916265447603)) (node (lf 12691760790363645214744) (lf 140750105829436) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178765) (lf 828759098794573850) (lf 3178765) (lf 3178765))) (node (node (lf 12416393365) (lf 1135006072748081204) (lf 12416393365) (lf 12416393365)) (node (lf 516143) (lf 126459138850916) (lf 516143) (lf 516143)) (node (lf 135805324288199) (lf 1153006176397639692) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375425) (lf 8560181050895361425440) (lf 3375425) (lf 3375425))) (node (node (lf 10773132748219717271556) (lf 9298086850338686091310) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8486466157489704943750) (lf 124809334915092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 990883187016384526) (lf 7584210991) (lf 7584210991)) (node (lf 3441009) (lf 8560226095687728234544) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 140750240546878) (lf 1138821)) (node (lf 1035920284480454790) (lf 1035923579323858990) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638077641) (lf 140752723296278) (lf 15638077641) (lf 15638077641)) (node (lf 13577312605488510795824) (lf 7305793436785970806798) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403045515) (lf 688133) (lf 1153049061244076102) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 1135009369000984634) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901283135817486237712) (lf 1022420481317765168) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141304224719037) (lf 1153035863748902932) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10403111059) (lf 13825064988) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544167936022) (lf 1144031961552699476) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1576329145188270158) (lf 1044959921408114758) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3326231) (lf 990910675612794906) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236557) (lf 10603937876) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926021685280) (lf 1022408384273760268) (lf 175926021685280) (lf 175926021685280)) (node (lf 1049465172316979368) (lf 846777894411141132) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3440975) (lf 6936768496512700645414) (lf 3440975) (lf 3440975)))) (node (node (node (lf 303109) (lf 1089564) (lf 127558114279528) (lf 303109)) (node (lf 15637749925) (lf 927840486801653812) (lf 15637749925) (lf 15637749925)) (node (lf 100344827885064449117683724) (lf 124804905287706) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2007251) (lf 828747003763834900) (lf 2007251) (lf 2007251))) (node (node (lf 918813498284261508) (lf 1135033558861054054) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651750) (lf 1135019264605585484) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 117661905731730) (lf 124807724597316) (lf 117661905731730) (lf 117661905731730)) (node (lf 141304358953199) (lf 828759098526138390) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 810731505810817156) (lf 139646433181724) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916399648923) (lf 117655261102166) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153042465383121056) (lf 127558583386206) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3162407) (lf 990888685782564896) (lf 3162407) (lf 3162407))) (node (node (lf 105014166282383) (lf 15302115428) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681079912863791333380) (lf 1022398488803180558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941707) (lf 1153025967607234572) (lf 1941707) (lf 1941707)) (node (lf 3277145) (lf 8560181054193896308774) (lf 3277145) (lf 3277145)))) (node (node (node (lf 204805) (lf 139648581034110) (lf 990899682912272446) (lf 204805)) (node (lf 12550791339) (lf 98963563429940) (lf 12550791339) (lf 12550791339)) (node (lf 8117504253868195217548) (lf 124809335013408) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852564565) (lf 7231862348601457147924) (lf 7852564565) (lf 7852564565))) (node (node (lf 7600842271574581174406) (lf 138549069316124) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 483379) (lf 138552156323916) (lf 483379) (lf 483379)) (node (lf 135804250415303) (lf 1022431477239513148) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326211) (lf 1153035863883120662) (lf 3326211) (lf 3326211))) (node (node (lf 1253401) (lf 963865988372807726) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 1035953265466703962) (lf 8389107765) (lf 8389107765)) (node (lf 134705543946405) (lf 7231790286609372577804) (lf 134705543946405) (lf 134705543946405)) (node (lf 3359031) (lf 990895282852429856) (lf 3359031) (lf 3359031))) (node (node (lf 88521290481808) (lf 837765194242801710) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217821735768159698950) (lf 1022405086275698708) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693645) (lf 1153003977508569102) (lf 7315693645) (lf 7315693645)) (node (lf 3506533) (lf 7969840213335401267248) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1646725) (lf 12482723845) (lf 936856480941473860) (lf 1646725)) (node (lf 15906152589) (lf 7896134307331279798330) (lf 15906152589) (lf 15906152589)) (node (lf 131405666967751) (lf 1044959919126413348) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577781975) (lf 990895282047123476) (lf 16577781975) (lf 16577781975))) (node (node (lf 14026940559) (lf 102260219002908) (lf 14026940559) (lf 14026940559)) (node (lf 103915996995733) (lf 13825163342) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564384969) (lf 124809335259198) (lf 14564384969) (lf 14564384969)) (node (lf 3326221) (lf 846777895350665242) (lf 3326221) (lf 3326221))) (node (node (lf 14564139161) (lf 963872585442574394) (lf 14564139161) (lf 14564139161)) (node (lf 8523341883) (lf 9372081021903331885156) (lf 8523341883) (lf 8523341883)) (node (lf 135805189808295) (lf 7010483400919983849484) (lf 135805189808295) (lf 135805189808295)) (node (lf 3547567) (lf 120957017243680) (lf 3547567) (lf 3547567))) (node (node (lf 11342749859) (lf 1035923578652622894) (lf 11342749859) (lf 11342749859)) (node (lf 5973286983) (lf 140752723279892) (lf 5973286983) (lf 5973286983)) (node (lf 8523735119) (lf 7674638246268285353998) (lf 8523735119) (lf 8523735119)) (node (lf 3391859) (lf 120958090985520) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 936857586492899398) (lf 1138823)) (node (lf 2751782949) (lf 139649654702126) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 1022413882771505178) (lf 5302231115) (lf 5302231115)) (node (lf 958547) (lf 990900779202691086) (lf 958547) (lf 958547))) (node (node (lf 13624369291) (lf 1035945571099918422) (lf 1044956073788506192) (lf 13624369291)) (node (lf 97318524510351) (lf 126456320278586) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448521) (lf 1022431476434206768) (lf 14027448521) (lf 14027448521)) (node (lf 139104664395965) (lf 140752253517844) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14161240211) (lf 125351037141020) (lf 14161240211) (lf 14161240211)) (node (lf 101716906541208) (lf 138546787336276) (lf 101716906541208) (lf 101716906541208)) (node (lf 17248788689) (lf 124808529166416) (lf 17248788689) (lf 17248788689)) (node (lf 3440925) (lf 1153049058291286042) (lf 3440925) (lf 3440925))) (node (node (lf 33537051025421) (lf 138549069316180) (lf 33537051025421) (lf 33537051025421)) (node (lf 1597507) (lf 846753702403866636) (lf 1597507) (lf 1597507)) (node (lf 893027) (lf 120958628233228) (lf 893027) (lf 893027)) (node (lf 3211601) (lf 846777896155971622) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1351813) (lf 113260301967438) (lf 1153025970828460092) (lf 1351813)) (node (lf 8560118009301034123428) (lf 963869282075836468) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082829) (lf 1022407286104293408) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 1153006176934510612) (lf 2023635) (lf 2023635))) (node (node (lf 9961593089371192508422) (lf 17046741118) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8781505959233624260750) (lf 9371909871923351961676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308434414017740820) (lf 15235514552) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153061709118619886) (lf 936849887629803542) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 98966248267908) (lf 126451354222620) (lf 98966248267908) (lf 98966248267908)) (node (lf 9224227824150620029082) (lf 8486529212276024311894) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 811043) (lf 6493893502061884063756) (lf 811043) (lf 811043)) (node (lf 3309863) (lf 846777895753318432) (lf 3309863) (lf 3309863))) (node (node (lf 105014031999119) (lf 138549069316208) (lf 105014031999119) (lf 105014031999119)) (node (lf 918844288368394372) (lf 1022408384407977998) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958091) (lf 1153035863212032012) (lf 1958091) (lf 1958091)) (node (lf 3440987) (lf 855785096081817648) (lf 3440987) (lf 3440987)))) (node (node (node (lf 598033) (lf 927837189676056622) (lf 1153035866567475262) (lf 598033)) (node (lf 12685025451) (lf 125356405981236) (lf 12685025451) (lf 12685025451)) (node (lf 8707854109071898083468) (lf 140752723378208) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980549813) (lf 6936768486617095995412) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214731791) (lf 1135002771930857500) (lf 2214731791) (lf 2214731791)) (node (lf 12148170899) (lf 113257214541902) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 124809335242812) (lf 135804116066455) (lf 135804116066455)) (node (lf 3547567) (lf 828750302701420570) (lf 3547567) (lf 3547567))) (node (node (lf 2214797333) (lf 11678236718) (lf 2214797333) (lf 2214797333)) (node (lf 139100906021045) (lf 15435874394) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003056068993060733092) (lf 666609716973174796) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522871) (lf 7674701306558673305632) (lf 3522871) (lf 3522871))) (node (node (lf 11208532131) (lf 7896125293534955274286) (lf 11208532131) (lf 11208532131)) (node (lf 118211393151171) (lf 101165002678292) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941733) (lf 6493974567954688507918) (lf 1941733) (lf 1941733)) (node (lf 3539303) (lf 1153024870511509552) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1384601) (lf 13690830853) (lf 1044956072983199812) (lf 1384601)) (node (lf 1062946280492531852) (lf 9298086856935755857978) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 131405532684431) (lf 846767996055027750) (lf 131405532684431) (lf 131405532684431)) (node (lf 1007707) (lf 7674701299961603538964) (lf 1007707) (lf 1007707))) (node (node (lf 11879587985) (lf 1144016568389681180) (lf 11879587985) (lf 11879587985)) (node (lf 134702591025317) (lf 1035941171509903438) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696389844703002698) (lf 140754334236734) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260687) (lf 140749837647898) (lf 3260687) (lf 3260687))) (node (node (lf 50031738707979) (lf 112160789921868) (lf 50031738707979) (lf 50031738707979)) (node (lf 140200551866543) (lf 139653412798566) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870067985174806694) (lf 8560009903114404757516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260741) (lf 7674593222366639472676) (lf 3260741) (lf 3260741))) (node (node (lf 12148088997) (lf 1144009971320127534) (lf 12148088997) (lf 12148088997)) (node (lf 7047028805) (lf 1022407285433204758) (lf 7047028805) (lf 7047028805)) (node (lf 16040911055) (lf 855785093800116238) (lf 16040911055) (lf 16040911055)) (node (lf 3449251) (lf 855787295641944124) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p35817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ba2905c4ad0a1e14023ccc7f30f31482628786ac9aeb35a46ba819b1dc135a60ca81a11ad1481e40892058dbe0e52269c4d30c99480e0d79104a40346b48ffc2d3062547f614b91fb8e8e1d9a8fcc21f191d47ae8f58066a3ef0a7c1538344a3eb019c8f580ae8fab43743b746f98fe61f5205fc04310021be405f51f3808602fa373c7fd0dce019a394c7a503a21db439451cb8932472c03351cf80ce473c0f747d38fa61ffc40551f1854208528f7c7b10e1b200438651d98fba1f02404c17323b11fde40487f70c5d46fe0e891bf0e2147b63d9870590061c1227ac3fd09e947ae8ee86e4a3d304240a151018d0a440288fc16b02991bc688f86f0a3cf0fac24551e5862a20643adc7ff0eb5196632c87f98ffe1fe431747b58ffa1ed28f1c72123c3200437c51bf8ffa1c9257ccaf9237e2cea57cc50f0a262be28efc79f23bb200c37851db82ea476607f8084a3af040404251d58de2200c38751d38a1e144457451d180ce07c48e7c72d0dc91ba603386e90f6d472e8e586e6a39b1ed48e5c7fd0f4147261738318a38f012c15f51c58dfa1cbe3fe872ea38703dc04251c1a1720e523e1c1770109063e334850f095a14043e187d10ed2207419685a90d6906360c78025031946fe2888af0a37b42ec32985a10d1546ee196876b0a0d46e611281eea36f0b8c17091668ed71dac3bb87c4a36b1a1433985fd0d8146ce12481ee8f5f1ffc3d751b182060212873c68102fa439a8d7c7770ed546b63ae87dd8fe61f72898c68106ee44c28d5c37122a146a61bb8a248d5f19f435786270651469e86e8804a34b0b0415b51a38d020da489851a18d0e1a9431c833ca26f14ec89b519f81ea034a8cec3cd0acd466e2c18612a33308e41915197884a11528cac41301091c664008718a3271ba40335191846e16628c7c68706fe1b128c6c5730b2d462e37086aca2670d6482947e58fca16c2409c6750d7d201e33d86690d611b6636c88068f7b123c30b46e18cfe204c40b86e10db220143de91330b421a428c4c6870d5218e41288342a30f095c2e551858d0e095c1bf86050d8e19041a25183819e121a8c0c68704ae0dfc302833d0c821b1a3ddc8150f751ace33e86b2a2ff17dc359517d900e20243b84155822e0552274c68707021b1a271c4e90c7e138a8bdc5f90cfa19ac1bd86aea2f310b42158030a2ef19f433385f10d5d15ae29d856aa2eb150c2ff83e50cee15fa8b9c425228d45c6118822b0ab51f8e2a1854704291f8637087e10b611d0e2d882950fc620243a146dd8dba1f0a8b7c5d922db144433e916b0d16201437087bb10261dd28b5c511084617dc33e861b0c3e1ab486d84fea2d320243de51678852109c01851658d5a436e86d87bca2c700b40c55161813e0eac08f8030a2bf0d842f1827ca2bb160c2b4515b8a8a151c01851598cd2144c3565157901a1e4e3f98792a2ab19ac35646a78a1217843535153891a121a8a8c5eb229f19f433586aea29b184c8a5c80710121fb28a4d0b70fd5451e2f2910ca28b17ac8a1c67d0d5d450633e83710d5d44fe7b28e83034236da89ec1e5043544a6067825706fa0aea3b1c25705751b6e2a085df221911a68948812853714ec3b187670db21b6c3a187d90fca0a6c2b584690b6144ee3a287db8ffe1f6a89cc245052944de1e6856aa26b03ec16751338cfe13fc30f868ea2630b5c194512f848a0b5c19846ad8cfa1ab2896c7bb102a1e42895c7bb2253205440247478fe61d1a893c2130c02085a892c04f0426180487841378076447409b46e98fd21ba2891c3a307d10c3e01f822b03be080a182c3050c720c3a890c705223f200c391511d822a044c326405980ba016404580a8a2370b6c19e51198c82192c27051179e5e08a47a55115807a05bc04245758a8615d42e5511386120c1433082370b2d3dae116822b04f93d9e7b38f6b07f63dca888cc5107ea314a7b3c40307fe3d9a887c40708121152886c68704a2172a885c17708324422881c5ff1e5b10942e54f25849a440a000c00f000212e41da4f219e423cb410f8f249e43088c1138f20a213013c1178084a20f044409b4385870a18141c4510582e6075a881c60105713df6028840d01093dd67be860f1ee944063438388a1ff0be418c50fd816e43ee2f2827ca1f30cd40c450f781f2075a87ac32101021662396c8030e5943c611590f0a1e7003400081eea1e3013c0ef8216a1df013c117821700360212876c04f045a0862875c00f000e000403383cf0dc61e164008784a1d3128c04250e7865e18b428250e584a20a0c13e8343012203ec05b50e38d06176c32e86a48d27438c34988050ec31b843b087f5065216b431750e38b3e168c31783290ff21ffc3b250e1821e04f286fc6070915437640a8760a1b71b6440b50d987be00c286bc67d06f217e412286b321920cb286ac68706c2178c35250d385b60c32868c1c3054e07022acc5410ab1433e38887fd0df91dd633e85f708461ab431284fe8dbf1b7c3ba50cd8d22168c19450cb8cfa19ac35850c38656188486150c9902e431e4048762a18b0b5419450c3865a168c34650c18826166285fc67d0f761ef437086d9100a205c345859d0d5942f637c88010f390c76343825106790c6e18e807f063542ee33f84ab09fd42e63b790b7902a204a2c9c6dd103916462c880830b25) (ReplayFast.packedGroup 6 0x4a5e0bc8344a17f42fc27f85a10b4e1a2c23486aca523196c3fc50c38ca6430c85f84ff102e4a4294ac7770f414a4e85b84ff2523169c356528f88d21a32946c3a307cd4a2e34691a706554a263c987aaa49f142492752878bfa19cc2059285883215e2941c5fd0ce615fc2bc82310b354a062ea916ca4ff08c4109527d82de0c6293dc2f302753a8625c8ea0a4f345a427f527786b61a3293ac3b50f06019a939c5db0cba1a8a938c257057d49462ed9250a4df025c068526d822e49ae0b4814ca4d3128429a5267a3d200b41f44595847a1652932c2f90635498e15d82bd04aa085a930c16f0275497e12b833c81b3025c06c525da23a04ea8f3c5d723cd496e24e85090a6549661008306a4af44ac34650c3a2d21b6486152558d9e1bea929c70d0dad494632e8558a49f1784351524d812e034a925c49d084a1202924c231056d491e3028812a48b181436252438a9a12ec3d687d6a4831764345520b8bb2482c895868aa47b180c409520b895a47de21084fea3eb108c27f51f1822e05328f4c4e309c212d40a651e7876615328dec23b0b3146ee30186be8f2f1e5c3d784cea37303d406b44838b7e120a8d9c3a307d5467636686d6a177108485d429b8bf60a6a897c03323e943fe34091baa1fb08d418f50e58d0e439287cc67b0d25433633d90cca1eb012c91e50e7803e479a862c42121cd063e340818ea18719ec8de413782da04da6b4c03b21f9205633d90c2901319b48ce4803847243d23bac5110ee9200634391f68fff068c6b447fd8d0243123fdc04523d11fd602791f08fe708e440447f18cfa482a3f4c03723651f9e01b91b88fcb05a418c47d186ea44ba000c3fd00011f3e11a90fe8f47024487c432d8d020cb22a6c5390a9904b601a812c8acf14ec2b341f5806e07d20f8c03703e107ce01b81f283df00dc0f743b780720eda1dac03907690ee601c83b8815b00cc05640a9806602a2055c033015502be01980ae828701140a14131806a04c205ec0430179030602180c08187010c061420b808e082a099c03502650eee01c83ba825f00d409743d180920f421e9c04907a50f3e02483ce87af01241eb43d580920f52358c67d0d6115a629d85688dd720543754757902a1d5a369c7e90da51dfe3f4877e8e7b1fa439e47318fd21cc237ac7e90de91bfe3f486fe8f171fa43d147898fd21e2a368c7fd0da11df63fe877c8e771ff439d47118ffa1c42383c7fd0e0d1dde3fe87888ebf1ddc3af47558eee1d523d6c7d10f591e563e887948f9b1fcc3f247c78fe61fc23a8c7ff0ea11ea63ff87a88edb1db43e747838eda1e0a3dcc76d0f711e963b687a48f1f1db43c7474d8f9a1d3239fc7cd0e7d1cce3e687328d9f200c367477b90061dea366c8010d991cde40087c68ddb200439b462f8ff618ba375c7f50c5d16c63f385b080cf1bb403346e58dd6019a371c6e500cd1b5e3718066802b1b5c00a46d38da6005236ac6d500291b4636880148d9f1b3c00a523f8766175c32b843b01460a0c0f5854ea2bb17a429d915ca2ff19f48bf43298d020ca2198c68106610cae340832a865f1a04197468b8cf61a2a348c67b0d211ad633e86b48a0719fc28145078cfe141a27fc67f09fd140633f85008a0b19fc282454f8a72153a917c051245d48c60289230a45b012c916521f8a8a487a88fc04d223d467e025919ea31f18148c748138d0a204a89ec04f227944961159124a24f013c89351718a8245c2891c0512245457e128915ea253181c8944155809a0552353c6830d4d45662fb9158a2371a1c88d5107807a441a109c04f042508560278214842f013c10b421b809e086a1f5c05107d50fbe02883ee87d301441f443e780a20f9a1f6c05107d91b0e34286c28d831a1436046c58d0a1b1235fc6850d7d1b1e34286c68433013c10c43458d0e0d1205bc03b016d07a62a381e8875b15141d6413d807a04f209cc03d0271035602580d481b3012c06c457f8a8615fa870c03d21c1053e026814e82a301340a84153809a054a06bc04b01ad034602580d081a7012c069413b807a04ea0a6c04d029904fe01e813e8ab715042ad455f8a82157a2bec5430af915ee2a1857a8af3150c2bc4203807e080a1e0c04107810efe02083be878b01041e243c380820f0a1e3c041078d0cf6343833c867f1a1c19f43418d0e0d021a1c687068515762a0855c8ac315042b046a98d061aa2352c6830d491a8e34186a2a45319ec9144023807e008a3f1c04f0fc51b363668014a47b034404cc0990136172a91dc067025a1c143725239943a0b0c5c143a987d615141d4864ca46f171412e825b0c9a48d625984b5006148ce2e285c30142456a3cdc3ab085e009425b45938cfa17dc23786b50b261e6a918c473245f0e9c1f4522d8136034a915c04b009e0ae2914c67f0cfa2db2913c05109c53ec60db85349c2b38541458fb0a44b3bd40cb8d94a44739bc0ca8efea3cf00a421691e6a44336cc74081a11ec1487e205841107593a560ca81a11ad53a460bb83189b873a6c0d08dc2804701b401182029b9f3a546e784651d21487600f80210315486e29d85f50cde08242b4513ba2760a5290cc6510baa1a3633d868ca42f108c85d52158336306285cd0b9072d484e12291a28d1f19ec34750c5848a4312908ce5303363602907c25f0b9548367298d810336)) (q (ReplayFast.packedGroup 6 0x177c2ac539d82d64e72a36c02d02a151ae0b584d928c54636118918ca8d30e8c1e1546789de0ee4a32c77f0f6d518e20584faa8c315dc10b44df89ba137c326545f808e37c4a2f93531c15517e1178e0aa8bb1c8c382812ca8b708bc10b5459821e05940a8545785c2096c19e527f8afe49fc2bc54558ac208dc2ac54538bca0a0aa28c0f324dd513e026804b03911f5e1d987d6a89b05cc191544b8056080aa24c35f2601511e28386dd103a456285fc669217d202629d8808a88b180c27454438db24f02a20c2d30ce21baaa1fc3e5261650e4275857f223e08c40158212a7b3089c9ec543d82d2054aa1dc079029950e61f2867709c148261b89176a20719a490450ad8bbe0a02841c54322053a868418ea1215950de8d7881f228550d63018480a867450c2d48328a863074c27c8534a4d30754934542f8df21f023ebc54d086a1e563ca87d6a85b17ac1b686ae8fab1f541ca542b82d250a611e8320a32f12748cb542785b6434c183816f027150962e892bca84719041a15421a16e450aa0fc3530d2150762c1854c86a319541a8868ca8370d3434852dd8bbe4b72a0cc6530d15505e0158025028e4d3aa0ad11d27f1504e0a8941182360464326540f811e03c405b938901a25036212860727a5502e1e794098f1e1c02a03c0e301561bcc3bb8465079d501601581b3256d500e25c9401821204c222fc5b30b7e116222bc45f0b6e115a9ffc4530886172a394c0ed0e5212529fec2e104b60d0a9fdc3f3074204bc9e883b4a7f305b409c53f78aca082a9fac5df0ab54fce39281d08e83159410583d50f1e1d02796c3c3077e177479653f1806603a436b53ef8ada11fc1f453ed8ade135c1f553eb81ca00cc02281090dc61c149f153e98b72172422d53e78056009c0c853e582e603cc8ca53e3834204ba9f0c10b032a04ba9efc2fd02754f763c78716a7b712e41d083b4891301e405b4483890612223a6c5fd0d8d1b96372874d05914f66023803703b6474410586ed0e561b5c2c581f0a63f01fc98f53d78c0a0e0c36253d58b6616fc22d53d38bca4be29e8c7830e154f3e2c18b44872f1dbc1cb51d1806e161c2c191d0a79b10642cc53cb82ee0c829e4c70d0ff502fe04680bea78f045c88f53c5821e04e28a6c5d122994f0e1fc86e6a5df020c167517da5de45f49e0c5d10caa0d5c34653bf8b6e172413e53bd8bc6197c35453bb887e11342e553b9888e03f49dbc029016d4ed608e8091066e06429d9c7070df94ec62aa83c2a75f047432653ad821204ba9d5c4a107cd4ea60f18202a74f154c10153a58456084a9d1c5550b354e8623c83eca73f04b400580a8a73b13640a8539b822204e29ccc10b033604ba9cbc091016d4e562a8859aa72702248f980ab2723477437d538f8bbe172c132855aa71b1ccc38a40c1811203029c5c55107854e2604780f101a51abe34093870f9a1d9c40d86aea70f188c3159385a2864324194538381264e0607e80b6a1b348d49a784e1029643629bfc233040545368a6868aa66345e4998537d85a60baa9bdc15b26ce043437e8711028546560209194a6f315541e35377870e033c1c45375896e19329b9c4ad09522c7a9b8ca6f06aa252a9b7c59d22854db63138328a6d7038406f8f34a6d305bc17d8322a6cf02348f9536581da038c6ef5363897223929b0c035007200dc72b535f880234829aec16f06194d6e60684c51a3d4d66040808306414d2e03d934aa6af01ec9aac07906454d4e0b48320a6a329bc32d8b30a69f48d4272534d8c82192c272534b80f20c829a4c245052d4d1e0408320a367101c8d9534583b607ba9a1cbf505d231da99ec251267a43529a0c171027d4cfe1288340a67b18e41a1446988d21a4299dc2e306854ce616082b8a66f11a4347533582ce054a999c7050e1d4cc62ff85caa65f02440c5532d8ea20bb2995c65f06be0b6c35285b906854ca632d932785a64c9609582ec95834c4c5605323844e464a979c5d725e54c8616a834906554c7e03c82cea63b095c1a2531b884210ea98cc12b097d4c5e1aa8a44a62b047c25b80290315477e8ef80aca6271764348530386b24c0a988c117029d0c561698314a61f17041a2530d8bc61a92985c5ff0cee0f942bc53098832166a983c5af06614c161a887fca607194c34753018cbe1a9297fc5a30d194bf61268280a5f7093415d52f9849a172a97bc4ab0a014bd6302837f0d8d4bce1d9854ea5e3080418652ef86ae0e5a976c3370c9949663309258a46f48dc1a152c38d861b1432092c2a537127421285ff25354bae2d584fea5d3160490d52e7811e00c2972c66f16f1285e2fc8a16a5c70d4c970c17d031d49de32a9276a5bf05940a652dd8402156a96dc6770af546b68d68312a5b314ec33787f8a5af0b6c19f425d84ba0d0296ac5810af54b4e1ad86550d1d4b463298b28a59f1bac40252cd8dce1bf2965c5c905014b2616b832aa58f05ac0a952c58eaa18ba961c5c106794b0603e83c0a57f05cc19052bd86b21a4295dc2db06114ae619a818c84eb09d42e552b782ce053295ac7050dc54ace10092b18bbe1582957c5a10d154ab61af86a8a557181c2e552a9866a0e22953c2db0c994a9636e881d0d614a8e40b86d90d154a862ea86510d154a7e128911aa53b07ec13e50c38956430a94dc3e509014a6633985fd0d7d) (q (ReplayFast.packedGroup 6 0x527aa96c1b3281d54ae1d0856507a154a60de926eaa4f022421980aca3bf05ac9884497807603e4042447b87f6038c219808923be125a23ac47508f6172aa92c6030d8d1ff61a4836b0ff9548e1c18212a38319ac1b891c122854ef61b193bc855711f423f85ca853f0a7c15585caaa430fc403e877927b610c405b551f898e050a9d1c41327454c8e01b815d008a1014991551d825e47b68f684eeaa3700a406a551982e204e2a8bc21f03b607caa8ac23d046a156aa89c07900fa13eaa88c1d1224204baa87c3010645543601c83fd2325542e2078445077d352e04680bc8fff1ffc6a581991aa5542632f865d0405541e13e828301f602daa82c4c718291f9611c87e4aa07025c8ad537b81be4deaa80c04b00d253fe15f82cea9fb0da44be4cb198ca32c41748be0a9f7037c5e454f597ae058462a40af886603a405754f38a8652ec1d98ad323f3160c5674a5f8a82297a603cc071a160fec6904c27984e47e463b54f185d24d12a77c16302be2fb2a4fd1930e1204ba9aec0f1011e0342066d4f1293e17142f180cd26ba0a0c1198280a6bb178ca4f80cd00f618d4a7786a8819b178c31a949f0d520334034935d29df14249cb535d80d2008400f85e3293e17143248281243a064419e837d059d03362f1949f019a52cca4d935d29de53d465881a329e553e69e486d6a9df527c066949b26ba53bc65881a5173953de01f803b050553d6324863504d60c1c65894f3198631941749484a9e751e45f054b38b8a19242a085470c6a0a0413e9479296553c69ae80cd293e53c46588199184553c6a4d80cd29df522c66154ed81ca53ae04580a8a9bf32c41c88c92a6ff15042a3937ea9bb03bc0708bc8a9b710441e154b38612080aa56c5410a8a2f4a9e7c5410a862d2c9e78b40a78b05949e2539f87061b1a9b1d4b314c54d7606685e30c6a527c35286a90a46311a066c0cd268f150c2a0823d268e165a8e7c3a1252933ee22580b699b70c6c9ae8320984f089c1118c62980f100c1ff8d0297cb076c8e74bd997b2068c0cc8bd497b32f940ca8c26819b178c31a949f0d4a1aa429180cc95ff03940768ba8947f1c149cf40cd8bc618d4a4f86a90b8a033457f827d050608e451f816f06412f4e22783c4947f19242a085450c6a0c34a64832302ee05a451f844f078128fe31e864709ce150451f8c0717d22fd45e98be717da2f64263854b1681301e32386350c7a139c324830d19f6334c6038ccf19b6131c9a1c4b9162933ee0d1948b1a1634a49a19362947f191c31a863d09ce19241868c4b17ae314461f8bfd2922315426382e9147d2bfe2f18635293e1a94354851f28fa0bf41738235293e2bfc13594ad29b603b4a6e948b17ea33a45d9815f071a33ec9a98c15021204b438486f5015202245e880f5054e0b3aa6ed4dd174206845f254dd8346537aa56cc4b18ba2f5c5c981a729152bfea3e82fd046a0334a4f85430a8e085c2dd85c309022f74a7594db295a2bfc0d1948b29b92bfe2a18ce9192e339457f8cd2a9d716ec2e184810a8631746298c511882316c6218aff8c1e2bfaa74c01f00d202daa71d48b18712f762dd85c309022f745f954c78c7a191c27085bb0b8612045eb8c5318a23154a4894c718b503362f18635293e1a9435485c50a3e0334a7194e784fa539617e947ca9c7178ca4f86350d521a9428f80cd29c305bca6cc2390641532ea538138a95b320464794d917b52efe0238043177d3dae04780d4819b150c2a280cd26b20fa2652cf6b042d03362f18635293e1a9435485bb0b8617143248ca50472142428d848701ea0b3c06682a7019e02dc19e818d295a312c62e8b931832067ca4554ada996058ca56948b0ffe2f94a6fc1a5171952b65fa8bb318721ffca5654d7861a0c6a652c5e30c6a527c35485c529ae0a0263dcc7b194a08846474c7b8452088c63d54dd994a0e4467454db99ae34845f594d98346522aa6bc5bb0b86121c078808f0a1202daa6ac71302852f762a18bf517d62f745ed860f17d22bfe231856515fd534e0ca8c36a9a3313c0ca8c2aa99f314c0ca8c2ea99b522c69d54cb9a522fb461881952915532604080830645531e23184c315b9531629585210d45530e0b394c1836a075aa5fc923163a05f454254bd82da04faa5dc5410a862ca4a5ccb230b062c9aa5bc15d098a52d60a191ef09dd4a562619294a967160c53354b1822204f2a57c197295b039404580a90de31bc40e854ab87ea1b8aa3ec5410a8e51f2a4fc3630636527aa54d0dd0e9d529e01280b6a94b056c0a154a38092011460554a18c7a191c272549f997e1a74663549d8a86151c10b549b8a82150c2c85499865e525e2d78504a92b08dc13f52438bae0ecc92154939a1a12e46955491989e12e462a52018a8215141e148278cde0dbc90d82092401209641288270109523e222840f078151e601e9478a91b341c639854b1a5d522e2a08543291324e44a285831281521e0b7813ea90b15042a188eb11d2160c4735483902e5206863832aa8ff05dc0428239046a09faa3ec2350405349e68a8d27098e304aa3dc23d063151e6088809122b5517e32e86a8a5bb198496e518d881a46326ebc04528be375a374c6e909dd4a562008463079e4a5424a54778b6616e415d547587ee0e8425c83d309e21e243db547383ca0b92a38c30f28df) (ReplayFast.packedGroup 6 0x103420b841908263f4c7ea8fd71fa205841d88eb9022e0bc4ac68ef0876310647eb8161081a3f4c1f881072b86562a178c0350aee009464b8c99022e3bc40cd8d8d2a5a02dc6fa84312b69046e72f80350aee00940108c9719320bc475c81171de20ec48898f3102ce046cad393fb033636347ec849701f254b405b844b2b3e10346fa84311faa3f447e995b581c649d2ad3c02d27623f4425c9567aaa23f5a9fdce5f05e23ae408d93eb22263cc40b383b10aee041c01280210032569ca4f8fd101b602147be84171fa63f549fd80e90862562208dcc97193205847eb8fbd02364fbe26d9598a7d700ac9f75113805a572c72f82f11d72045c778819502be0ec42bb8107004200640158c9719324fac8898fd5082e02140b581451fae12e49f7949f01ca037cab38d8ca7df01240238fd30ae63e5a889c2f11d72045c7788e5f01da4e9c7eb816b0832444a9d3c0ed032a057c08393a6a7d7397c1788eb9022e3bc40ca815f0762041c03e807901b64fac7ea91131fae4e9e25c9510a227397c0af82f11d72325c64c83b10232397c01a8577005651ac27d8fd30982136c024941102363f6c36b93a72226118c3c2856307a94fae06d81171de206540af8577020e03dc6fa8043293e4eae25c95571fad0ec61788eb9005a0fc4ada8fd32b4e3f441fe83fb1fae3f540b584d92756551a178ce5f020e0064ade8fd3081a569c7e882f107fa0fec7eb8fd5063e3cc41d893eaa7c709942e543b187f63f5402f815901ee03f46fa8d8d034202241d893558e4607421d8c1a100be477438280ab07624f8a18fc1750202551a178d5bd1fa61034016935527da4fbc03c8fbd004a008400c802b192e3264acc923505e20c7a9f7c01927d756dc7be5355ab7a3f4cad38fd11cbe3f5c25c95c72b9a3ef42a48159008a00d42bb93ef00ce1e0c1dd843126aa4faaae7c079092e04046c684331fa94fae0ac8577004a00647be80b702e636349f58f30a7df103400c802d192e326406d8f7d02e63cc407280ed01be36347ea8df504ca11e49f793bb094d573610095c7ab7a3f4cad38fd11cbe056402280350aee00ac10182e728061c248c98fbd0032036c7be802b040610340168c97193205cc798859701da037c2b78fd51bea0bc423c84b507cd56f672f802d2b6a56f47eb95c72b974ec47e855c981d23f52ae3c159020e00ac1d084b92b8a500c17382030a920ee4ae18778ab8b041c38195c38e1a547aae0c0210032036cadfd5b7010956f6adb95bb86423ef2adcc4c109f556de0bb8fbcab6b0fccad38fd0ab67132c7ed55b188963f62ad4d3dd07a5569e01693b0ab1705640228577004a105c2098fd51fa24fc4a908d8c8aef15dc7de554d82ea125aa33c26527fe02da8f6c2e7063515deac58eb9043a00b42bb8fd306360b9c16f94672a9a397cad3830d276247b2ad3d54d1cbe519c18d82e70aee3f4cac58eb9043a00b433095a323db3f448f695a8aa9b519c18d82df043a00ac64b8c99022a0c04aa6864d28eb3e5c2b88216a3db131c0328061280612e48f65467863615dc7e9958b1d720874015802d1fba089c1118f851f2e0bf410b8e5f0ac6519cad38fd72b661794a3a95b0ab6715dc7e9831b05ce00ac7ee82271f0a08741118f970426449c17e8e5f28ce569c7eb824d0502562c75c8061020e00b464b8c992a3e1c3c7ec870527fe500cad8c3c51fa156be0d7940eab534f2c7eb547580c2131ca3a54679fba089c7c2820106355196032806128cd5186a3284ee8ae715cc10b457780c2017410e81070056325c64c95a71fae56a4a308e5f257e0c6c79882e705be0c34ad78fdd04463e5c10b85770c9a047c778819528bb51740e855afab163ae40308107005a4ec47e894030e061c34a52958b1d7256b62628fdaa8c308740158c97193205bc88e831f2a9a51847cb55a9ab520c6aad5c2131f2d56a631b8631192e326417886611f0a087c1138f97231a3f72ad3c21d279556960cd957cab47104c1e155a1a8de080aacfc19b1b1a567607c959b889e02daac9d5931b1956660bb9597883213eaacac0210032103c8eb55938862564607c80b6ab1f130c7ed558d832a3cc2ac5cfbd02d208741905589816e363208dc11b0056504417893a6ab0f085c7cb55858972560e1df8fd0ab030e8c20383beaaff03a421980aaaafb022c055557b8cea5492abcc3f5079d55de0ad91bf028555d611e8084aae73f5423c8df4aae303742198467272555be0d69310aadb0224ab5c0dd23e555a620583e6aacf503c6fa5565822e0542ab1c07b06424032ab0c08f2ac124161fd843303422414394850d1205558607880b6aabf06e48ef555d88c211e47e983a12ab7132c1e75559821e06fc0a755578a4a3f7aaaac2371ef9215e24a87a10f3a1df48f083b5001e47ca42ac85710aa0212aa9c6030d8955462948fdeaa9f0fec24a554d843e3ef417e8f84aa9702446b45549822254629e1c0492785551e00c80210109078e0f182e4aa8b005c00f808485ff447409c42f185fe0bc4326554387ea118c24a4a3fa3ba28faaa0c44f077d49d602483a124e954fe09d82f306021932a9ec3a323660f9ca9dc5ff0af554e617d9260a7c3057c9f04093812602542e5553788ce47ca9d8c413276154d614880bcaa6711948f95531851602f2a4fc035293d54be01a81610802)))) (q (q (ReplayFast.packedGroup 6 0x10c4055441b9d72011408d8fdd10423f5c20281291cbe00d42bb802b28f63f4c263841b1e624fec7e8955101b603e4079810127861b5c6c68df51faa1bf43c2846501820f5414385652b554fee4108fd70252397cae293fb28055546aa895bd9faa56de2908fd8ab6b111c05b555182363f744108fd70252554472f55a79b1a555eacd8fd8aaa301142028577004a3f64acd8d8d27924fc220dcfdd1fae101401281a127de55446c68fd9083601f4acd547b9d72046c7ee88211fae10140948e5f28f6101c7e884b92b5a555a1ddc3bb05ce15242a582031f09555e27793c90f6151ee75c804502363f744108fd7080a04a472f80350aee008400c947b0982554479895570e26464c06d82850109555e09487fb1cbd554601a8577005a06540d08ef11b1a3f64ad393810dd151ee75c947b005a0f9c022811b1fba20847eb84050252397c01a8577004a008400c87132326036c04295511faa11e46fa80dd1b1a56c405b555181da0a14798552f9faa038c6fa547b9d7220847eb8129020e4e0ead68142904304a408d8fdd1cbe00d42bb81072aa23cc49c18fd30816555c7ea80ed080620848898eb9008a1b5c386814309823ef40bb84fa9043046c7ee95571faa100caa88f3101da4e0c7e9840b0252397c01a8577005a54bc1f3846128f63ae408b816b1de2551c410958b9bea010cac1d2cd26cd51ee01a857701da51eaa97c0ed09b251ec75c48219e6203b472f80350aee03144109474a8f70114a3ad193280f1c9c0e8539588d63f6a9c1d3831faa1054ae095511e624e0c7ea80251cbe4e549f7c1a11b1a3f649f5c0fd19f54e0e2bb811b1fba04a472f80352aa23cc407693c30e4a4e0c75c8117237e3bc29c1c04902363f741fc8e5f006a04a42bb95511e6203b436b870d27054e56024857702363f741fc81291cbe00d48c98709020e04b41738e911f794e0ead987faa37f06540e842f18dfa47ca094ce5f02be0584ab38f308237397c01081290236057c0b08f31289a3f5a08dc12927d6046c72f80350aee008400c82f11fae1064a268f312b6e021427d80db01e203f42608df51faa46fc3fd8eb9022e13647788fd3011a0fd49669532863f1c840e842f182524fac08d8e5f0aee041c00c802d05e204bc38187090dda1dfc18f93830862558c7e883fd2a1a4f6c1dd83b51fa61524009840d1efa46342cb8f970ac6082c14382851e62037c0768df51faa11e47b553839cbe046c9f58129005a0bc418f94a68763105c2ef859a863f15dc08380db01fa54bc7ea42f189723f447ec84132a8104a672f811b27d6363409482f1063e3f5c0b093ef020e04bc38486310aee4e541d895471fae058407280e901ba3cc47ea8df502ce4e0ca3a8fd2a7df15dc08383f1082e5724a4f5395820e0584097870927d615dc06d83b1aa1a4e547e8431fa7d615dc0838021003200b420c938b1fa20ec475c8159025e1c0c38695b7010a13ec06d84c1293e0fec7ea831f294a3cc21d8c41927d615dc0838021003205ac04280db0762527c1f9946b1fa50ec608b8ef10116006420c802102d60214031815f1e623ef418f95cf01e656647ea8df5098213647e983a1280d0bc672f8c9719320bc40ac81611d723f5c7de93ef28210bc66c681290236397c0838021003200b409783b101b6039407480dd1e623f546fa8417063e02147eb816728ea3f4c23c82f1270551d6ae28eb8a707008400c802d08f2505c1f343b19b1a04a408d81071cbe4fac2bb802d293e0fc41d8843127060ff4ac153839cbe046c6c68129076210c49f581070aee527c1f8812f0e061c340168fd72b060fc4083802d192e32641f983fb1fa63f549f6831f28223cc475c8fbd294a1304acc43b1a7d6041c2bb949f07e204bc38486f5004200640168c97193202ac04580891de237d408b811f023a3ae432683b11fae4fb47e983f51faa03dcadf43b1820e15dca4f83f1025e00b4a9795c51faa3f4c23c82f18ade0fa2094d3eb0236397c2bb802d02523f5c0b084b91fa23f6420983bf086211147ea80e9080244ba094c11b1cbe3f6420c802d192e32640948eb902d613ec28e946b09b614647988fd328223f6c7ea815f2716118c1fa8fd108661ca2094c159020e04a409682e71f7a05dca3d41298832041c381870d2b6e1474798958d09f5046e08d8f851cbe0bc4094812b270656d46c6819b1de23f6408b811f023a3ae4ac583b1008a00d42bb802b005a325c64c84b92b0a3f4422283c31faa15242a880e908021934371872d2a2e51d2adac025004203e405b944d1fae12e47e89563889e3f62a26c4192a994e0e09480350aee041c012802d1e6206540d08ef11b1a3f6408b95a71d7201141d893811fae55047e893831faa0fec8c98713294a1304acc851b20194e0e07e844b270635a29c0c4b92b0a113c7e842f19cbe009417891131d725134798819503423bc46c68fd92ac63f5cad395b508020ff47ea8fd1088a4e02adac159008a00d42bb810723261c2409882e706363ef2ad3c0db01da4e5c2258fd4ab1b1304a525563ab6e551c28d9562a89b397c17891131d723f641429547289a562e28e8fd6a89b04047ea80db02b2011401a8577020e10048c9870902624fee173944d1f790a160b98fbc84f709ec2dc8284a227008408b8ef1032a066c7988d8d02ce125a178c07d07e2) (ReplayFast.packedGroup 6 0xb406f8019032a065c72f8d8d1fb2044c08a9557016e3f4422580391faa046e0a291928033041c889400782363cc400381111de20eec7ea81291fae006407e8d8d032e05c49c192751bea043c75c81072b72444e06f957682534e0c08d8f3124ea37d406f83bb1faa001c0878eb902b6044477880450aee041c01691131fa63f64a858fd100720ff4a8686d70e264784094539988c20f9a889c11b1e6249d46fa80df000e043c75c815b008a15dc083951f0e2654348898fd0a707046c79892751bea037c1dd8fd5000e043c75c815b008a15dc0838409082a103c7e98fd71fa2547ca868712a4eb0eec7ea80f724ea3634ad89560a4eb001c0878eb902363cc40ad81111de203940cb927503a10066010801902e210540425275a2263f4401c8007021e3ae408d8f3102b601142bb87250e4e1b9ca8683f11fae05c4aa3511387763f54410c02d2a163f621ddc11b1e62001c0878eb902223bc408a81130aee00940168145050a363441080391fa20eec07895568777208400283bb1fba00b40038113022a051408d8f3101da0444778802b1bea444c7e9841b08ca1bf43bb947b07a1444e41080391fa200b420383bf104200e47e88577000e0444778810f1d72046c798802d022604540a282852ac63632410c02d000e044c08a814502363cc4076810f1d72056c0888ef1008a15dc08386d723c21c340a184c110423f4c8898df526ce11841f380812b75444e003810f1d72046c798815b008a00b40898115028a03b42bb86d710423f4c0888ef1050a3634010801901e2444c7eb81712477102c0425113820e15dc003810f1d72046c798802d022604540a2815b008a03b436b870d27052086003810f1d72041c08d8f3102b61c34ad9814288370234a9943bb805a001c0898115028a046c79880ed021e3ae40ad80450aee041c20d86d70e1a0eec0a18fd30982547c7eb81712b2d106e0168039006e3f449d88f84877710340838577000e0444778810f1d72046c798802d022604540a282851b1a03b40ad802123c21c340a184c107ce3ef4230911526ce03c46fa414587e2100c1fa8fdd028a3f4a142c197006603b40ad80450dc64774a764145992e32641fd84011fa23f5c9c593ed0c9904a69b3814308c213041f3411b9fb2148c7ef40078aee041c01280210032397c01a811b1fba04a44108fd7080a0a1408b8ef1083605140b380071faa0404aca80851fa2102425c8fd3009249d4a4f843103365622003c285028a059c4108fd71cbe001c25c8fd1077601240218fd31bea101c07995468777009472f8285022e3bc40a288211fae001c25c8fd11fb2567c20d811b1fba101409480350aee00b437191dd077601f407c95851b1a1bc6218957c8777397c0128285022e3bc40a288211fae001c25c8fd11fb2567c094811b1fba10142bb841b006a1b8c8ee959b29d63632003c14508360a1408b8ef102363f744108fd7080a04a472f80350aee041c012802b192e32640039113033601f46c68fd92b2254b4acd84311bea3f4402191930dc61c243bd83bb0261001e142814502ce106c08d8fdd10423f5c20281291cbe15dc083802500420064a4f812f0092010c00380090e123f4c6fa86f50efe03cc04284071fa255fcac983b4828b106c14281171de2046c7ee88211fae04a472f8f31028a3f5437893a71fa11bc608b8ef1032a041ca8881171de2065401a85770de2101c7e9882ba7864fca378cfd9022e3bc40ca802d2b0a4e042188d8d011613d637880aa828b397c14281171de23cc40ca841b02363f744108fd7080a04a401a8577020e00b40a28d8d011613d4207882b0dc6527c8ee93fb2b0920ae0108019005a01240218fd31bea11e407b83e7028e021227ac41b02363f744108fd7080a04a472f8577020e3f4425c882b293d051672f8285022e3bc479881950836046c7ee88211fae10140948577020e0094010801901fa13d47e884b9293e01240218fd31bea102423c8085028a034a27ac0fd2475106e14288211fae397c016841b09723f447ec84f51e6203b40728fd51b1a103c9c044f581b600940b395952b3654ba20dc0db050a008400c84f5050a570c20d8fd3050a045c778811b1fba20847eb84050252397c012802b081e3f441d093991b1a54843c295c528f60f4aae2c8211fae106cac7d58f1fa54e6606d80e501ba4e647988df50e0606cc069878508c2563c1e755c3992e32647ea80ed01d2038c7988d8d2a5a37d220dc8211fae397c016841b2b8312e47e88fd9080e56049c084452a5f57246c6441b850a045c77881291cbe041c64b8c99083604bc9f0939922263cc46c6952d081254ba9e4c0e31fa9106e06d82850042006420d8fd1080e13d604281691f79106e38587b910423f5c09484f4850b20847eb81291cbe041c75c841b050a3f4425c95ad27910a1620d8eb902363f744108fd70252397c08395ad050a3cc4ae093c9825e4f2438155c1880a570cad680452b81570e02280350aee041c2078fd501da464c384812d05ce53247de55c19fb2101401a8577005a4e046c680e52b7f464c3db84f2ab5747b4096558788621252142c025050a363407c9556aaa311147ec523b804a56d2142c41b1d72011408d8fdd10423f5c20281291cbe00d42bb81071f7a0a14aca83191faa0b9c074923aa8f7158c2b29586a7f7)) (q (ReplayFast.packedGroup 6 0xc822aac55504054eb62338494a74f130c27953a58b821724245539981fa112c9cb5283a50616429cac2ad0b954e2e2d985c104f94e0e07b80d4813b027c04e85caa703027c21752cf81fa56d2953d171042d49d616e8030a3af08ec2cd514b8206129a877c1df274942661d1950a9bff37fc19a8dfca11f059c8eb4fdda8c20ed27ebc687254d1b0630283830d813f5616e82df22f13f4e20f84349fa3452c30b4f978586184a7c2d27705a64b3a796c5450a86191c31e84e11de310241f449ab9356264c28689b29d731a1430286bf1cbf18f42e54e2782da075a15ec0df0dfa0dcc06142b5857a170415a4df58bde0a5a6c6c5db28bd33ee2dc86a89933205c86392c8992f179422a4b1183fa07a23a0c5cf28391bde079924c8de302cc050c253014115de713909908ca423a278c3fb0742118caad43d582b24eb200cc3bf2b020e942404013a51a0e8c7964007800e020c03f801309824fc400984c127e6006475c810f1cbe00d408b8ef1000e020c2bb802d09e20f549f695851faa10c47ec93811b1a03a4ad286f30dee1b9c3d28049092a4e647e944f187ee3f747e943d58026563c00984c127e6006475c810f1cbe00d408b8ef1000e020c2bb802d07ce118427883d52b150bc637382f087ab13c400393f300323ae40878e5f0aee041c1ea8f85293d0f5600c8eb9021e397c08b8ef1032a0f540d98f3089e3001c00984c100323ae403f84f11faa03b40718f311bea06cc0a944f1805a001c041801309820f9c2788d8d07d617fc64b8c9908e61bc413bc27727c51bc667d800721de001c041802d0026130400c8eb9021e046411f86f1275d13c607480dd2ae5004e00393a709e23f443a08fd700263f4c7ee93f300323ae40878e5f006a045c7788007010615dc0168b112b8256142188fd9089e3634ad286f30dce3e160239274962313c47e88b110e823f5c0098fd31fba4fcc00c8eb9021e397c083951c9623006475c810f1cbe045c778800700f600940cd95a689e3001c87780191d722c440a587411fae043c72f84b900263f4c7ee93f3006a045c7788577020e3e5c023951d09e206541ea87b71e6237d48c995b727912c463a08fd700323ae40878e5f09720ebc2c080131fa6001c041802d27064ebc3188fbd046a3e142af854b16214e0e87780068e83004c3a08fd29fbb006475c8cfb1fba1014a358fd699f74e0c0034741803251ac75c401380323ae4003807f010600b464b8c9900260fdc1f983f91fae3f447ee938b09f6136ca084013800e004c93a43d580323ae40878e5f022e3bc464b8c990336503c6c640139f7a004c6fa8025000e01ec02483d501a20a1c06984610aee08d411e8f851fba076c3a043d5a7e6006475c810f1cbe00d408b8ef10aee06cc79881951fb251d4798800700f6009407680e519f63f52009d39500323ae402493f3021e397c01a857707aa004c1e787850dae037c07195bd1e610f5600393fb07aa15949d353fb80323ae408b8ef1011a01249f9810f1cbe00d4003807b0aee041c01287870f0a1b3c36b83a101c603747e88fd52b6a36329f9c0191d72043c72f81171de2001c03f807b010615dc012806300b605847eb8fbd045e51ac11a823d1f2e3f4c7c28fdd0aca076c27d84c102963f6c9f78df5011a11ac8f9940907a94fbe06980d108c20a1c3a040198032001c04184c100fe4fbc9f8c4fb1fad4ebe1f3953b07d5047e08f93aea7df56b400c46f18c62535a08dc0890de1006608d80192b6e3cc29f6c007010600b425c95852aa23f4267dccfb1b191bc606e80aa823700647988fd502360574ab341458bba156a08dc045000e01ec2bb8107004a00b408d8e5f022604540a286f102861c4c386812927e2569c7e846f1805a046c72f8113022a0514003807b0aee041c01280e901c636346fa95610862050c38a870f0e661dec3788f97045608c47c28fdd1fb2566c7e8854b076e3f3e00981f08de332640718df501d2363464b80191e62503c0db83111f9d0eee1d0957882370064798800700f60eec37880e901c636346fa93891ed606dc7e7811b06223e5a9d5c4632af1046e003820f02351bc61dd80450ff61c4c01a85770252464c7e88007010600b420183f51fba3f4c1f4858f2b450eee01a8045000e15dc1dd86f12326100c9d3cfdd270708f47de46f181c637d40748d8d00be0eec3988789000e01ec0128fd92b363f4437892759f2e43be1178fbc8de3001c03d802508c2325c64c86f11f0a08dca338fdd08fe54ac7e946f1800e15dc0ed81f11f7a152c378482180fe01ec0eb46f1847a3f7208dc07f00f6020c8778fbc803301142bb802d02b60064778811f023a044472f803502363f54076814529f10eee38987fa8237006477881111cbe056c083802527de52943878705025e4eac4104019820e05e4a5287130f1200646fa83bb1faa046c02f92750de220864108fd0a4eb03946c681cb0282001c03d8c971932009406a80d303860acc1569113a77602da378d55d1fb5046e022815b020e5294389811b2aed0eee022815b020e5294389811b0e1e477400380830aee00b40768fd902523f44aa08d8d0de20efa094c03907f6464a08dc00700f615dc012802d032a065c72f8d8d1fb2044c08a9557016e3f4422580391faa03b408d4019820e5294389815b008a001c03d8577004a) (q (ReplayFast.packedGroup 6 0x458c4788571058209acafd88d88ae3487401391632bfa53dc1408091281e4e5c0c5807d00f6045c08f83bf0406580c33c85590ae23c92478c1eb29620c6c9a8900120064e8c1df900b00fa183c9cb88f0a6e30d8418d837d26e23ffaafcc361063657e2aedc361063609442f18343068218e4171837d0d5204f429193712bb557fe04980b6abf757fcb0055db9dee399479f819511b140067329005097240026ffc3610bc6576c28d85090a46147cafd8dff04a257f4135931f23320b040f594b126a24dc4478560389c607f49a786772bcd58061aa8a5d145e12ac21085050f8a1b7c1cd8d51834606946a848f1872a399479f8d970ee606843a8937d11e137fe1288281272e558406d935729624dc47de8dff1cca402479f900520060b0c162804327da00d40af91e128bd57ee128834305c604f418d93712bf557fe0ce819f1aa157ee77b8e651e7e06544a5553783a2478ca9b55dbabf6576aafed50701220a0aafdc361263e4664afcd371200d576eaed82c3143d50bea17854eabef10948c155f5874a172aaf9c5b30b7e1152af8c321061157be2f0919699f733ec1a155ed8bde184aaedc31b1f8d458e0149162abab0e941df5297a2d21dc2942c37d2b79157e03387a50929156e2ad855f080e0e8c2ee83bea45301f48dbc08103ad45c679b8e61032a3bca5bbcefd1e8e065473548c39cd63bf40cd8d9e8ea7230c3a986c92bb51d4e4619171138a0d9c1288341067a4a7c0c391b716ee29c44a683550ea546de31c85e327f6541c9d4807b046602dc140502f80a20f8c0184b81845e085256dc08309f5288627d94632509230e8b88361205e0d741b3874d0b2257548c294b117060c6c5b9894916fa29b409585831cd91eb610291a48ea704ac12886570a72230c46083670d0e0dbc1698a2105da1d3c3a9922916da1eec3d684ab097e1bac1d9866f15b62e042f290830a8618045869147084646dc94b8504a05f0d84365502181fe075a760d02f1d82132c81055e18106085a80cd02d1cd612e480c4fc59f8a0e3c7a2517186ce45c432e85db0d9257841b094571b1a4fec28d852304a24a7c19e95e52bde4a9caf3943722320c6caf655ef84a253dc1a08187067a0b8ca2b95e900624a7c18d86870c024cc436d83a7223257b6537894b16d62c2c5a983550a1a4022af5c4ab0a0957a6026804b038d579eac08559081a515225bc58f0466156a1d5c3ab096d57961b78a1eabc72dac585850d16a5578636489c4abbf0b840138344a38f013c8e355dd877e5156a2a85990ab145c68b886cb2bb74604aea51718d960d9caea82510bbe1d3430292f50c62576415b90f1218345c42ad90c10ac157662ef82690ab61584aebc413237957561b78a1caba70c8418555d180fe08bc09c830aab9f033c0e255cd9fe6398425c8fe4ab9719a458a51838c0e460a862c25706fa0d122d8c4210b621f348d787c1218949e688184ad0a1e49e440b53fb8a124feaae4c6830bc6172c04f818aab8f180433b857b0afe08f4ae2c40d0b35570e18982950e8e1d7294ec24f253957061b48371150d56f612b911aab7717d4161913a818b031424155b9821e053aadbc66b216e43748a185a923453e5e2f78f96ab6b00fc03a803d00e60c8418255b399b60c1aad8c1fb03d143a625290e8ab5b094413e55a7804e4ff2acfc651165d44ee104913b2435565e541892102fa2c6aacac3691ffd564e1a682452432469c8d1558f869a1a3440290dd06da19ac8d185a9251d562e20683e6a3370b0c8cd4027804e00ac0c555898cfa17e412283790f9a1d9c3e083310c5a1412982c027049e541a8d0c5e304a24682947d28f22850d461a891a72609486e2c1921aa3a316248e853318a864cc291bc687246d4a8e2e892a2aaa31744aa84fdd87fa3f72a88c15f2a21004e2038012aa7f05bca9f550180da5402a59c5b5296553f61b894fca71f15049c743a980a20ea2898c66b2261561603c939aa75b10049d653a787ee4e9a7cbc5d11f2d55de0869576aa630234a9851bf82b646faa0bc073282d4b7e08792dea79b08f49e653878b4a4e1a847c04d211d106e071841aaae7039c056553781c654daa95c3ff2a5554f6203953caa4f038ca9354f1843e53c2a87c16f2a1d4e4e06e9392a7cb08f49f253db87ee4f6aa01c15d28054fde11193f68aab08dc2aa46f188521bc2aacc1652ab14e8e11b93a28ae708c42b9554188225502ab3c67525e94d1610f9344a9db065ca7653df82de4f7a404c5f310114cf61b0933c81830374060536b81c64daa9b2c0ef26c91fee0ac87fa8feb08b43fa47d18d021f42ab1c16d2735375e0218dd6a8d3101ca344f6b81e23daaaaec41124011d36339874ca5671984959528d880e4a32918c409246144960ef9124a247101c89154378c0e033c15f513186ee50dc898552186920b0ca90555786ae0b0c90393c0a5474a8c8a7527585be49d2aa8d28f229d54ce0d08e64aa5f4f4c220827eaa3b0584a8e552186d61f543fe530186c64c02a8fc5110a05542e86d86b4a9af1f742b4547b8b3a168c9c25467849a49fa3e1c2390f851d663fb875906250c060b7813f06020bfaa30c3bf028a0f0aa2fc40101de1b5aa0ec41509f54fee2f086a8a7e701140ae86e6a7e3088c2a581db03e14fb623380c2a7c716dc243537988264de29e4c239263e) (ReplayFast.packedGroup 6 0x194c2e8868d100a58ec40590f90952283430286c70cea2ce2b22c34d0ca6174434688052c764374b208a0d070626c296cc653069a1744346880521ba5904405867b11ba181416b88d507061d3436389410cea4b64254892aa1f31d3433d82d725b243e450c86650c0a1b1ab21c67121f11cf639e8726ac830d34909563f82fa5822b1ec365050158ee86e87bb095605f4b1044bd832a12f2a97c04f00a215fa993c5c904fd1eb612c87ad1542194c4a283590d1e202c3a8952f2c1a4c9c533552f870226f272fc3c90ad51eb612c8e5f0ca62a54255963b0e9a1744345880d0fba202c342867b153e17a433792d905a62894b1e89db0c0a0934a978a9b0b0645743d6914cac7b1f1c3ee8f972436160496e8a9aac77397cb1d89db070625e2b1dc3670ca6174434582c310221b7c1ca835911f558e60bc960e9cbf397c329963b2c1a29641ab93c105a6202c3a89638ac771744329836706fe2834161893306b2481c345563985da04ac4994e5f8ca61744345880b0ea212ac33d963d2c72179412886530ba21a2c40886df100a1eec40687c7101612ac342867b2c7658343a68a6325b20b441a281790a0a582420e8a390c06397ca92563b86fe0e044af86bb06ce0b0c7cb839506b223b4b0781792916141420e9146ac73194c2e8868b2c72094440886df100a1eec4058751095619ecb1d963d86ae0b4c96c82ed025658f43a68940ac7b0d9c1bf83812aae257ab1dca2d2bf205e48c289cd05860dbc1ca834712da0e041a05639900a1eecb06960f070205e4afc8984ac6f177c2ae54a9a3c6074227ac08b01ca065c27a545d8bba15629a8c10b02be5172890d12103a115c601a8039097d0a5e0be834b2c51096614b8571155209649a88a6f129604acb1b8a6f06920b5417694a92c5158de0be8b6a84b30a5c12c9631170d58ae88e813c84b315c414b8aa915b2252c1a5962b16d5095612c8255006158d62478fd28c170ecc32b85390842174c37c87930f9a479c3058434ac6705f4b1756318a124ef2b17c36b048a0cb2b16c34b2c5705f4b0d87c5235e58a61b492c88f2b1e5498d47378e6e145ab13c34b06d609140be961b2c4b1dac1965623a2d2431cb10c5052c3f16bc196561d81220642b0dc17d2bf152663dd90dd2931585e0d881d6ac2303b4abb55d7823e0642addc22f056956563dd8504a5d3080465a80292a0d46960be89b2996752c446fd3c503851d160cd84be8c330d24aca4297ac221b242b88297154e2e0c536834905aa196c340831b2a420da450e8605049a0e0c3a686c719662df4332867516a212a496c87590ee608148d283948c27050427542978d92585c5c186810d0a0b5c14b8605049a0e0c3a686c716fa54bc33286750a7617a45b98b510cae173c2c184a925b21fdc3f787d90c261eb42b4429786d22e0c50e9239048a17bc3a28b7d0bfa19cc97492dd0b0225241a591a30ece1da43a387c70dba0a5c30986190172174c56b960516d2237c58452e98bde09141b48b730b9e4ba48d1876725ab1d1c3e382950c26081496a52e9869625223a2c5ef041256ec14a8b730e8a4b743ed92e8aa5f4acc96e95d72a5d1f5612282c30faa0ca2ad8c58125b90b7616e95b0ac3317f4339857aac2f1b2455356158c065812b05c411077d582625584230a0956c612795b0ac0b1094b02552f849a57d42f2824d0a824acc100952eabeb15042ef92b32bea32d29cac42321fd4bc621293952c093e8601f803b04f53d06243841d0f9929960148a649b33128c1e14cb5a5664b7420983be9597174c2e78aca94d31274212845a94cb00b40c949438cc24bc246fc5fb242e119c14b47539cee36a40d08f568ae31d4c2b886c914ca237c1bf8381128510be0d38f56874b0e9421748dfac1a237c8c294b114ca0b0430292fb04a21b24343831b196a3664ab093ff2025250e4df82c312c1237e364960d0636299453482511286237ca58812b1ccd29a653482c3139d237e4a382c311bd250e36483451df20b84171813d1cce1d3410d8fa11286404c0ca8f4094cb1b24532837f2c1a0c6cb04960b296246041368d98ac1329941bf960d2c11584e0b7939a92df0d544b74a6594ca0e04b08c6c913853b7e0ce8edeac1f094416d835d068536666cc960f12912996b0686c92c1652c4b04831b1cce1d348768fa1128604ac4e7820914c9250e46f82091285583e733901303423d062918f40ac1b0d7494f560b84a20d141a082db05c6582418d813d04da36647338ef903362522b04c31b1f7d581e21185068f7b17b43de5605893a121a496c4c51259580e03d9352ac03190436355fb9cc23bcc0cd8d9288a3110422885caa63b0dfc98e45718ea615c4365542f8cae0ecca1795f98956400277dcefb1b36065c7a155f19dfa3d1c0cb8d9eabb74c7c81045718ae22e12ae4c2e3027a0c6c7324dff8df21e4c91f4571819a178c1b082510ae20b6c94f865f06864fec0bc95fd03d608040ff95db1bfe4a14ae4811106120c8403c939705020aa48868b75083a173c5b58ad9095614141d9942eab9303342f1818b2b92024415482809bff094416d83432bfa07fc6ff939b2be1576e32b8b74a6e3068c0d28d60a00310842824dff80f24c7c9cb828091e34e44060457186c237fc18d80cd0bc6094434395db296257e428d85090d2a148c28f95fd26e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a6e5b986610c9e2a6c1a6964316ea19acb6f56438cc22dcc54d8b2312720d341b496ab2c8620145a090dd136e484cb328a14ae87096494c5741881a08dc2cd543f8bfe50fab9fd5f922565c0ab9ec5c10d8d2dce330865f16e55cee1be960caa17143ca8587f0ae7317b42f789f0ae6f1aac12c57358b062dcab99c40b07d55cc616187bcaaeb105caba572f884249e2b96c3eb0915482e286920aa307033c8c190df093e0faab95c4230bee49e2b94c3b31d1d0e661618398a28319ac8a05727a3565c961ac8468ae471b643485721896a0642b8fc6c9249d5c761ac8394ae370f94af34be5843e2f92b8cc08901795c5e2189580ae2b1044020804b01ea1f0a962cff51cc612e47f352b582da441a622c38f202d30860b0810b25692f7e12c924e973719fc2558bdf0dd652f409f813d296230846228079004a065c05b8b9a97bf12ac33f812b2e262f7c962571386aa4c92b88c07902754aae12b92aaae1f12b428691f4a3d747aca764003a96a000c374570d8cee575ab85c109293d4bfe1a692feae1310843e64693895a1a4a97fd0c70db24bfc8d156bd8a825af2b55c6532d555c1e1ff964e885f068421755df84b6577a9d6c0e327594fb607193ecaa630384a98541780d6505ab70c6692dc14bce32b92f2ad5f199cb5757058cea1b0ab81c65324814be634192f8a3cf195c8f34acb8ba22b2aacfc6572b3d46861b091a0a7cb012c9f257019efa021402584829f0b19547c253ef84464fbab7fc07b0b35370e6e18f76ad8f0b5cb6392128af319cc2bc45ad8f7e1f143fc91af0b5a0cbab7ec41109f55be633a83858d7e0e14361565d81025be2944c65f249d10ee944843a8bb7176cb2e56fb819e437ab7cc079094d5bde1d7858124a15bd612283288f7b174c3de56f386960d344a653878eb64e1a964c34b25915bc61278212addf0d2c1a488eea60f431c8b49306a96b0574a5a4493892611b2b20c6112c8210dab76c1a31c614c1e98385068aab077c2aa56e38d0217e412287cc8e6b1ee439a468b8d061a2aa19d6e30a2250cab75c42d090d4c062f19300adcf181cb7353398c0e033c1029338add3181c97d45a7a35e207c3b486dd095a143c35a85a70a0d4ad695a8130a59305f496456e7819e0ae2b72c17d200128de2fb8a36adc717dc28886b4adc317dc28986b48b4b0b5c2d256d38bf25b4ab6fc2d72b1f0ddcac756dd9cfa394c0cc81a51c7e4e5c6b156db849a0ae2b6cd6d702ee14c2b6bc531283a14cab6ac19f1b015b4e2fb89ee8fef17748b387f7006142b612890acada34f1427256cf8cee13923fbc3bd08a9167e255859e8d17181c97c45a582560d3c176459f8fee167c2d294210d1555462f59550ad9b174434556cb84724452a13c2db061a0444a1356c9808200ec22e532da65a202ab63c2090eca1d6c18956c586a6590ab61c16902a14a8e2f592a2ad8309142fd5497a92e0cc29b7c23104311fde33d87f70ff2205c405936ea1b71fc486d9102ad7f17ac881568f813a0642356c67f0d5a2064b478816ad7b150c2c88d3aad770244ac8538586f217e41229384ad73033c30391830b920aea3f0c0b9057d17ee2fd841f0fc159162119644ad6f033c0e356b58b820a029b7d36f0d155ace7b581c4ad630ef41d656af8be215aa957d1690db24abcaf556ad901e4b4ab55c3530d1d5aa62e787ccad4f19d432656a5a19e47ca7e2cfc520215a8e17a864c8d5f17dc20f86aeab730594adc56a187ca19dc2ff927ead170dccb4547438a7617d41048742ad3f05e4afc5165a2ca42eab4ec0cf05695a6e11c92bead333a7c85584b921015a5e86d9692ad2b405c34e9012ad27144490b5691a19258a2b47c7f925d745a4975462f8cfa18baac7d47b2b1d59c634090c72ce15a3628790c2ad1717e48a144bd897a0e62b44c5eb0ba24a3aa10d42110095a1e1ac868ea867436c8fa53878eca50ca317d3870c5e1fe48d79433903250ca9c3c5ad270d5a160e381c3012e035299bc5f906e60d6499b9142ad07412482084b91cf95a0604480dd015959fe27284e309660fa2b3ecf6b0381095627284e30c8a191c25a84b300a20952b3dc6850c0a461a977c07d25dd59e67bd8e9f0342371ab3bc3810d8559d618d9038ace709441a25671aca61fda12ac2550b954bde0bc92f6ab9304ac1aa95c91cca52c41a15253a4a6050ab37c3832a49575e04e95d69acf069c6b347578eae1dbab36c3611b1959ae1b0831cacd30fa427145798bfa15e297cc5e3019a4be2af6c2c32bd9599e20883c6accb19d49cf56638cba59862ed8560acbf0b0c2f78616acbb010401f8560a73f18149cf5351832a4d42b2dc31b200d596629d85f308461f32b2bc2c105011d563aa88108e8b20143dd95f90956202c3d4880d0f261d1498d4d9988b6366422e4693869a19ec1b482d70ce21a4ab2ad0dd2ca5590e16b86532c85594e2d6862b0651590e2549642aca30dbc46e564f8a960edab26c19b1af5592e1d98fd2ac93181c24356478d121b2ab20c581075e1562afbc40309294b6624e95f6a1f3095c1be83408f5b05e4b04425984b21a2436582590f5a4b641b4834d0ca61a3c405880521ba590450d8605137a0e0c36390f90cea12a45a556458bf61f3296cc2590f5a0da496c456788c6159a96cc653069a1744346880521ba590496c9645069a) (ReplayFast.packedGroup 6 0x46bc25686dd10224004569971f1ffd1d963af8aa106962d8c0be838314360b5c3e887650ea24bdc569930717061b24944924f14ce2ca43279324a60f0e0c50d817d0fa246bc408834b260d4bde5b1962716513ffe9838b828ebf2d8c3af837d1ffe2e14302939f2ace4f5c98e8b4b23021b2458184ad0a1a0d1c5c191f522564c1a7ffc75f06fa3ffc97b86ab06e21b2ca10c31b202d4bdeb9d875e9fff1d7c1be89451ffe0d7cade4fff86e2299c18d83552d2a3ffa3afc75f28422e0c97b894516524c041b0825114ce0c6cae455ed86c21a9a97bc75f28422e0c50d837b0cd62d8c8bd8819102e1d443ad91692c3e2d2cb2192f70a222c0cb248ad325362de410491ff2bd959268bd881722d24624b4f8b28ac872d8c284869d16522b4c4a295f902f20944b07834314ce0b4432d9712ac3f286c2fc8b630a1e4bdc284927908422b4a97bca1b22f6205c8b4918925ee2ca28c4c5e306c24622ae9c17921b51d7e5c283810e9a5744ae986750d6e1d7c5a55421928a286c1bd85f90cd65084b0f55d3970a574cae8561f86b24c1ab03c6d925a557b69de8a66a60f4b443474da5a2d24a022d3c1a11b490cc628784ad0b4e4c1c19888170b521ad298ec641263a05e433a8b4b0c7a18ec5b184ad281a57b456987df900a1eec800475f96f2199450d82090ebe20443ef9137160657b631e86412c1a09448b98a67128a0cf4569836124ee2e0a3afc36f0ebd574e33a8b4b0cca1d345bc86c5248a180c50d8b0306de082489b87df0ebf1d7c8ff960d14cd57465c286c304b22ca2ac7c4ad2c0d562e21296489ce70ecc739555188120faa89bc66d226d18be25486690c5d19be33796c6a52312ac948551f885a032c245549786da143c33484ad069605f428385a72c3d4db629c96a8a6771a04346880d100a595433045978a8615042cb52e586ee4542952c5d10d191ac636e881d0f8a46bc1b686b085c315fc2bd83a72b150a561ba9213041247ec14a425b85c2096c1a25297a52e0e52949c1dd061a0c2411a92bea26f17cc89b50bf895a143c85f52818846547a93fc13d29624cea93bc5d924ed49661b79556a4af0d74b0782db1286584c92c5243812200c291cd2a50a05479e31686250c3e0d34ac751a38386025c0e3519bade623fc1ac8aaaa2ff077401f803d0615455e0ee8075007e00f403995d2a29315fcba0857aa27708acae850fb84a20d7487d4be5808e2f9289cc62d0a0d432e1c0960ca1871a04b6050b58b6612027ecc5c908a93eae31b863109f2052427246f7835e1bda500ca010a2627a2706c7bb25252dce1ef848096e30d3447b4abd86e2432a54dc34d11f526ee7ec8e0d05163eaa3f7c18d272e0944140479586ee276a3a2c0fb272d1ac635986b10b524db2330c2452c89197e92b92168c670d6434646138c6e18c4275458d8a2245fa18bc3b30f2a4bca14dc3170792184a0eec1dd16c6163414d864f16e1173e2c189ba8b1b077432f8b68897f173c1d984bf2e0513f633590c283bb0a6c54d865f0c6a18c42c681dd165e2e0c2e785eb09fa2d44334850f2206459440d8ad70e8e1f1c3198b7d0bfe198450e923906e657b42c0857b22e6081489c8aa68cc3197c96c89c28c672a6c2e7865f0c6a18cc8cd940d143913f654d865f03ba2e0c2e7829b165e1aac365858d09fa198456b929b16fa199c4e192d9143a57b48a4968a8cc312ac54d86610c9e18dc31883b3248613b4a1c84e10b2251a484244fd8b02160c9858b7c83bb0a6c54d864f0baa2dcc9508805216e07748d58ad307661d144a241dd83ba163494d829b15364a8440290b709fa26f45bc92d90cce5a2c50d44fd95361f6c95041dd85362dcc55e8a9b2542201486e90b70f7620343e384ab0baa163429c82e70c9e18d45a581dd0bd626a496c8a05233613f45a287ef15192af6334968c83bb2d2c0ee8abc96e70a6c3278b2916e30dc495144fd86f25b8c8a186b30c4e13f4a4b458d85362a6c32f858d05362a6c32f8b7116121444b4b829b06e245fa5b8c5d522da4a8458187db900a1b0685b91aa8b1b2cbc9408ae08acf17ac359429b8d82159c14d8991133a18c412c91ba8acf0a6c4d8829b133a1634360856712be181431882590d7d159e4ce8a9b0baa159c9508245100a25e43dd87ad8f5a583a39ac5831011163614d865f138512fe8ab963483bb202c3d4880d0df212ac33d83b30c164bcc8f384bf097607742c6858b02c207bc39a84f28d83271414dc29b0cbe2e1c3608a1f2e762aa41a68a9b243220141b4894b166258ec5b546c185362e1432f8b8715361f6c3608aa88fdf17fc8b947db85860d341b5920724311b0614d8b850586197c5c3864f2c1a0d9c4a5968710221b7cb8e429b9536198432f864f0c620a6c9cf8259165e2ca44fd85ef0586564c54283810e9a52e48a645678cf614e4b22880d25410a6e54d86610cbe193c31886c1237659dc36192990d7e0d9c2c885e705362c2458187db13d90a6e14d8567143a48e45538b7d048a44ea2b3c5cf0fb6276c50c866f25fe160c3ec87ed216a159c30847db8fb6564c54f47db8b9e466c3f787db24350a6e5c18a1b15422de433d85d5069a091497282090536468a1f0c3e124fd2a6e3308b7315360d6449c4a9b95361984591863116e21aac12c9677136d2dc63308b730c9e2dd41b8955116e1)) (q (ReplayFast.packedGroup 6 0x1c1409186490c6a05345d2803b012209ac1368c6d199e0c3417494d1189e057c09681070212456c0268c08829b16548ee814f029a2f1c603c0890151053660391eb0b2a1c1402580971a16313c0af812d020e04248ad8c0900e606e40a64d0b82e606bc810414f980e07bc08191eb0b2a1c1431e864700b6039406e812d189e2f1c083810902e606bc04b8c0901a6053c293847909c1301e0f7810323d6301c07280dd189e480c5e34c0785ce51f463681ef265a342c1138d09180e4662a7fc2a72a51301e603803502ae05dc0b48d052dc63024bae95bea9a305cc8cc51eba7c647aa603c047180d4f8e0f792338a42341a8f5cc2b021616543828c4f29a2057cad54c07ad92320a0f7c5950e5a048c01a86470c92151c2a296c91906011c9f181ef19360884a7f8c4f02be0e3c679968d050e0a2c5e3804b2ea6301c01d80f1011e00c491980d0980f5d4ca7f96c9190607bc64d8221008e301c01a91eaaea707bc64d96c9190600d402385950e5a4f8c11094ff189e057c6818c07071e33ccb46828b178e0a1cbb186e70f4206f406c846109315a366819763180e1b92a7fcd0729e3148c68654eb81f2087e0b9961683df165439696c919064f8c8ee81ef178e53ac5d28089043e313c07f94f129fe02a2b01d3f30df953fe0b9819b2c2e30aaa78c21f189e03fc0f782392d9216ec2e294fe843f07bc5e394eb174a02242ca872d2d92320c9f18047180e477401a815f2eaa0684636821f28e953ae136826b18da5b2464185950e5a53c466754ab82165d5a0f7c5950e5a5b2464193e30e0a012ca558c6d03de313c0af94eb0076023c8ad810704da333c17481a3025953ae2e185b508b203342858d06a957012c2ca91dd007e51f413582f905ce2e9466781a7147e53ac0ac8c2b2a0630220f7c5950e5a5b240f751c982e640820f7cc8318da087c0ed8173047247240f753e39a0603bc0748c9b174a09b41358ccf29e231b2603c3f1180d1656b64859518121c3c3fd975d1a11301e2a08543180d16562ca975f19351656ba98cf302d2320c02380350b7617142a1854505820884b0182b9037e054c0a680252d1a165403e80c701e603dc1f48c4f1a0634040af94aa8b2b05a4ba98cf30b8a16ec1609603057206fc0a9814d004a5a346418221008e00d42a0854327c6313c0af8594a7c705a4ba98cf30b8a16ec1609603057206fc0a6802501a6054cb468c830442011c01a863d27c634148f4816108f21b8c2008d02a7c716ec2e1852727c55a3631e80db01de03ac0698d03189e11e429391e8ac075d4c679960301b6039c07580e1174a313c5e3808f036a0342b01cc830442580cba98cf31906011c01a85410a865d942cac6e307e25a342ca8d0aaecb05a40af94c1189d301e2ca8c06aea70d9cba957638a82150c30797618b22342abafc16929b15d7626085430a8a13142658d052e663402badc04704461b8ab46c3f12dc60fe4b468d00a6ff192431a826906124dfabacd4e528fa2f9c17381a12eaf057c096575584d2333c0d280a8aea718f42dd86c706e22dd2ba8c0df01d62f02ba7c58305312dd606686cb16e95d360db81d696eb15042a1859116e95d2e2a18547045a085aba4c0f31c4d5d1e01e85470a8a025c0888030ae8b0cd41b251a5a34a2362b8ec195213948ce0df8120a2ff192431a917f060e0c241359232ae27300460a85651815493e2a085450c6a493c1e256f3ade631425bacd3b16ea0a629afd35f080a100c68d535fa6be34a2a47c5410a8a523ab79cc410aca3172b60d6c11a755b8e1ff84051a095b262a1854728b55b1e680854b18dd5b0664885651a315246a488bd6ad5f1a7436556ab85f6521ab54c185030e456a90ac4192d3d2f5690a81a1032e2f52996c23d26595a7e11d8596a9271b6490c4bf7a9262fdab4bc28b1881485690a8bd6ad2b111c1e0568d8a86151426c83eaacab318c2a58c82ac93059c0eb56438196121ab0fc1610dd12dfe2f4865122992dd62a18b750b062dfa5bac54116e957463078ca8a467043c91954dfa9be311aae4cc730a96341aadec5c30a8216d42a2840f2aab116c1e251eb989e2e9461580e502be47aaa81c1172a054f8e26c8480a65b105c2cb4fab83ba3eac19151c3882a470a6d2cda5102d4c962e8916ca63b3fec833838f1ef54c1e2d993e2a60b2ed45fb81a118bd4bde2098018a13b4cb434650918c6218dc5814e29a13a38a42329090a513127424150959c4a11ac8464e2da14642542328e2ca477180c212848aa3b317f4339952ea35b108c93c5177881610542404fff86b64a925c2c03f2aa92de6205939d09b200b41f34b638cd60dc48ff4b4b8bbe07f49824b03809a014427547558caa4c943aa968695a749548f94aa18bca465a14dc667041245ec1bd881b10321f743ad829b2d5d299e345838694370e441c7903e937b014491d494585ae0da433882090fc346b489b47d18b9216e4b6447658bc61aa23afc1bb278d189e10287e08b53476489b42998c4e26f2149c2990b520a4a3acc2d30cb61d6214ac5f50529189e4a2875f15422d8c0be834b0eca0db43138769235e1b7440f949716962d8c0be928116061f44569961b16511f4694d917716f1189e1b6832d065616a431686272286588c40b47658ebe2a841a58b6302fa2e143b295d10c6219d4b148b4b0ed2) (q (ReplayFast.packedGroup 6 0x9cc63982272b7d1216627939b197e0c6c65f814d05f61214619819919bd121689794e3197e5394897948b09092f4602691ea890b0044444935f029a01042a385451a5212140b1804d021e342c018808f17a112160a680110a8630542429577098246ca627cc4f002147362008495239a13ba897c0110826165c11e8cbea22301b42cb4b9981d603945cc50bd82c6056c6074d278092011c642479d8f3a344a65ec1631979342e021814d0022150c66781d1050e1c8439391e126ce118489187e3232600dc638841b18dd1f8e10e87e3184d333ea548d4a978f03b4a7d4ba58b76170c2408f6a890b30e46908c152c2234a4a828d16829b0044667814d090a313c079863d0b76075c0db86c7019a1b2a242c485199e05342918bcc829f0434a5a414d802212145de85450a82568c5e38c5d029e30fc11380370a86151c6298403029a557462a8ba51886311c0778d270e5e4fcc5fe945b1882342c9a24d2799e630643798c570a8215145e983c5172610c40459572989b0db454f4ba5829a5384623414d98ba314c2018bd7174a2e4c074814d189a0584623971518a931360a78c3f03de31040238c5d044e00dc02085410a8a1b8c8ee8c4d18323464ad24c4d83de310407a804b2a062ff418894ff189905365d2814f0299346621883c49a1b31340f78c4106222ff25d2cba52ac1053e0a78c469a130124897414f98ba2f1c629823528fa539417382f917ae557462a816118ae053c2279560829f00d462584030b8a16d45c9828101d2069c51f975b029e3102667cc5f002215346848d0d2aba18f42dd85c30c8e1504a3484e1090234646918d2b1a72118c6674d0daaba14b2684c011291e34ca681c5470a8a012c0478d029a0f11e48914d038062191c32481b3035e048252fc54326c6297a2a6d49b2999121600885410a8615142a6848508c2448c90095a3081e522c69084651a2d34061bb8b74913f5b0444f44858a9a1212604c5bb0b86121a5d2c44f18ad12160088ba5002202e42dd85c3181212125d2c5410a8a103c1e0843127262e92636c10103ad2f560ac970a974b2224a478bac890b121448b479d9a4a131c608458581f2389a2a6c0110b0a15345d294ad18ad02fe24a80bf0f392e9660c8b9317aa067c62596ab188d15362c280b9002216ec2e18ba518da5574a478d03090a341c68093c518561edc2a64d059a7657446914d01802202e46368d031a02341c2e1948f0b7612146828011291e5574686819b17562ea46848bb09a1b0044a47955d17d62fcc5f68d0988ca333a683cd032aba18f432384e09a0b2e9c0cd8be89a07523c604c5bb0b86150c6044d01802231b4a478c2f017230b42328c2d0b860044a4785bb090a5574618863d0c8e138461b8ccf89861532627c08124012e9605c80110b76170c2a18889174a30262439122974b16140088889174a15042a28c092aba2f4c6198c4f086200442a085450789313e6678d0f1a22313c85e93ac999f347420d87010f4a4eb46924c4f81c64d9a604c5410a8a2f4c6964ba59112150c23091230f6d22262a08545081e5a522c2c0b9002216ec2e18543174a16146278091259e121c89187b70c7a313c5f386470a8600442dd85c3017202449678487224613ac60480411112326e6968d1309963042444c5bb0b8602e4243863d11122fbc6968d1d18221fec4c5871303625aa437f86c719ee29dc9f68c8386f22dd2627c011189e31b6ade9200989f02e400885bb0b86150ca4784872246313c3dbc7b71a3e119468a4c4f802255742a191230c8e18f42708aeb185615360088523249e1532615cc2b1a4d153657883590a9930ae61584c3098a302a615cd110996303a575c1672add15362a0854315d22bac57885d50ca21a3440686f92e9e15322c2cba5008602e4008863d0b76170c32385410a86316c5eb8035178e121c629912301c6119c628911118ae557462a84e102c2130c5748aeb0a6a30245c981a718961a7457885d50ca24a8440686f90a9a160c2c291ca981315042a28091089e4b04acd4be7809a045c2ca4bc7a91e315a5d2c011110f0444900808102711ede233846b1a1d00460088d06840f4e440544011974a00445f385410a86302461595491a0a081c2029760840f081c6678d02840f00445f38c091856552464d8c6d00222f9c6798bc71a12119c2dd848d0b86121c6828111189e037c31e86470a8615140a084e507de221c68093a70086150c2a387b10f6e47843869193028608740058217017a081c6414c0980222f9c9e28c08999f147c6864c099a1248cc6828c092eba0434686851f1a06100407694b52aee09640cc86ab2d5e333a64dc01119362f9a919c51b1a19139e31e8647009a0144273520380964b9a8f5c10f22b5342e17390e099e7012cba34cb78a861514aa84c9b82b631b69e28c08989f34240088be7007a16ec2e185430a8a1304bae84c31812340402695b907de590c8ad4011802232da5d2d4f1189d16562a385450076490a0f7c22d029f0a8c3f1414d8b8a16d413f40118b2a053464d93e3189e053c0af91eb0e5a1c141c7839119e6333c19a81ef04e60334636836505ce1f9c008812c83df053464d93e3189e03ac0a785950e0a47742e285b5174a02a4005975904fd05360f7814d029e48cc627414fa3d607bc0d08ba52732341a0a6d1eb0b2a) (ReplayFast.packedGroup 6 0x2f1c0f78c8703b6012c01d808f22b6041c02d805d01b6191c32482a717a654a45d28c0d024244540f88d1f08161cac68d870d098a050a39fc14701da32ea0a3c0df028e126c5e1823904d6192431a826d19b5051e0a3817f88f22a620a3c49b028e4e640258be70076023c8ad8107147e05fc3ce8c1082ff18f43238be709d6126c02581790076023c8ad81ef01b6467c06a8185273e2dd40bf8c8b1a5e1594689417f893609ac00583af0a862a7ca4685410a862cfc5ab83770cd60b5c1984147809600ec047915b093607bc51f826b00a6036c31e86490a8620ac0a3919f01aa0a1c15388010e7e2a640bf878d273e318c6378c6b135a2dd20bfc1070016150c5fd8bff1802302cb8981db07424fdc54f817f0e712a662a185451de11e36005873f0a96023c06d814701aa126c8cf804b0076456c0f7863d0a82150c5e8814b273e32dc5ba8a990f1a2fcc5ed8b9917d11e36047919f0c7a036c06a939f16ea002c2a5804b0076456c08381ef0a82150c3c682e904da33946408cd31733474c2b28b56953309b45ec478d80b601742a0812d0e061c2438c87312a2e07cc60e8c8d001a474c0c1473f8936023c415804b0076456c08381ef147e09ac02d8c15191e30e463b8bd117ea065439f812d0e121cc49a241479056012c01d808f22b6041c24d81ef147e09ac029805b00ba002c01c8479028e345c60a8c8f187231dc1d08bd103b62fd40ca873f025a1c0c38486cd0e6243ca39fcbf504d631dc174826d19d1051e24d826b011e20ac230847901b6051c0f7800b0c7a16ec2e286490a86307460d8bfb185a54ac0ed8bd30aca1e34363834518522a7c39f8b7506f24fda0a3c49b04d628fc047804b0076456c083882b08c211e454c86490c7a07bc06d800b075e16ec2e2854317562f4c363834517322dd406881472caa152cb638c6b135b1594626414788f2012c01d808f22b618f43238541135a143c4d284e1028e0b2c8e14bd3837e0a9c0684baba7d630425ccc49b04d628fc047804b0076456c083882b08c211e454c86490c7a07bc0e5805b0b76171436381c3068a2dd45e88b9917d23214637819517561cc4384812d05d209b46694baba7e2002a5ccc04b0076023c8ad8107093607bc135805300b6017c00583a117322f6c0ca8c9117561c0c3c283cf098614946444bab83de09ac631804b0076023c8ad8107025a0ba41368c809733002c1d085430aca54ac54f878702fe0ddc635417f801600e42a0854303b6152c367817f16ad2a66324849b03de014c00580390b8a15042a18c8d18ea30dc6098d151a6e076c1d0854b0aca54ac4da8b570f0e06fc367834502fe2a6251fc4172d3d20ae047804b0076456c08393eb1055221e1d083ce9057126c0f780db19161e7406a82a7062233da3cec14100b6017c005846108f2326c689814307421c4c3c483ce893703ac07697511732327c04793eb194112160859510829b0fd48c9401187f2464a005c0112aba004400584132d3e0044242800b082615042a283c1089e17142da94950b2d002e005882b0f3a0532142cc7b04d6309a0a6c00b050a088c24d882b029a221cb64882a910f018402e8bdb172e309ca3e82e7034228fa142c49b0016018402e882b029a2fd4142947d05ce0be467481a3110e2ecc51fca3f26a92ea607a94fe910f20ac005879d850a09acb648c7a8937002c41594e5050b5b24613400b90560044242948f26be05342a085450936346c0058bd302de2eac9cd8c31050a4f14607400b89362f84688882b18e605340088485291e346c0768d2926be15042a294ef17da00d49e186e30de61c141e28431089e002c5d5449b802215042a28d1900221214a47814d18661214008948f26be20ac4438be1197a31cc0a68163197e337c3ce8ba90dc6019c8ee87a51972126c5f496131859126ea478d0929ca05bc9008c4f273601f4041849b08ca306c5dd860f183e07bc1678c1d050e4f62684cbeb08c62fca5d4cc73029a058c3ce80670f4a2ea266fd4ad002132fe2428011291e4d7c4158be118e605340b185410a8a00d4371806723ba1c143d2800b17a62ea6008948f17522e9caa18bb0801720ac0a68011034202ac005812d05ce53249004cbd98e605340b18011291e01042a0854524020f140378081089e2bfc3ce86e300ce47743d284951a1e2ea465c8c4f185e0684055811b21d62f242639503181932e60cb957c8f3b00d401b80330f3a2e32639d6c91a4d2e760ca8b9c9867036c5e38aff011e566a5f0cc330021221e008854128d205340088485291e3484076816326be345c0248be1176600cc443947497c30044a568484973b042ca4f482b802212145f0882b0a8215141e2844f17392f862e285b50a86151c6618229044e088c6498c6518fa09a4652482b829a32f40088485291e4d7c4158887029a039400885410a8a0f14a3484311a12345a443c14d002206840cb8bf5110e30e2415c14d002220ac0d0819717c2221c611482b802205340728033197a30cc4158cb8989f2fac9cd8c2e98671504a344889847a4652242c011090a103c9004485802215042a285b5090a170caaa479d972a53945ce4485829a0044444848501da3472242d12f1a5e522c00884850a8251a48978889029a34bc3ce8c33032a2fba3cecbe729461e7469294ef26be2fbc01a81a319be)))) (q (q (ReplayFast.packedGroup 6 0x4ac3e8972911011f462f1832700e200ec01f80750a121f4441745b18cfe16c2430c59f0d92096444e459f904a45ec2cf832700e201d4167803f10c2457c43c4861904a167c40b90c70ffa2134438485d83363bd22cfc59f117920a60ee90d28da70b549c245dd82fa218a2cfc85d0da617742cf83271052216c1bb92a28bbb193c32986510bba224a42ec6d310b30c9c038803b007e01d42f28251105f0b3c13f46d38da620a61b988292546167a414c65311311b4e2cf832710ba1b4c4304825864e21a22cfc8951052167c436835705a61d54417459f86e219ac329832700e601c403a80770b3e0b4c42c9337104920a63358653064e26943ce885b266e20a24d2c6531349177601f80410bba15824d2c66b069a5b7a4c0d0b70e9d22b67f384331b2921ce0228bd48da71f6cb814327864e2264329803b007e093414c85d10da65c0c3468881068e514a369c2990fb61b4a426c3632b690c9e45e86d3007600fc1268299064e178c13f85eb068e0b048e0482b897241f2401c2bb224e0ad2400c5eb2e5d1f5e01d80411b92421421990a48f3b0b6c8ab46598a7219623c6c5d10d211cfe28d86be8e730d34b7747319c9a593477246d38da622fa38dcd531c8a065c71c46d38da64f5c42646d384b222622edc873093621ea103c08901ba081cb8c456587d213aa24dc65d0bb50c9e12685e329ed0afe027804b0b9216fc15f42e98a963f3cb834255830a0b8c86241f181ee102423c951b07d107be9a081dd05fd051e341868706c904d62eb87d680bb017483b846520dd0176235846720d9014e04482072ad50056064801517fa051c00583af0b8616d42b28c0d01c62ee4ab084550a46305a00ac01503e200540a380db00a607bc09a817300ba00ec681910480bb536402e41ef80160ebc2e185b508aa558468e80e31799076e066850a826b014c00a814700160ebc3248635026a09ac185851d0a4609b46588bf7148d04d60298015028e00ec06d805d011e340c9c480d10c7a16ec2e185b50a86151428e8255090246dc1f54053828e0054029813501b600942da85c300160ebc05b84550a46331a09ac16d0c9218d40bf813b00ba09ac136830681770cf40c84053802a014c9fc405da9ba2f040718c9e80a7005406d8147004a1714a7296ab2d3635a200ac1470192191c32482e9026a03241748c19021a07bc0648c19028e00ec06d817f177a03840468c4304d628fc61f974b002a014465b840929421f0c62340158016032462883a118ba014c02e803918825bcc0ed80150d9e1e3c39c952b0176082a174c0c9028e0c9c1748c52864f032406d80e301de2ef462194ff1a190ba69cc8c5683df03240a3802527d6315a09acc5301c603bc5de8c4302fe09ac136812103de192431a8307026a53620f7d487188d05fe01d85470a8a480a0a3c17f0192051c0f785270a32315a0f7c0e90192314c2948d22828f18f432384e502fe03241748147064e126c0f78bfd0acb1484608449b98aa1484692432780160ebc2e185b508ba148428f8c5e83df039c06e80c900b6017c00585410a8607c45de8c4318a228fc0f783a1098e5bcc1e98abb167e1e141d987b109dd07c629585211a65051e174817f01ce037407480c900160ebc2dd85c30b6a11646298c0d1792327c68d81ef03e2347c240814683e3321c0db81f0828f017c06d8147249a30ba174c17f01ce0374074805f00160ebc31e85c30c92190c2da85430a8a18d465b83ef075211646068bc9193e346c68f84c505d2051c6178cf326862faa174c5c30a8615148c192ee82ff03245c98bb50a462eb20a3c4c50016150408694b5134a0ecc4c040c980be002c07280df0936051c57f8b8b147e07bc5d98b9702fe2e9c1d0856501922e3c1748b91021a0c9c1e993dd29490c9e0bf8ba709962ec2174c00b02fe2e9c1d08cf3171a2ec42658183ab521fea064c0e5028e126c57f8a3f1766037c5c581ef172e05fc5d385650306012ca8180c88307002c2a08543007e0ba445640c9828e039424d80df171607bc5cb8aff147e2ecc0bf8ba70aca012c005863d0c8e171432485410a862e440c1803d02ca03245d08343153e0c9c5d181bf2ab213848e18233136a0ba62a58b948193060c01e8bd1028e039424d80df171607bc5cb8aff147e2ecc0bf8ba70aca002c2a0854304d22e542a580c9037e26d2064c63d0b76171432485410a862e8c1a28a9f136a03243638c831425060e07281471722126c06f8b8b03de2e5c57f8a3f176605fc5d3856501b618f42dd85c50c92150c174826903062f4c5d18345153e1b1c6804183828e039424d80df171607bc5cb8b9503b6002c57f8a3f17662e34085819502fe2e9c2b283a100a6017c01c8087002a1b4c3c7871b2a560f4c0c1850d17610ba65c88b8d032a07bc5cb8a3f17661714324863517420d0c17480250e622e8c0df926b26fe0c1c65888c48e63150c1938a9f118e15940658a99174d0ba60f78b97147e2ecc025854317a62e8c1938829153e231c8ad8565029632dc5d341f1862233d20a3c0ed028e002c24d826b18e207c42a58d210a86200c65d41f181da126c135814718e22f1c0f78c87009600ec047915b020e09b466b805b0e7e33d40f887310e120c446068be717a22f645f582e9025907c60ed805d03e11cfe24d873f047203b4135814718e2) (ReplayFast.packedGroup 6 0x4c0a0d5c897116a22ec45383170a120a649de886f0cb600e40d58bd51b1a1eac45786f90e810c5e45a88bb114e1b042f885e3006600dc43f8317084222bc32e81ab1b1a438c28d92790532579c450843b09c6446432d93c5128621ba360c259260221bc32d86c110fe10ec14c46c18d4e06ae1a38361035510ee01980390842174c21d8bd4835720d40d588768ae31b043c841ab806600d40be8be10ae206aa5f6c37128651d0632b874097d300cc01c841f0ba6123c21b4be583a60754042471f806600e498d45718e3e12ac3d4857097c3188430f8033006a05f40d594990e392f5625585708fa71a44895970e8a9f175490c87d3006e00e4328854e97a3086410d8083005e0fa23cbc66d079a17cc2868423095a1e5c2364017802e2f425e9c01723852f2600b96a8978f005c68149bd802e26f25e1c0172e011fde00b87f69783005c8174bb3802e43a25d8c017211d2eae00b8fd4974f005c93a47c3802e1f0a5d2c01728fd2e8e00b93309743005c86c4b99802e48da5cbc017269d2e5600b92349727005c8b047f3802e1fca5c8c01722f12e3e00b9166971b005c8ad4b8b802e44225abc01722152cfe00b8f7c95ff005c8724031802e00c2042c017010926962fc89a48f2b364c7f684331fc90dee1bd879495771a14b5342158c0a17f410a4a99aa121a92509c017082a46c20a6c049029926d633f929085d3089c17443318cd20cc24d6c03717c9175e2eb964a934b19a4a8546618cfe198232fc6530cbd268e0ee913a8ed7123c3b549058d0e4aaa170c5bf05c1230632a8ffe917f1aacba143178bae0c5a2d2c65b0b4922f632992ae9173175ca17486582b22192424c0f71091221e1f98886916f0654a5548b38a1257ba458c5eb2e7122b606e9718914b077495d489d83ba3f5a183c1dd060d0c360ee830c86130774184466383ba198a44cc1af28a122560af89049127181c978488b8cf63e12442c3f927dd22062ef92e890fb19dca1f44938bda124a43dc1dd284d21e633f96448c1719fc305487586e256da438c04f2a0121b6a79800a90d7174cb1a4869802e106411d91da90cb0424096414d81da05323e8c4330fa1218e0ac81090996003ca6a4861822e50ec937403d802e01441f3917900790c2e0ee830a90bf023cac8485b802e55d242cc4cb2aed07be0b881ee879f037c667400f8dfe1e248f9800f079d05be0b7927a90a308d417e944b27bd213601980dd0dad212623c80d2906710c41cf83be906302dc13880928f47045c0dd87a2905f01f403d8598904b033c303837d24e1208e00b86070cee0f942bf96fb2a3e08448bc9235029613aa3f6c65316391f5e28989a28fa3039465c479d87f6100c838476b883e17b423647698202389a2fdc28d05163eba2eecdf91bde0a2470945a19cfa06846d7459f805200b40c84351988a3d32193d345238a54c2191c15d20590a3e0ee82df061907860ae814280ef1da48d786dd102214142d0869080eb178c13d828103c2080a039c3911bfa0a2c7cf40719bc23ca41458f2e80834b2401fc76b200100f61f393af07d615b4243401d81c61194061401ba0ba36cc2199056802f0c9c01e801b002e219200dc01d064e00f442d82d7007e006c1a685d50ca24a2c2ee8822802f005c02092b2807f0074193803d06d2216a01ec03d003a21e201ec041002e4acc4589593003500eeb9187ec803b1e7400b401b802e00fc02092b3117200fc193886b058600fc459832700e201d403b859b059e00fc03a83270036084c435859f1182586445b858304123e6a00bc01711020c9c0388075059e00fc42c87d0802f007441780170b3e0964442401d864e01c401d804100ea007401e82cf115900f641780171116007403880770862129c41880750c1e1f5c94c8598803b20bc00b888b064e217c1618071064e01d4167882f00e201dc21884a71fe1005e412803d00e60d9c147807100ee20bc21884a71062005c19380d500760074020874d07d201742198d4908c6350a147c367106220bc193801b003a01d403b846708ca0a443a6821507d23ed2039c323007a00fc45c85d9106221c401d804106a221d4039846710920e046da843320b101ce00b8071064e20bc06a807310620e0442440738076010470884331a8100f60388077105e10c42538017064e03540398075007a0c64701403d864600fc45c85d910e2195433d807100ee20bc21884a7109200f4146828f106617ec402924090670c9c0388075059e327201ec03f117217640388077105e10c4253883110e200f401d835110ea0e044198db120be39fc0d0905d0a463d7a191c07100ee20bc21884a7091e0c9c038807506460b3c1618fc2864701cc03a8322906f172422c482f905e20c62cf88be905f0c9c434882f05860a62417c871007e0c9c039807100ea0b3c417886b117220c418c836f1f7e0e04a90887a906300fc428882f85320c9c43488712782204436f880d0f8e174403a807306460d5c1938071059e118401e803b00823e5cb2f84031cba3f046c5839d034210cc0af87288fa30d947d04689895a1412337c3690cdd176e2f186a2852b091414a449b841244da02ec05d1c32386c2318e16807f126c4178893093620bc45288310fa221f424d832710ca1a24038803f00ea0b3c8af96270bb520be41b8861007a010444c884d10e2)) (q (ReplayFast.packedGroup 6 0x45c42424f358c1e45c2797cba706153ca6ab281c69e4f173c7bc4b6f96de3c9c723ce471e853c9e1c78fc69e3f181415c4f158b6e4c9a76aced51e853bc61ff83f920d93b56807838d20053b1e0b595649aa7354c72e4ebfae6a2df275bca9f151e29fc3cb8a969bdb012402380431bd93ace7238f709d0f10648c84e2fa4a210647174d57806a00e40198d569ae335c47434ead8b161e74755d08b07e641e268ac0491a2936466c88e429d530e3c80a4e57843a0864680409b81ea318c16580d101ae00a404d83eb286936e672b815b1d6e183c7634d8f9b72363a6b8c0eb1ae13a1e6b880ef01ce35e2712c4830816389273fc097090d2dbe7f090650c1e41722e7c5cf136d1e761fa879c8b17162c2c38b6e9cf30c447d24e7186223ca2736c03500723a1a733c5b91fb1395e0ad8ebe9cab04845c64e4f81da01140ad8129280d342e078808f1a164e22723cf370c1e3de2722c0f1011e4e2406a8d5b273d39061618953091e25426e8c0451ba138e680183911f8538be2cc8591046e5982712c603090e120c21583ea9c4303b40e887250e4e1b9c0a6879c9bc301146f04e1b88d6407a70cc0eb01da3fba6a1c0eb1a8538363a6860524c534867068e4a8e131c24439cd211a851c2638488729aa70e3c7334d0d82be354a242ce61090a3bca384c7091eda3ab47258d0d1ee51c2630787089a4303bc6904dbb845208947088f8a9b7336ec3078db89c2f01240228ed48e131c241fa8f6e9c2351c46804e0d9c82183c7284df79e5e183c7a54def874e0f9a426c84d23c203026f2d01b044e3e1a6f0c049008e3aca6e8c047008637426efcf89044e40da6eec04f045a02126e5c48d1ece100c1fa953d1edd36d673682271ca936c611382231efd36ae0b090329b2703a406e8e2490e739047938f3b044621ca0c9c097037a064a6a4c0ed1a9136460af81591d55318e0258c629b173bd46ca87d11fcd361e32886929aef35dc85283f9211935de20183f5212d35d606e80e91bed35ce1198239060935c66b880e501da36426b8cd7101d23cd26a2cb9121bd34de69b8ddf01ba35c269ecd451ae603a40718d3c9ae735e406e8de49a8b039407680df1a89356e36586b9038521ce79a8f3b1d52100c4394d5589da39346a981d10e4247846aa8dcb0112030c5ce84671abd355605e8dcc9aa7056c7174d4f8706071a6a6c04b01e202126a4c0df1c49350e9b593651bed35061198239061534de07280df1a7d349e80683911e9934860708de49a3f014420380849a330434a5b4d178d0a054435c94109a2b010c6ea4d1181c2039c69e413382be44840994d0d87f221ca685d39f01a900460248010973b358c6ac85251ab51c2672888731d610ed60af93e1173a1c24004877f076934263fd933307a9221e2da85c308b1106e232841b2812221a681c04700863772680cd01045208847d34d019f2a088c7e54cfb9f5208847e64cf785424c7a12ec25d006133d65e095e68fff1c6c0d287fe99e706740cf8d4c8e3735d438d4ce5832e06546b1486388d6218a66fc3f508c6218a66bd0a11b8e10cc8404cd39c5a119c2318e2090bb21746ca48a7844a4b3217ac8a705ea07ac65f863904020a6449c92e510361be49fd890925e6248a453c94b0d920bd43208639114e1a92667c6c9260132fe16d88fa997b1644206912328a932ee1d191189973174c3e38793086a5bdc3084ca18cb64c6264fcb8f228d3276a2286030c7a45ca42dc1730202216a64dc24d193315042ef85ca991f0774b514c8d8c024be2645c111265d321e0ae84c709e52f4e0258bd2990b0fd4aad4c8382c2058c7214c7b88ca106ca0483d098ef10140b186e898eb113c9cb4c7383ba4ab22cec3591c1a20142ce4c718d62525a198c17d066131be7b08e81032a3c220f2c1e5042d31ae2da86a2978746944be40c5818a2f0a631c0f5010928de2f58a368d5b0b4c33586ac98af069c0d28e4e982b128424f8084891716dc2d9804b00a2122a488c50f0a2224422d3c5a71aee3d3c0d38e468b4f169c0d18c1498a336ac73c81a11eb1313e320833c97ff13145ff4c4d9dea3c543078f1e988b033ca3b4c418b7216cc8e34c3f82fa436a189c66b062530deaa2954703212e6e3a7831b173530ce0ee82db06be33ea616c355238130a61a786d28b4f169c7384c1f99324b9260ec1a31b01306e1718185067d305e6c381a51e51305672381a51aa92c460d38d72942f0dc4335834d05ae21d4a3d8805283518be32d82d50c5d1d2e11b823d06151d261b6914321924c822f8c5f10bd6285a397c24f16210036070874b0e921cbc8f087e7001a02f2609c24d2de1304611c823504f5303e22383be84cb03f41328c0b8126444a5ffc15d09e647bc0f04bfb81d2569230dc37121722af22cec6910d1e167430d918a97c31f0cadd4bd587024b0a4a1c1c326ee0702316c233060d0cae316832a915f5894b0448a78b661afa43fc36b10fd2286122834d0bde0b0c2e892d50ece2034b7a88978c424a9243fc34d267521de1b5834d0fa921be1a6962f235e01dc408861f0d1d1f562e882c3240e1a423d5c67f2e110eb621383ac8e8300cc01b8039006a39646a7844f1cad1c7e2ec871e8d8314348c5443b869a0db48a18817218e1b64347862121990c5e1b587d4835706ac4538835112e194c5ea87a91016) (q (ReplayFast.packedGroup 6 0xd7410141938266544c294879b1af2146c29285290266080449d84e90d0a064a3cdc51b0a4a14a40998201127613a4a89868502d632fc0c9c2631d66064c1944201882208040b584fa89d3020c3cd41938d92149434286ab1826177c331860b0ce61d349cf84e9023e064c2438e9498271aac13f855d182658643054cf780de01ac27d4cbf8c0a1aec301968492771b2434286ab0b6e16fc7598329112a198c305867309d2575a44ac5bf0b6e4b742ac8489ae8a18c436343299b8a427c857907f112a3a72100c5290a4a04cca8984112cce56041df95d522c650d496e85df0d925d142cf967b2d0904cea8986c90a52149428d8685026609b4133827904021064acc88c509f619cc8ec85fd0e9a05c40b58489210624ec6858099230a32fc6a186ab065132fe7cf8f368913080446281330d0a09e42fe80932a2602da100c13304da1b24294851b0d0a1aac1008cbf091207bc9e296ab0d7219cc6ad860b1d523c9a244c6c90266080465f827904ce09cc2448c8f0c821fa41854c8f8d92198ca8985290a361a143558c8f0d76345c2288aa10aea02646a94c8f8a52146c35595250e9a342c30581c519ed12263648133040232fc13c826704e609b41b284890c821ae4b3944898fd214a4292851b0d5612240b58c8f0d760e048b985751aa7182c67bcd9111a9323e75881c311a912263f486c90cc614a4292851b0d5613ec2089287192e36ec30585bf1b22122468b8c8e997f09e413382730d0a4b749fa855d06ca18e422886bb2ce50806099827904e609b41004489a6c213eca31808307e212240a8802b042e3acc70c8cbf28ea057c6a94cbf8092011c7db4489a6c21222647d3610a52149428d84fb28c628841f894c90c1636ec244cd0d1d6638640e887251c2e1b9a100d5130a52149428d86850d56558410080b70aba024c30286bb0bfa180c0e2860b1ff2390484f420188220efc27d8029091104ce36481330c62077433185df0402154c1b2825125ea3dfc13f42018d9204cc28d81dd0c7218c4294852504012b6e6808de10dcd0eae01c80331b1d080634281ef06ca59cc97a838106ce3dfc77d41338d92149428d81330c821ae433988c507564fa422d8457068a109c2089461078608041b248c5883216643cdc07f09f50eae09987e90a361ae435b86c90a520eaa305c25929710eae32086850756098c7c593c503861216af888d4875719cc32086850b920d141b295f52be2522481b41338a52149428d868503de04cc2f293e927aa116c53484570d8e109c2088d17078613ec03f8079013248b469e83ab0b324ec41708cf704fd0eae36485290a4a146c355857525ba57641b292f51d660ca612c848512a904ce28d85290a4a04cc2d985c10c0a1aec2fe8f7f04fe3a1c9328b6e82671a1436486c7118a345c1b28133083213ec03f93090b3232d495995f5005e5604a3341338d920d9436383670d0a07bc29485250a360d1c96e966702660eac3058d711e2a3acc8bb8e3509f605dc194460b8c163dfa1d5c2e704d2098c17c8c8f1ae23acc68683ab1c6a0744083872323ba1c140968e8b1d2602bc6ae41338d920d94363868503de14a4292851b068e1aac3cd8adb273e093409985cb04de3acc71a88cd84b22332099c24d050e4b7417385290a4a146c35585b71e2a15d416582a7279634f47938e351aaa09640994adb8d8e14a4292851b1efe35c47598e3525ba0d9c36485290a360ca43f4c17715b64f2a194c2e71a1a0c2c6ef81d105a232fc391832923ba1cb412587e9015236123cdc68504c61b241b2879b191d231636383670d9214a428d868506ba4bd42748f6106363d1c71a88c49eff4bbc98f84fa9e5f1a147c386c69d2b4a1c7bf85789277099c13c85cb012609cc21381ef1e5e0d9249ac38f202508560ef82148c170a8415396191c490ca656583290ece46bc4088691126a242c49d860b124939ee137920e9b7736ec7c182271f9538d674a8e3d032e3572242c2c3090935e630286bb0c065594b424d67a21a575a679c5d10fa51ffe72581a71af11c6e3ff871b19e6359c71a497b86960d644bd4dada6e236b40d08e7a9ab3068c0d28d5891fb0d5c47e4d61832a065c6b04fa58bbe515272ece5d0722399211dc23b18c53e8618c8b6e9f3f0b0c4af4efb86363bec462c8c511b93e6eb7580b69f2f3cd471c4f3b834a35aa6bdcf571af6067c77248c591ae555c4624efba2e23cec3078efa8bf717ec2ee4f95a236080a75bc7391d6e0d641ab88e09c7338e47a14f359e6a3db27c5c30b1f15079611681e49f1759cc1b24f87823e0cd4b474f859eda23527bfd61907ce00bc1094f7da0160e447e54f738702062a7accf591ef13dbe64b80b69e0739d40ca8f029edb3de482681a31d393cc6798860f1ea93d8e2db92ca953716ccb5a475395362522217c42f0ea606940d18d5c885f39342178d7a9ca30e040e34d7f9eb639440d38d7e9eb341340d28dc49d6345c46c8860f1eb23d0a6c8cf791e36065474e4575a50e15d2686cd0d1b2139c67b18e711d613cee79d8e511afe066c773427588160fb2131c26304e9345e0b58d169ec305c492e40998d761a140e0838301320352754cea90b223f2a6f7cea91f9515d634296190af237bc2ba4f5f9f8e3aa47acc60f1e9f0e3c807445b8bca116a79dce951d3900ee01d8616890b) (ReplayFast.packedGroup 6 0xf3a3cbcea30c1e3a5a150c8cb05422344467879711a5024e05b8279012523268508ffb0c1e42ca44ace630c1e3a8a398ce350e6120dea678bea8bf73a7c7bd81951e3917766268693032a3a5a009c5fb0bba004c7f047099cc6065477a46b79d2636f40cd8f128d273dd479e4663804e48740c58b911cfd193e30181bd0702121c21681908c33378468094748c1706ec8ef45b98b7220da2cbcf431e9e3f0a2bcc5cf1f0915d66bd85751b52065c782457583323cea2abc23d279515466d68d7e85c306846b642a19196123c464425d8b6a170c22a409d9e623d6a04cd45718360972009c2911f31001e35582a105c2146c29486c9000e05c49cd93c509f610445508e4503820ca2003c51b05420b8434286ab000e180c9258aa10fd25574009940d04c209644fd82c31f8d001e292851b09d20b842f282a10166027404c80070832231498485970ce617f43a6857508b615442a993bf192d116e342811f1ee6575a003c7e9013a0a8417084e90132155c35d85750d721b2467b80070cc6116a2bad13523020e0c0c6445b8bca1a14a59811f08b64efc6b3400785c2179428d85250aea02642ab86bb05421a142a0800704d6098422896368aeb15e42ba928d1ccd001e1708685054202642ab86bb1332193c2748cf7013a52cc28d85251d8e1b2429485e50d5609d4003910d04b21a4a003c6b91a1602cc3558441277e07f43fb821704b238e43ce87091eda391c3078e5d0346001a2abc2e1054213a467b809d0fd21aac2ab826b226a0c148c086188aaf1d3429485250a361a1435594b30aae18c435b89990c1624ea2abc0b30d0a1b1c2e085bf2716325c44a855703fa047c3fb40998fd20b8429484e9054202d42f286ab133e1064462859709f61d340b580990651267e27482a10d56267c510913507060ca2510c2a1133e1ae436485290a4a146c17080b50bca0274510866314ca325caae8d1701323e5c46a4a6585c2179415085c90b86323a510c99f0d76149428d8cf705420b840598685133218dc31c8a211932325c12784110fee13ec0b5812094431a1415082e1133e1aec4cc863925ba1ae468585290a4a146c27485e5013a1aac2e493bf0aea0d0c0fe82171e3e096471c8f3511f62394a9088da933f14a4150809d0d56267c35b8d0b038a0ca24cfd33f0d561b1c32083090c33096430c4999a8de11049c7497f8c92191c72a445b8bca09dc22d929d171d225664b8411078600bc7ca859e8f370674772445b84064ea4017802b26e90b86150852505c205c4a31845b2ac2120a349cb15150a2cbc3498b1c88b70b840b884fb08320a849cd86c90a5202743cd8663112a1ae468587e90d7205c49cd852909d21aac22d8328912b1b24355889504b226644bf8997132a267c4c4959f24152256a2c81c28f374b749a042e185421494170951311290b86274951305421a141708419118a4c242cb85fd0f350b8635585290a3602741708a650d761ae45b781771442182c7b6825e96df544c1508b6f0af24edcab44b6f8542299435c82e10a52146c29284e9013a1aac3058b6f226a4e7c1944b6f9efa3aca532c2e10fd2299230cca850c32291a532c6ab0e9a182c294852509d20a8404e893b226a1814150809d0a4a14a4355874d0c1624ec13895130d0a1b1c31e95fe92773b546f78df685c30b8415095130a821a142ef86bb2bfd1c266f68d011c724d94686870928ea00d472e42e189d24b7474885290a36149415082e10c0a44d45b74895aac2180c7cd479b8bbe57fa2aec26319310b8634286c70c620b84a374489a77e121a22dc1c1273e345c89a94de85c3599c131938e8543027436486ab054205c427d9287273605c427d84190a52146c9a092dd2c1e182c7ac8259209a2dc449242a1813a14a428d86ab085e04ca12fc6ab02670964491409d8d5602742a18541118a146c3058d2e813b1b240999549013a09e4150874d1d8e231412f42a18d761ae4ba281dd1e5d097e3f4874d0266544caa4809d272e10c4139826d09d214a4292851b0d0a1aac12f940f2c2a383413a82191ebe0a8431893f50c1639c2150cde11a0234346908f4310e600d46e586e71ce21e8430784951e72118c799425f8a5204ccaa4874d2a2602749cb826704e609b4292851b0d0a1aac65f84512c6e182c6f78eb2813b33dc09995130a52149428d809d0bca4fa422d8a6908ae10445d2825f1efe122446286730e9a0a8417044898a3614942949513026633dc04e845708224fa42f28ba504be09a422d842707864f5436492dd09124fd212fc45708b6109c1e185e527d21a1413f93a30aae07f45c7811f0d722dba04ec4e902661b2404e8419118a4c243a6833504be4accba2432984b2267212fc74d0bfa19ccac083bf0afe00bca918a648403011468a41939c423bc4a3a409d826614a4292851b0d0a064c134826f04be3dfc302809d0b963b1c10082630aba0ca4355818d066a1d343cd43298a52146c355818d1ef20cd43a6860a84c71044aea42018d564e7c6a780cf0c6219cc1d293f50c160ca47bc419389d204cc29485250a36064c1008081031a0cd40c6835d1f4108060998193040214a4292851b0d5613ec131818d1d66094419a827f0e9a177c3cdc60b0651098e0bb879b0a52149428d868504c61aec5b7479b8266064c10084e90d923c5444a8027031a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb86003826308a605ac17083270c06518c9254453a7ae4b1a193c09b064e001c13185790c3209b40b581510c1609ac147811904c20d0c17086a7253213b49e48533091a114a30cd245258e3b1cb594579864e098c04d857901f605aca604579800e149c13182e102d61b14b7e95f288a73adc80642e181360c9c07d82e104c50c9e131816b283a001c94c88c511910b860b594a702a1098e04d8007064e098c170845308861fa47bf42e181360c9c00380fb016e09c413080951d723dfa131c619000e098c392809b064e03ec342800704c646ec31e86031061098e04d83270c320b84003929904c62314299844704da267c2bc47e9a48a0a7475c4263800e0c9c30c82630a651c9624e8532864f0b8404d800725321a141938725237618f4a078dc48e4b026c193851905c24e2400392990abb09d423bc4a113210c9e30c809b000e4a641938725082a157413a847708f2439cb0a80b68abb001c04d8619064e0b8494c86850e4a10542ae91bb0c0618f4a07923b21ce02da2aec725082a001c04d8619064e0b8494c9389094e23142ae47258c32001c29947098e123cf230cc09b01f205d417081d68943334c84a8e2c85c3001c9eb87e91efe001c6e5893b0136128430c93b5000e372c1709299118a4f5c327859f2e66142492d85331ed61576223855c8c9f0d94139830a85c34f5c1c082e11ca118666e584a1000e4f5c04d86850382012c7b5808f12fe180c21288948abb3a7c8598f7b1ff638ac76c90b12126363c075886283fb07f42b044a581c603bc6fd44a1813655846e5809b1ab60702214d39703810c9e07e853285c3554c7b540d39f763c7471583271f25026e06992c701a605ac0039299013623149eb8ec709d2544ca0e84fb0822115c22f851d0d8a06fc1678d3d0bba1a4c4698d490f2d034e0698007013610a417084a109d23dfc284918f031a0e143208ba50541128621480d3000e59e446a42e1800e4a6446280d308520b8446a442981a605d481080d7800e3722069c00727ae3dfc25080d301ae001c9eb92990136231421485191ae21a4c46984e91b2207449e582190e461c948ee864e88534f5c299849d094a0354b42802908520e04b6c893b0aba17849398d988abb0d942f292dd1b31128606b80072532231417040d381ae001c9eb929901362314b0a827505c2034c28c84e927962dc2069c0d7000e14cc246929901362314170961504ea080465f93d709da13a4b6b96d90432055c6808f4d094251d4069903c894300d40198b9c85c3355428c967881af149c00393d72532026c462851d27aa4fa435f86c50c6219041c0971f03aa23241678d4104660d94a2940d38b0e250204dc007253237bc06980d72aa6026c28c8df71efe463c0c6873111a9026e71282a725de4c7c04d4263882a452a06bc685000e4a6446280d31efe1814922829d231e37bc1c2863104c637dc276818d01ad0a8638d88d484c71574a374189933249148dc40d785c20a82069c0d30a3237dc6f7800701ae098c2508619031249ba30cc5fb11a9098e069851901ae001c6fb8def2dae5b640ab955312764ae42fd88cb1ef5035e06985191bee37bc00384ed01ad06268c7818c81af4a646a940d39bde4b1c0039299118a001c6f78df71c32034c94c84e92a26035cb998029005a03448c786930f2e057c4698189295e313206bd3cb0d261e5c0af88d3006635548dd863d0c62180caa98d7125321a1424085b704c643d42ac82af1d5a1862069c00725322314003929904ea37bc6fb8e191ae21a4c46987971aaa00cc0af84e92a26034c06b8029248a0abcb0593cb1a0235fa70cc007253223140038df71aaa4a647128def09da0a8270bc0e701d23fc26fbc51d1bed36b66d686c29aeb039c6ba4df78a4e05d46f780072532075c810882f119137be00384e9279637bc28c90389bdf001c94c93d709d208644628f7f279634046e5951311a61e5c6b886931aaa00cc0af8d491d8e37bcaa981bd1c4937be13a96851bc20e040c9859f2c1535260af81d10e4647746f7464f800e1a4c3cb815f00664a646fb8ec71a9209d4b999553005a193a6fbc6931bdf53b46264dcb800e4f5c7bf8dc9a5322314293851d119116862d08f5c9b8b14647124dbf8a4e06dc7124d559aaa1a4a609d20d19ca304c71f4dbd870259dc6d6c6c50c824c3a642c463190934de2e88fd1254932fe65f8d369ac706940d18d6296e308645b84d9182be056c7194d8f87fe0fe48394d8588d6388a6bfcde1032535eea0981c09af33c7474f819b1b8d35b68fd93489acf52540424d6184723a426aecba70619356ea89939696e31a4c4698d0100662dc26aac8d303421e5a6a9d679054135266bb8ada9a7f03a407780e31a7d350e0d08d949a4f033408f41939c4251d40c98eaa96e308046bb8b711a9251d268bc0b312fe225268ac19503463c1a44ac5e504ce172a2eec693189a17740ca88949a2317a42f7895a99ef5a5c5de4cbf81d6344264cc04b281e023c4bf4c8f833606746d74c1b8bca0a02609c1a11add2e961b2826927960c2a5b8c15b1d912dbe76d8ebb0c1e3b5a532c60f20d521ce6a1887294430c4480b499f84d658da4ccc2a7237124ee6938fcc8b9f173c85948d39b2a37243078dbe85c348342e78d6105c238fa468c64102411e5e3cb8e62919738ac7fd8f1d0586) (ReplayFast.packedGroup 6 0x108c75887c10f7e1e643ee87af08e211b42498809099e134430684910b124fcc3308c870dfa092c05e46c18ca21cd497f87d8887710ec3608a91167a2d541a98b4f1d5a437414b46c18d822cec57c8af10bee2a3c1bb866b1cfe1ad2360c6c1166e2a2c57683530ee91b062e886c1151245b453b46c186a61b043ba8b388d830d4c57383770cd605f4759443b88761b045868aab16da29ee7238eb094f343741b5965321851b068cd8b0b053217443e98b6a88d30da4b62443b88762a9c1a58af90d62525c5b4443b887611a42e885eb2e4a440c8ac8a7888d329ec54983590d8110ee1b683530cd24b8c2348af50bee10ea234c46922893ace2e885eb228a4a3c40b862129013ac62868e8a8c67194c3194ead900a1e32360c6690bee1b02450c36b11411f8616987e09d57190418e4ea98a1a4e52751c2c307290c5e1a582d785ae0c5a195c32b2c413a56256850d1d2a47d23f0c67104120dbc3f047d586d61f525f8c36917e108461088ba29d2f574cb074e958dba5ab22d5c65506b61a3444588050b56565205fc0e3017d26d640c881725d626d2749d0491d9a13148294981a35626046694e91895237123f8c4ad0fe216b634085ac9d1705f4ac74e87895a5b9273fd0c9052d1d8616b865b19a61d843a7431385ae4e1c1894bf185ae17441a9865522fa2fc49454e71819e5ba2733c5d50ca24a3a72ac4ad0081391e3e291af052d19e633c83a89c8b181caff4ce599ca484260ec1a7183939061b590fe9b8b196c6e24c4b97b2312a71ace7d1eba06547834e338e621a7438d4e119cba06547084e2da44a3cf2616c2c3185938560678e149c4b0d843b24e2386da520c3594e158c0e0c9c97d4ded86da50ca6e1cdc31eee3a6c13681a3209535f69e290d0853b0a741c34c579c2a3d22628cc5718a1357e6f6904e98af315c6be81a31abd388679481c4872f21d41cb484d8086213270cc5bd0b8e121a234c5d108d129965328fe2812722540494c4d8f2e31344694e159c2a4022443c00b075e221a6fbcdf71e8938561c88fc8825b05840964a1b94363f7c1c68fe29c233bbc1c88ef69bef40141c690109be3478c9b341fd8bbe07f26f7c423288d37b67bd81a31d3d326e3038c9a9bc303f49cb4dd980fa5bfa6e5c5eb22c93726b4589d293af5a2c4eb4dc585aa0d24b384dbf849e00c25d7cc59032e2eba6d9ce811e12066c6d949359e8e24d47e3420d841a0ae26ddc04b00a2120a3acc2090eb136e61c0970497db19ac5f64d99838e0cd40e04d9186d65bd23bad16b0d1e20143dd90b70ee9282e8bd8a0a9b1f09142d84d539aa639ba6c2c6012bad15ee1ef80308acb15ec2b2429d853a0aa42e5403b8ba200ea6bfce1505120a346f8418387ea060a63dc3f518f535c67418db703363c2a42ec85d1cc5359e95c91a10319349e0468d269ab70e841f983d29aa706846d14d439a86398a626c19b1899352608694a49a8f15f4304429585860a52693c0ed2a6d321e33f965887ef0fdc643416f822605ba3ebc5110fad334e1aa9328997f0564a0042e181f20b82607c40f181d218621396b0845706e4430421584560852635c5d32c81308606f81d0800705740014bf18caa5c725d5c03518412e96026917e8eab0d6c3aa4b9d8caa42725b8c07b042d114e5f8845318b12996532905e9227120c489848700a22eaa564c085174e1d2a4cfc1c72bd2045c0184999866a0e1a49bc0eb01da3fb2497c63518d51ade35b8467013524a619a864e9233167c1f4435186a23f32465c68306c2232a489c4831812134a479c40b07d1232e6938190918b38446dd48318d0e4bb23f4c7fb0e1e4774b40479b819a1a0c08f809106c206422aec55d1e2a42d21bdc5c903d22e421bac37b0f360dd4554479b86f6287a392c8f32a42238a30cc6191222244c28989288c3324bc49b850d1231182e9c4935d2ac2109434545798af2578a2e7c3af00160acc15684508af315e4288850f15dd15e657b85131671157678a827f0b8212022accaa12ac1035e06b8f1288ef3b74773860f1dc5114e0ca8c34820b04146b34327859a0b2c0424305860a0c9c72681991c790c9e18281a30f350c1673b8f57032a3c1217acfdb20a2183c82242e5860a0bd418441e799c2066461a41e383c60b940f3827c81af3bcc3078f1a814310b4050409b9b9a351c0cd8dd8800f001c04d8171064e035c229809b02e2180ca31924b0a15114e00380d7013605c427d8411253223148dd86310c0645dc2db85592aa65b5c6df85ce875703dc93741939ef6371c0cb8f1c831347e456440d7800e026c0b8941d2532035c0c981890ab90c9e980813e83274f5c7bf40d7800e4a6413a809b02e250740c9939b01ae4f14193938908ed0c9e9eb967c85c3529c9fc4193813605c427d8411283a001c94c88c509d209d446983ab01ae1a4c6b89549189a065c46a869325324f5c10c94591bc20c846dc8d010325098e6c290888137001c94c826305c2026caa992c7037e371204dc00704c6114c7bf800725322314003809b04c60c9c30c82e10a32114c7b588730c1631343cb86930af247b49a84579800e098c229809b1ed64a6413a816b064e0544015821b1bda1c94170851910e600b4aa087970af21a4a392c263000e026c19386190c160b8428c9299118a17722bccd01006a057c0c943278a3a)) (q (ReplayFast.packedGroup 6 0xd1c27484ad0b4a01060be80410d021d8451645a5895a05f40208a29156654844ee44e9963a1a04254876114b10b562d2818f02f616c42d682d50bc658b456c8509093a22cc534925b1b7614b427484112a9916c62d282590b5b2cc42d2c5a5031e05ec16a84ab02fa0a641a5836d2c46205c8d545a5831e05ec16a82990bd630fc58a403f8e924c84312803e85ab0a6458e82d5277a4c04284825906c6178c34185a50c0e1a2c126841d2bea2d6459c85eb0cd20db48a1881b0df21e4c91f8ac28b4b2ce42f5866906960db48a1881f0dbe3a8c50642d585aa2ce22c9d5130a5d0f2ea58939713a90cc6a899268862f292ca9089fe85ab2dac52c834b06da17ac334914318522064506875b049a470499c91fe82f7063c0bd82d50d924a6454f93d7152a29f4546970f0f821f7424d89da85ab0a640bd8aa902f60b5454684ad0a1e17ac881881722d247d453e42d5952a05ee0c7817b05321b2494c93d705aa0c5c198880716710c5e18b9301079606ac2498b14879727dca908a42862f27d4587894516310b56364929927ae0d2c4f68295160105ee0c782d502f62cc412c930082f70a6416a83170bd60774143836327f60f2c0bd834b0b6105ee2f58c3f02f62b0a1e5c5eb15ee30fc57742d585aa2cc45858b6b0663391cb1f42d585aa2bbc1988b392c7e293c1bcc7bf0ea21692198c5f70b590b5633482d5066212a452c8ded06f10cc65188a4105b317dc30a42d587960d3c16a83310cb6164c57b866906da0b64b7045938cd205f43f8433185aa0cc458d437986f228d21e5c3cb0c562d4a1e5c5eb0b260f2c30a8b388b5b185458743cb8bd60f2c61f862f14b10f2e28986690bd62c7475886dd103a0f2a2c9caef069616b21e5c36d0d690b66748881682f70d2c2e9836d0d5e0924125848f083e17ac334851322b2164c40d80430f262fa41e5817b05b2388a317c34f06da18ba315cb0b14f62daa30ac17d084614443ec45b1967215e40be862a8797456440d87c70f32144c334848f0ed61ef42c983cb058e495405e45ad8af231c457b437986960db49704317862e0a62196c25916590c5e4588379062e287c1a585ac862f0cb41a585090b6218541b58bdf2a42077418b4615848a1a045728b1708463ac43e087c526da46bc5928d8d068e58ca2d8cb2117be54840ee8a5c865b14241a5832c86f30de450f88b10f5e16c450684212c361f0436e8793103a185424785d71972285230ad6bf13cd16c64f289f513e6107c93c437991620de41a585b086f30d2c1bc82450c2a174c35786b115ed185655a861515851ac60be842105ae562230ac17d06f209144d288af15dd16c635885d30586277c2478a790fd618542c08a790f2209147e983af24a216c4b1385d716b516c659085b11649277e57d962715c91ebe4f08c3f13bd0c5e122831714ba1ebc529462b884618aa196d3bd065916c629c85b08d6309145588ac5157e05f425684230a1a39022d6c57913da281450686b11d150cb61bc85790ace435c40b817d218e1ff452c4317aa4228f216bc61d0b59063e0c7832d154d063e1968317031e1aac16b93d725b22d4412c9373163e2adc234c17d08d10b5e0c7832d06960b5c4fe4a119eba36bc0cb8f0693fb287414c88bf852a2df216bc8bf13fa0b5c59549d5adba30742d048a9a78a304a39acdc7209e069c74f418f865a063a306cebf1705063e5c38b69069605f40c7433186da0cc2234c3690081083e0e98be5064e083cb6d418f831e2d42196c317065a11a4306849d2c2a1aac14c8a85000e22a2306c4690d5618349eb825915091836234860c8d8313444e9460d86b20a6453a89db0c1a4c4a234c73525b21b0439a961501724b6423448a984b23ec4aa9446986a60a64234836913f609142f782c323fa484a39ac9d50e6a4e7c33283830e9a0d4c14c878d101a20143ee87bb21ba284474388a916be58a42f48179093e074cae74a11852e2b0a360c6c1053127561a982990f1a201486e829724262832330c36902fa39520c7c377031d0cb64ea832d169e2a942348b2c865b27541968aa889a30dbc751432d93aa466c18b85d1065a198459e432d865a4b642689313100a437414b8b6a89a31344562432d865a134450849d593aa285c5458371152617ce1ac850f0be5275e08b819093ab1744b93487593aa21d440249d58ba2507a45dc669151920563298a848b3b19a428784ad0b392026404968b13a92026334910313ad127e0678e15049a127ca1b8483040a397a196c353048a0dac19687d516cd0cb61a984ad02fa01dc1964807941a25145af47d9869618ae35891391c45188e8f3836d00ee2054895832a8b5b18a4311862b0b5a1412370c3590ee917ce370880688771d9c6c84317887617cc5538317160a2d3453d8b64862f0c5c1c1874d16a22c2445d8b6909262df218bc7d9062e281a3ecc317141e29ec4f747af895a05f475445f38be62a3439ac2990ba2198459c46c186a61f545024661852e469c95e45f38be60a642e8835914fa1f4c54a460d86de0b0c90345a9ae1e08242d445f388760a642e883530be60e0c3a6860d0fa62d7c3608bf116b229643c6880d0fba56c4404460d86a6134457b45f386a63ab41a987bb21ba484c506970f13d91346256817d00ee0a5a267d2e506965a42249c3cd0be619b429d84ad0a1a) (q (ReplayFast.packedGroup 6 0x11c402094450c820e04b39817907021aaca22863d0cca1904318874d0c06118464e831d0356082412183590d0e0a643c6880d100a1f743dd8247095a1a24800841d13c639ec89442478532281489488252bb208148ae8b408487298c5678293168908261ac86b5101a1f745af8299141a44a441295d9040a45745ac41ab85e2090c1238a2d053206ac4418208848f2b3492c8a2a84870d642ec84212626203440287930fba1eec38f90010a061a2431484af0962145c3e483930bea1eac12382430da20124023856a87271a245a242f186b20bc414c812714b10bc65ae925914a90a4e25682ec84df0104238803705261b2cb0692572c1e0df40d8826f091a12745c3866b143a17e4b45881b0f8e0bc45a68b652e5e2b52178cacb2cbd0a4e01b86cb08e20104b06835d2c1e06c4137849d06b2142c827426f8a6a583c1ae9549105222940ff93ca845b00b49fc4211a28a282a01bc037008208443658b51063640ec2878b6514b617ac11685d4842300dc5c342098bd20b4c1aa82c306de209c10485890b0e47fcae1875d0eb6091c3a3877305260e4c0e781cd05e1049e161836f04120e543ab91fe806f1b2c01b83590cd608442ce850704de049c526426f8cd60c6c02082110caa4b4c85f8805216e4cdc8d58a03045b0dc41be9016842329641ac8655042219ac1b89689166d084614c86690caa0d64093c3712d1100de14c804108e21b2c37c88110dbe0d6418d903b006e09bc26889d0806f09441ac900d16ea1a1c1be9129104a181c10882c110e208b40f282691cf6081410b90c51f1a10740ec8179006e049a137c31b198a0e7428042118bfe0944343825506fa44a4412887104de08421cec655101619ec3ad867105a61fe426495e506290bb63ef9276824f4b6423081270f1a2034405880510221f743a887bb0dbe1a24282850314a62d2430f86250a2e4df42f4849f0ad215ac69b87cb073a089c0ab814c824f2d844558a5d0d6a17a432a880b10220b4c8a68d370ea21b7c17582ed073a03b409391d08a0f1954527450194a6496450444ff84b227fa238c04109fe0e04b06850109fe01041c0874d0a26181412b918502f22da45a8829916122df425684230a1a17b423887c10a0d144e28084ff00820e043a68b5114da2c2450e87e116f9140627f80410702583402084ff0a264f5c28085ab0d56186a2d5d18502f246041a3939f0cca16aa289c4ff00820e04b06804109fe144c1c085f317aa36b4b3b834702f2199418d85ab0c56189c501462b940a496452745ab8b560a62313c36f202d16ae2e884ad0fa616ac51c45f3808213fc28986ab0be6186e12c8b148be70a642e884ad0c5617441c0874d14722c0429d866d1115144e1c0960d07021404506836f284114063558259163913fe02085130be6189c1be84ff2c1a1d5227fc0410c4e17cc28984ff05b643140bc85010c362bc2280c6270082144c2f984ff05b643140bc8af9095a37bc16d850089ff17cc2898af90d662bc427f8a508d67144c2f98af90082189cb958669095a28ec58285eb2d7e436c0bc90c505a226d457146278be6144c0208627170e5b4c57c875915e2281c1b986b3102e45a4b1c92808eb35b4c74b46278be6144c3138755961a29c45aa970f0f7e1d446698b328c4f17cc289862715e2294457c84ff86aa13fa313c5130be65b4c8d696d3147627bc6168b048be701042f9973b0a26189c5a98b0b2e1e1b7440786f9a5a629ba315c3590fa5189e28986e10b3a28cc9698805216e0dc48a88aec8be7144c36580410c4e17cc0208b0b08460d7492b960f02f218ac5a18359243220143dd85790a0518ae28691328c4f144c313862b14a62d3c9e0880b0ea2334c58b462b8c5628f4535835919e518ae74a89f124b22c1a313c5130b3a1b8451989e70caa19ac99b45138a262da22eaca0f16da30b45b245138a262daa238c3cd0f321f742388627226d144e02086cb0c5617541ac85128c5f17dc8a04513ac1a0d7492b836720a61d84289881729262cd22eac3592c1a495c1b3837d0ba918ae3158a5d05a61d54590462b8d9618bc3ac83670ec2205c36c86f90c56295a37cc6f90ec317dc8a7475986e25082317caf5146a19543ed96868c37369457c8abc8a0343140bc8af1095a2be428086dd103a2af22f9c3590eea583492b836706fa17cc4f38ae90bf219ac73345d595ce27a457985f90baa194431744ff88460b4c55e861b1032205c3a8916909fe187c176819525011be6b0388168d6b1e3456046b184b22ae2357c25915c918be334928e8c57230452c46158c020aea2d8d0e1220e01e4b42418faac24e5c03c8e208083063c0bd80410b4a16b636486030d7e4a6454f86650d8a0d9c9eb9301151a2a5433f84ad150a14ec4ed875914491696020817b031e2a3454a8aa90b4a1a2c20e92790bd60a622d2c8bb0a1e16b44ec8a830bf25a2c8b285a52c6229ca2d6c4ad0a1e22ec2f58809102e45a48fb85a52c6229d22d2c50f095a205c8b491f710321ea42d28a7511660ebc6508a248b4b2a0c4e98dc914460dcc161881f06aa4812274d6b713ae573a16ac6690a1e372a020c17b031e0b5430186c90d8a1afc9eb929906ce18c433284e92e3e1b24980930d068e2ce402089f30cde2c4a020c4ab008113a636486030d7e18c4b8f86650d8a0d9c9eb9301261a) (ReplayFast.packedGroup 6 0xc6c28244f386362dda22fc3550a010f6607d80cd2bfd07b609383d921c213cc0dd850703da0c6c10483bd84da24d20f6c50706ca142c28f851b09e6061c19b80230cea0f640dd86c70b761d340dc90e10292013418d81272cca1aac260825903da1644417936f0ad21cbc4cf8b95077a20c4270845f0aa62cfc1368741043a21cc2b741ed8e9a5994260854f224607b22a7c3470cea1b1c2e0874d2cca13042708b950b0e165c0f4826910e615e444d854f0e5e22422cbc21521da1d0443985788b0f01240218e0083db2f442b481ed04da09cc43993610af107b65e885691a7a355c2bc92ef04d20fa41cf857f190607b47a190291b6231da2bfcf451cd206846ce41ed9aae10043748de51b6a3c84a3281a103da360a2bcce570adf3f142cb8c830ad710043744569808e010c6f545078a0e144e18d8355200d141e1aa802307b213cc0dd81b921c20c6c09386ab0982146c28f8ed504b237dc641840109de40246fe87b108ce1cda279c3d921c20c6c09384f307020d94282c3550a073bdc73281951e7d14067088f3e89e7049c01186750e9a1b1c0e285c11a161c6c39883650a36147c1a291192246117c28543d9824e008c33a83d907021aec1b28355085a13cc28080910a061cfcb2d45038cea5c8427245018cea10b41aa83650636091a279c1c11a161c6a216c13f027a4d04a0b43d98636049c01196650cea1d340e185b1038e5a14685807d2cfe146c1044341880213ca093c6c9024e008c1a0834f8cea51141ec412780460d0433a9445024d0d06364834107020d3c01183d9acca1aac280842c86831b2401186750d8e17043a6831b069e599435594bd0a4614a421683d9035a06cc2808345068244f4009826d118514061cd82591492288c3ea8a4487b3008c33a86c70b821d34b32967f09c613941ec92ef17a2192c1a281af002510b612c89c887b30d941cd9006869f0d3c1c08126869f049c18d80230cea1b1c2df85c10e9a599435585230a5614a40ea83d9035a43840d9825b068a086c88c91232be609641a7808307d200a47b788c2869f0b3c009834f204d0f6633a85290a56148c18d86c70b7e16cc3a696650d5659fc27184e525de2f44887864b2ce606bc813801304b20d3e4ee89f9091e2792093c6c906360d3c1b28523200d008e093842d00460f6402044ff84a2178c54d8f630b951346161803a896309849ff44af833639da24fc6312ced11c66de8040885b008c3648126885739bc77f819b1b450f661b08bd487973dc434e8f54873b0c6c7a340378dfe55b2011c023006d0e6e1a58359144d008e01185a4872b066c74c434f86b60d3c55341ab808206ac1c086c92aa50e4e2f78d8e831f17dc28896930dba20748aa40238046063a149cd751a7e366a104ce6b1e8e06846cf418f86c209442f1927f031e438c8d0933d2bda0df40d881792bfa08241494331a72e3784a898534852707ac18d829304d624ea0c7c36104a249fc108833103f60e4c1be925f0c724fec0c783710b4d0e4e19881fb06c20944108927f0bc60e4c28493fb0c7259ac104915f0af2370a1c9d5fd0412063c62885a706e60e4a104d0ef06360d9c0de820904d6315c03883939402143c28889e6841319ac18d828105820824123876f06aa42dc51b914286630d84128831b24fe0334343918921f20d0c34a85230c8238cc7b58d7b263e15e462b41fb86c2148c0d887650c7259aa011c1ab008207ec01142f18dce1b5c37e86ed0186082c6f441fb86be07749fd82db0d0e09442f1960d21aa583c9de8aff037a06140c3851f03f636ec241803117460f6433c402383560104011836123424cf4af681b106620f2a149c31b16d6091c1aa8a2f149622e453042479b2e54cc79f42438386438471941e58366121a039c731066a4882011c361004601cc1be9129104a079492f40738046090c123807309fe17c4502972f13c501ce128836124fe0c6c108866b06e65a2c40f86df00e5091e128836124fe0c6c5b5866b0be20dc48a1881f0dbe01cc506424386c2142445993fb231246cc31c9289037a59aa039c36104a2178c121956100e6091c16080fb072a0e6c9cb8199034638da123c36122be43c403840738a465aec8c440238bc609441b080cd0d0e17fc2e5802304aa0df415f94571745008e2f1825106c21a1c84180cd0bfe172c2169507083a0c6c87780230d2a147c291927f1b7601cc108866b0526558405b826b090601ec62b95810a1e0bc41238a0485e301e43438dd90ade2d2ca098b91030a0702123d5a1048e05e49fe429386c2094433585e30d0e03342ff85cb083a38cc62881790a1e2814123d68b102e45a428284ab1629084612c8b3080e7094493f90ef063607dc33583710422206440f87510dbe090cab0826b00e2272c66989f480e301c40398e5d03463ef2121c281058208261cd8d51072907de12c8b20804717fc2a185e3221a10b4215836123121d946c681850c62008c018953b0afe07dcae241ab808209bc1c0960d024f09bc238804107025114320967302f206ac5b48127288a1994320863107021d3464e831d16fa2d4414c8ad7143a12b42f49129104a4004aec82050f821834a6b412787022da4a2286412ce605e4a2286650c820e043a68c9d063a0d1c1048a6d024e0a62104cb4716f62b4425682c306de4a5c80041ab84de)))) (q (q (ReplayFast.packedGroup 6 0x341c91881f1094e1a6c22e82b311290a0e0fc807109e507e6a58828303d214940388023085e0b44b0e802103f10b4601181e90a4a0a0c038842f1bc21274796843f024e451c16881bb06fa182433b84e50c6e4fec18b42d183d20a0c038842f04a206146f0844d024e141c3654283a96207a42928023024e0a0cba281bb066a138c168847314cd0b4601181e90a4a0a0c19a81bb09c610242cf97450d361a5c0a3812707d219dc2d58386850707a4292802300e257a4168831b03f2082204fc4e9013e1a2a0fcc59f1bc25874141849d094607e2168c127066e59ac36541f98cee052cb34414583f2051205dc64b096a02ea0f4c0710a5e07a418d93410411080626b84d283d3008c038852f2682049c10081e904da0c120f4c52f09ee13e407d8ddd04da4e5c130827104d61b2c3b28d8d0c6218dc31c909123ae07a41688507171e06ec64b94690c250b4627b802d0296536c1cd420180e214bc9a084f306360cb40de81bb069e0c5c0118071024e08046c687650c260e74011852f28d24d0417888731a1a130418797411a023db427f80451c72397420194f884030cb40de8873004601c4297934103763434048834f062e13e427b812709821a5c34d83352c3a167c1c38021020e09cc46582870cee135c10082d1272e0efcaee8dd926c22314813879d0dae478438694a51d8a4fb46e942d1816a021410e843110e61d04168826320690b4681382d12045098e1548262873b457c9df938b25f20e1a1cdc8b32be611542138564869f01c41ce432d80e224d218bc1270d950bc6b768eca85a30fd42af42a988c6119c70f41e383c6175484d83ff20e90a6e25c8fdc848712540f1c4010be9064697d9125056902c69c58488813b2e545d088d1006101c609380230b3a090cab085230d96146c34e86990d2a01c40a5809d037602449cb819100f603eca2b966b22be267c101911907c6579a04ec1270d96033403890e1004605240a581410d2a1a6434e86830a3e146c2ce82430a4655841cd81c501620df40e381e309be093434180cd2ac207140e3827d06fa0c6c22f831b1c220a6c9bc809d05310a6e01184c10ad20d2c51241c781f60aa4aff40b18d960e1c9fe8251068644640e395810ac24944af38b8501622f020e3c38704a20d0c88c95810c961904168831b0d961a0cab081c707b2179c14d83e50b2e15ba14dc31b04221414531829b1399071e439915f18ae384427f90ef2e82340c88b8f67013a0cb40e3851108be295a04ec4771a42067404e41c7a396320c7a24071824e1b2c34a86990d3a147c28d80230b3a090c2919561098207040e384e302f252c49cb958100fa01ec06d935701f60c5c1be915f21de01c433b95e70b32080c01783e908c2395c6e88d0d18ae38e427f8515069e0842038c02304861674a7481270a36558429181c1038e1b2c34e86990d2a138c18b837d272e03ec8af90ef26ae036c03d807d0122147c5cb81d91696166c6808dd1038252c4686802309c656040bc812718ae38e427f8515080615442b182f108ce37cc03885f70dc90bc620191cb0c1e01c4178456f8d5e0cb424786b08aa31304b3f821108c20d3e2f8834e8a2b3df47a544ff806a00e472e8e48869f100c03391cb0abe1db4a5c85150afe57e218bd4e9272e01ec141838727ce19dc12695e7040657f2141c0910b61090e2ce81270046148c365851b0d061a7434c869504860a0c026814b21c238cc0dd81871792515c27f82512cd6541c88c823319ea4ea2165c3710d5d0a0e12181270d961a74141825124fd0a0e2ce81270d96146c01184e304860c6c34a86990d3a147c2918e33069e34340c382cb06fa06f419d8d3d050643bc6e885510cee579c18b4551850643bc6e88d3d0636343401184e300a22e5c5a58317ab02355c14197410aa2100c18d90ef062e008c260856e8aff1b7440e91408adf0c6cadf857e862f088c60b82468597138c02894571d562e5a121c1270d961a74291824321c238cc0dd85a72b820dc412c429d86e20a6412c8317150d090e09386cb0d2a1a6434e851b0a46167401184e304860c6c09386cb019a008c27186831c664f9c14e86772bce15bc2d38387049a4bf41658203050515be2b78355048d0a769f384e300a213942d895d71726468c14e8a9a848752c4216813f027a090c0e08677010200b49bb83e88b3b049c2ce45f79be6183c70445f587f6100c83d45f38be601240218e1c8be71b9c2af87a10aee550c2f4c4671c39176687791250ec517561fe840520f1170601a80391d1916c69f38b97029606422d5c5431b09167628486ca8b2f0dc433591e52281161e32a92a28af35454a34456fa35229ba1a7c34f1ab21ffa289cb111c850f2e71b81991c850d3e73a834f07950e6e1cd85128ad33b846f18f5108363d4a2a7c0cd09fd144e78183ca8a0315b4304439b873606640d18e3a87373b8c0ce8e4a869f06846d341ed86aa0e6a093c6c9004607b41a780230cea07b4a2286032af6049c3428569085a140427985130d2e1a6c0668f868a0319d430186850d321a542a7869d0cea10b42804569804619d40f69445024e0d941aa842d2cb6180cabd86750d0a146c28f850b1b7658140de81bf01961c6c5cb897f049e4ffa0f6c1ed0d56096452341ed8d9207b22a7c0cd2bad141e354842f0c7202ee04880ba8a03) (ReplayFast.packedGroup 6 0x10b4271808105660b2a1e5c00320750a4e80b83111f51083ea5883c2832f065cb6a8ee8832f06640d28d6e828b3d3477f81971b4502ee00180bb21c2051414981ad041e09b4215420f841e02ec14981b5035a4cfa107c003081902ee00190390176051414983cb04da008c001820f035e130428584311cde3b246d187e91c1502ee1e582930046110405d851d04a211f21e5d4bd05270a4c0a2800303e10a4e0a280030796008a05dc00301761cd2107c003085507c623983df04da40320a2c145000640e20a2c023000607c42608521028a083c0d692b5035e368c1498e6f1d9240ec8158e0b0ff6022423396a4841f0514001842b297a07c20a2c1f10a4214740118003028a07542608273297a083c0d796bb18ea1d046eb845f1f9a08947c6420f83e252f40a282730a421474001820f0366375c81d8eff1f9a39bc819902b1c163e3401a8dab080212940468467114e47ca22fce6f206640ac80e8dab097212942b5433f897215aa107c1f10a3a05141b280230006083c0e4967304b6023c23b420f8a4213040db820da05640ec2528eff1d92117c705414583e205140da81ad267e11020a2c1f10006110419f80bb028a4ad439a4145800652f41ce40bb804607540e98003297a09441068527073a06c40d78187030a5aeca2b833d0176083c31c864116060514275433f888207c4011851d0a42138c106833f036206bc0c3818528ae083c5e080cb2246190428585b906790cfe01181f108821474128833e841b094419f81b1189e0832220c1ed08811226ab080b088fb0cfc0d8818728ae0cf423bc64101950cfe2718051067d0f7e6a98f4c83e30f7c0f8974500060d420f8c02300060f7c1b283e3296210b432090c503e111ce7a681a31cdd10361b2840c88bf043423393670dfa1c440f087fb20664d04737444180064032206c1ed20190f8e9118f4c87bf000c49d43dda7320f0a01bc517006e1f2a1e5d4b107950f6668a819d1dd10f2e87090d103e10f0e1e185a083e3438409f829d268210b4a1881f109c50f0e6b18d81034e394a1d2c1991c7d0e7674f8f1d033a413a1cdccf718850d3e5fc8c3d032a31820f8c67703e10a466bf8fe31f3a0a446fd433fa8460b42196c0fb06590cde200840320610cb625895fe864711041d243179cf23b0a0a2c0b3028a051a178c0fd18150b4627281fb0c962e62152d0071dfa067c6cf4247848e354415242cb8c7619dc91783e90b9600a401682ad2e220352154c3cb03463b7a152c5131e7d0a7687094b1038103de13382790b95000e07b94bd00050a0e2008d18842312d41718120841f36ec2bd84828197138c0288b96813b0f7c06582ab049e027204cc33f19760262106c1b1035a02ec27241fb8c6218dc27241f981c6049e233936680e336a42578f04800701c400180f7024e1b2c6c680230a520c6c0fc946909c606b48038e6b033a3bf20fcc071000603dc09386cb1b1a14a4295820d0b2203dc18d8023024e1b2c001852900e2401c735819d1dfa06c40d781ad2026138c0fd81f90539083618d8d8d0046083c985820d200e40dca5c9316841f0c6c1069007204e39ac81a819d15c23bf423381af1c09083618d901883d33a6c41590a6828f2e3c64b401b9d3a42a425c907e800703dc29480230036138c02881e907b62f9409386cb0006074c038814706c202840db80cf053a36ca050c4e307be0f6c02881c901420e1c04e8607049a0c9c1064147804603dc0f485290036138c0288003028e083cab0847f08fa345a107c0f7024e1b2c34d814703aa14ac0e48c0906c20e1cac58e4483d301c407b852b0a52000c09386cb0d2e1a6c00d80230982074c0ea84e3063607a20fcc05107ba180410741e99d86409c77e8e6b205a011419187fb021a00d420094b50e1a406489194691a3e12dc10e945f1f8d006e02680f70a5606cc00d848300460f6c5f2821d08c20c6c001852900e2409c77e8e6b205a381401a81610802010c071958280370c6c00180711186049c03880f700461b2c0da801b0366052c34b81470a5609b40668361053a0ad4a3984df0636409c81a82a90595000e07b81270d9614a401181ad09c6000c1ed807100a206c40e981fb1c2a0a7400dc31b2025000e07b81ad004607a429484e3028e14ac03881270d961a5c34d80cd03f6000cac0912327aa5c32001c0f7024e1b2c0fd859f019a1a6c34b81ad004607a429484e300a206bc0d8814703a614ac03884c108ae4e040fc82691cf6006c14e8327054a0fc42068dd10636377c001401b88ae006c82e8e1320c6119c55641f981ee049c36581fb0b3e14ac038845727020c6c0d680230a52138c0d784c103f232f40f188c5042107e618d81270d9603dc0d88071191a07e2001c31b1b3e4064761902d1c0a03740014211863640647618293205a0114001414580a2560420383a31a3e448c1e187f70b1e05120f4c02301ee14a40d6812700e2072c29581d5036206bc0f4826d2d724ed4365831b2cd607e614e901283d3138c9cb93b504da0d1c36586972cd61e6c2cf86650cee448c1f495f30106498c14e82110be242e48a140f783f207a403880230a4a03dc2ba830521c210b4a5081c30382138c31d86772ac248c40f882b327a503de0f48525004607e403881270506438421694a103860704271863b0cee03dc20484790d96)) (q (ReplayFast.packedGroup 6 0x2c1d78bf715b900560c48ac6801315fc00481db28f2005400b816521c2023c1da94d9174902064bd839a802b076c0048505001600e431e86470b8a192432185410b6a150c2a38635002a11cc27283db0b2209aca708307194a117c11186d70e1a04fc09e8081020e0ea46158c47294a300a1edc00903b60ed62e285b509e609f21cdc8d7069a231a142cc5f19da066461d41db8012171432485410a86076c5f384410686142c21882850b2209ac18687e51962239c47087390a950a165f3844129be14545f3850500165b24a158285291634a462e8bf5076a30e215cc00b0a82150c2c8948b1a0a34a45fa84b91241076e28180090a0a171432485410b6a150c2a3801503b60b042c8826b061a0ae46588ca50736297c258856e85731924135829b861a0c6a0edc00929be00240ed82b9095e140c048829b0b76165431e86cb0d8e142c21880b507b654a40de918103190f6e17386470c7a139408380150a0a002c01c85430a8e151460483ef29460f6ca2d828517ba1b8c2f98705096d0a6e2e2947d053512be9a394de85730ae42578cc6896331740d18bf4895f08e4324826b0c6a336a15cc00b075e15042a185911a0a2fdc594429ba6ae35a20edc0090c7a191c32485430a8a1104090817f09ca30240e083ef0a2500262bf8535001251e413693c504e65aac0ed863d05360ae468586ca857310c4323863d09ca11cc28385150a0a002c01c85bb0c92190c2a1863508c2492c1d48083293a117c36b855f18461c346298c0d1a364d6c6a4429b8c8e18f427285430a8a12ba004c26d0a6a002414d850b086219245f3864f0b8a19241a285150a06141400580390c7a15042a185470b221b2c1c092f504364d7472b8bbf00ce1e9415c800b075e20dc25884e908ce090a14dc0090a6a0a6c31e85bb0c9224a436386ca8537167429a40098a6a09cc00486470c7a2f9c272854704e616ec2a085430b221b2c36392b9066a06f46a7804117021f8c22f82b88013142c218859d2d9214542818505001618f42dd85410a8616443658c270d8e4d4c041831b05ce169c68581bf08c2134c26085ab008e0024644829b17b516ae00580390dc6157c3828c5317d622dc61745a78a8615042c896c90a2a140c282800b00720ebc31e86470a8a30245df83e90dc61384a638bdd0e0a5b0c45b8107096e30c22cec6490c8e18f42a18545024213940bf84af838230241f78c2b132a12bc12c458f84724da22a8c2fb0aa115fe443850a8af75aac663454b801631a42a58ce88447330c1118c7c8adf15042a188e711d223bca428b7f11d515ae30c8d38876b12e41da45699952317c1c88cec8aa317142da947d04fd14560648c5301de310a289cc2b119d13fe63c89ad19210e6e63489ad19010ae62dd85c5057221cc2818505001600e41cd947509fe236a283cc93044a3192239d0bd08e5141600583fb07fa346a281d4ef29e90e6e005803910e60e6c5df94ef28e913fe00583af292113cea7294de89d3316ca698bf289a7190ca1e8c98896f12e409844b197762ef40ca8bb6895f15142a18c0907de11dc4c542e98e5a1dec17444778f6e1f5c5e7447398aa05745fe445f808e0114600445584de44121edc00b181a343c68d83db17d511066258bd9183206745eb442d8006075a214c02100d604e20f3c1e718b110369a588a487c701bc88843df8e1a07821edd40327a24f6a1ecc36915510e566e083951e2d0f2e17d8934874b2a6c13d8f630db6080a19fc17d12f10aa671a83d9074a394a14ecf651d060654785420f841e25e20cbc1971421083e0be89b083e3558421440bba1c601d2001c31b0005028627b84e2813b4cf486a91a1037607ea01bc36f13fd008e1548502800702ec0018023014207c4107809d207206bc23084c10a125aec81d90171c16368c1b88036813b02ec00180a1041e07c4a5e80232072513c2f180cd0d06130428485210a3a02740d98dd709060f6cac08be5043a39bc705901d205640cc01a816101c60cfa04ed44f03920274271420f83e2083c0d781ad0046000c05d85e301425c141e586a303f6149c14e43cb8006028410781f1035e008cb8283ca841f000c81c81f10006008c0509705041e06cc1e5c521053b40ec80b8e0b20560dc42338b0a841f000c05d81f1297a028421581c92ac2142481c420d9f52288476441f18006028465981f106a1028600180bb041e06c499e81b7036a03342f186830046074c0ea813f041a48f41c388930c0e57fc6bc851d0a42138c0508dbb07b60212106c0bb0bc6000c10781d3027e075401181b7036206d410686752cca4a6440985bf053a49cc351861303f6102ca3483e90a4e115401480b71af10a76260851d0a12148427181fb2cfe56045e88cbd25de340414e82cb806a00e4747429d9bae117a106c0bb0006083c0e9813f004606dc0d881b5098210ac81c933d070e03342f186830a1214840e3820c841f02ec001829d2bda0d8499e820f0e8a24ea14ec0bb0bc6000c066868300460b2c91e925b26ee0e1c14e8607049a0f8c0f883df27ce5b9c91595ff10462dc2165c0bb000603343418023059619d4216847307c60f7c806961d023e1a7c81c42cb8176178c00180cd004613041c3828707960b2c1f183df1cde06ec0de8ec91c1640e43fd93990e2640ac37f93ec859743849a0813f053a) (q (ReplayFast.packedGroup 6 0x5c1428584a3089659fc0dd88a8870b4f5c91e81ab06772524180c29911f621dc46e4187812e4e0a0b4c51f27ae0e046dc8dbd2aa6061c9c18e511c4205a498f8350828b23540a289c2848f2c1416189ee828b097428f80cd048e0634180844b0aa20512180c51f07de0e12123c4ad04ba147c066850b087a128c224844b048e36b4342833b18260c040a2433b8d7a117a123d18f2532091cb8289b109a21102123d29922c60fa48c7868525720cec1f186bd0ad24c54282831b2962091a2b4d2992cfe47a4936931f127513464c8850d13510fbe33a83ee895b033412e851f247a12744e183ef93620fbc4d484ad130a11a44bc43efa532463c2468299071a257c68884d0819b0fbc0668b688aa3304cb55819689fb1f5c4c643ef84ba0334285849d0fda2dac1f78805216e46ac3178af487df5b3414c418f902e1b641f740cd819a2524066825d0a1612744a5818f09fa144448b418f92424c9448740cd84ba0334285849d031e2e1a178c3891e15002600482f084030024100432d80120cb2049c0090125153600495fe8a97002444a445b8012116a13bc00904ed151e0048c9e84cb00241324451801211422a2c0092b5d150e00489048a83002455d41ef801207ba28ac0092c55144e004967a8a0f0024a06430180120c02282c009113911d60048474853f002414f4503801254b208fc009023d0bfe00482fe8557002415544ff801254fa26fc00909bd13ce004941089d30024a0744e780125052270c00927a5134e00493fe896300249dd44af8012447209bc009026d117e004914687c700242e5428580121932066c25d0a16127414280cd050a09742858449087a12741ac80090d0e1dd422f8805216e46ac8a0917b0bce461c4f5428584ba142c225849d0a3e0a148cd84b107c61a3c40287bb166258245854285850a0fbc40287bb095d12c60bc8ce5028a5aac50844af80062cc43d68b0a850b0d64142845f100a1eec4d087ad13250a1614289c0857346ac14c425d85721aac12e81330a69126e004860322e511de85f86550ca2239492b891e84bb0ae4355825d08ee14d424d86ab04b2265c5408b1b008221dcb3289f48937096458f4455ac1a000a12ec2b90d560974111853484bb0ae4355847708aa010429a966504b2126c12e88051022437436f8359052e1b0224dca832b2e21bc4fc447785721154239d0cb0005117e347878d25a1115615c86ab065214d2220c99d0ca6264490b87c10dba1f7440796cd12ba26e424d89a687df509414c418f965e063c58440cd8dc2033453e43e38ca62cc21edc0cd13610f1665a83c4876b458c1e043a9942e23ea1cdc4052c050e361ac89c2864726144e2880113510c361a58c1e819b05f406642b98d9614d212ec78d04ba5b32142c9711342271c1ad812b05a617445ce41c78012071a12ec3531029088e12c8b2e83cb2614247899083b70ddc4bc41c784e2071a01bc37104b200da0c4c35912dd05fe12c8926824309644d040f7801203da066c34d0c45032604180c880a703740294095812a0c8a064c06d17c1002e32e8e2e80130024064892f0016149431e864702420332005c0c90012002c1d7825d0a86150431a85910b6a1aa468e8d2d1a5e05fc2198bad2ac22f346048467031209ccae441898a822bf20bfc5430a820624563974f1599048609096d1196d04860048d2d0a8615042c88d2f1a4a18f432384e11a26130c9e740c9819200242a185410b2234bca5d8103ae6e1b2a066c5430a821644004800b1a4a34bc5f784b92975032669980098192147406480090a46139c1f18051009e01342a180cc819300241f18051009e013431e86470a862c0c06485190a3e0336615889e8193002402886470c7a2c0c02680c90a3630ac45140c98012191c31e8b0300d601bc27d8534802b040c20a87c2801300240908a3f0a3e146400a852102fe16d431a86a5001615042a1854718be34ac6768d3b01920ff40b18cc7019a1834a7287f506ae13fa0bfc0150012048428f858f198d048600480150a3e14842b485210a3e04842a88cc6824315a49f580252a72331a00ac0090a32147c0904009801615042a180090a3605fc44381db03ca485400a8d3a83cb146c28e857b0ad100566918bb510da10cc00a41db82fe002428d851d260a15320bfc5bb0012146c28e85c30c92076c0f29549268205fc13580fb060e5b2c27b9177050a088a0f2c0090a36331c00481db03ca09ac324830d1ac107960ed80090a3614742b441db801209b40bfc51b0a8615042c88d050531048600583af17ee52ecb5e40cd871a33f2004c0cd0011005e0d992de801315fc00b80090a46142c2e181670b7618f435f80b3171a43dc0f2814b03b6088a00bc121001203e42dd85230c7a1afc32385c50c92139400b947902fe0cf40c68bc704de3024111417f843e331a00bc0090c8e18f427281210b76148c35f85c30c92190c2a185450c6a005c0bf858504de088c8c1848125de0ea2111c5bb0c7a1afc2b5417f8b8a16d4a738cc6824300242dd85230c7a1afc0bf81210a1609b415c816701f202cc5c681d703b7052c137417f8a4615ea090c6470c7a139407c85bb0d7e09b466384550571005e323863d09ca16ec35f8b750a0a002c32485430a8a04840bf8c0907de30ac00b87b708ee2f2c5dc8bb704de042425c951c802f) (ReplayFast.packedGroup 6 0x3fec0458ef5024f552401140af886a3cf40768ffb02b632ac6538e630212049c6ca8d4303a2544439087230e1a477438294a510ca12a433882d30cb61bac3d38c071bf6012c01184ed015e12ea093ce63021210d479e80ed1956329c21d8ff51ffa08048df9351032a1c84abb88592a22478426484cd1fd60b4c32d840b0dd61e9c25d8e4f043a3f340bb8d4d024d08067fe8ef5040213042658feb1f9a05dca314201886a3fec7fe8f3d01da056c0a08cad0ff61c4c38b870d0f161bfc3b6872103a2068c7ef845f1fd6102c2348dfb08ce4fb428b83731fc64ed495c8335000601040ee820088d313a4ab080f104e6179413381bd0006110c04990fb05565a14300891888bf337c22f9542887710d424684ed0a6910d67fd851d1fea3ff421a8ef5021a10ec2348ff0824f049c6fd446988022ffa1d3c029074e3dba22fcdfb0862558221ac4351ff5112e08f961c886b558c73184351fce10ec7f8851d1ffa3fd42628401089637ec25288630ff63fac38995810f1610c49d6444b81e606bc8828fcc886b0ebcab18435258a14747fd4435aac6398c0ac843b1fe2112c656845f08d215146ca8e171ff614747fe84351fe911a621d8ff108be112c1fd8dfb094a215a22fc4610dee37ec2338ffc889710c421996bb1b29112627095608883070c0e08f6b055a0acc258443d995a4b7c2748d42887714847fd43c582e603e4731843b1dea042c7fd8ffd0a4214740eb8ff11fea000c0b0840105ce0f140988d190e063aec8f081b31bf6129409343c5a58a566c2278029078910ee7fd8cad0a8a37ec07c8ffd27323fc423384a501225674b5d84311cc6441428e81ad1fea4b1475d8161086b13148e64421847a2cfa206d02b1b46407423d8e0a87df0fbc70084631c050fbe2338e1a830f061c76043dd9082197c422405d80ba373c25c85768727249c48d847712390d8e00185230a3a138c0208471265609ba198c47103e10cb6279911e8647008c298427184e20cb2186d5ed07b90bc6026922685cb0dac6b68d9085af0d34122887f0c3a188443c843a85ab44b42eb42538d924f5a0f8c1f104dd08ce011852e83ef431c36c88971b2107c60018c330b4907ae50a974f1431071e1298dbe801f038c232800e81ab07040e1838301a9061e26384c5204906161b488fe824326ac27e89ab0fae143c4c540cd83ba56ca04fc9890a1a265204ecb9116e600c2011c0cd0242008c01b89330d920e4a01bc0231266008c09080cd0a12000c0f8829907de1a6434e81f70bd600dc58e824d11022a541a58b59158646ac898881b0b5e37fa01bc299070e0dc42068179061a2a52011c121019a008c01b85090d9214d404e93d711ba4a6447d824506d219fc14c890912820b0c21085d30e8502769eb83811b7236f4aa98185030e59740a88e50806f02740118121019a027c28482990cd617ac49184ab12120b5449591650a22245c0e3851f0d3a23ec1b69145102e00dc6e2894302924f1447682e5064253640ff84891821071e2e98421095617ac3358535091a4c0447d836d228a206c40b87931972371421a83b311cd027e011894a813b008c09080cd0a12027434a86990a3e1a740bf890903d6248c255825108420a642f58bed038e245c6ff809f2e3624e20f5c1eb05320b5449541eb92420dc448d850f0645027e2719119090606e41a1409d804604840668509013e07ac48689071202238c255865b0bd61ab4287809d120507ae210894b0cd6178c04e91a104a24cf41b0833106ce0df429a95fd050205e491c931f0466305448841c79036450204fc35f28924cac87192850b9a05e443d88dd0a6a07ac2468909013e19acb45881b102e1f1c8b4965f2bf2248204fc927117224f2011c121019a000c667812100060334284802326021ac404f829914ea05f4267409f86c61a0cb07928503ca153c16b9396804710f409081f1019a000c98083630bc61694284868304b2027c2068387049a0bc4ab081c7038209f40a493c503fe0c8401142f180060d8c98085e31c6635f497e409f82f20bc414c403782f257e436e881d228a0d9c04f8036887b07c4a5f95c116620a641868a84881b070c0e293c52ac238ca1f7c0cd02420e4e980800285e357e436e881d235507c60908003019a1424b07800306be4a14341960d037607942a781f105af561420641e5a63e4f2421e4121819a04840f289b111aa14244c286c905ae12ac23486c905ae142498089630cb65be44bb8cd305a619c45cd42d78842266c4ba85d302fa0d2c16b82f107262552178d2470cc226520f2c0cd0242142436483dc824303340f288d502420634178869d136225e41b6834b02fa0e2478042f1936204840c6897906da05f4178412191b214240908987136626844be961b06f24c044b841e583ca2352191c567102e45a485d892283cb03342848985019a14241f7851f13621a7434c8695053211244ce825124fe0c8c4b6812b06aa39d40f284412e36560473989b68893583c92b887b02f207ac4ce88b9136d1106128868309064464274966b06862ea42a7443da73622921eec36107b90fbe06683610a120f76ad385e304a24cf4afe8a99070b01ec11987ee86770f74154416982fa25d20a2c94111f6245c4a2892a819b0974066814502d2147c9eb833b04ba147c0669299028a05a41c280410cea))))) (q (q (q (ReplayFast.packedGroup 6 0x7c3fb4085803e2eca037c01f174d01b600f87c280d7007c24b4069803e5132028c01f1729013e00f87f2809b007c5c74031803e00c2025c01f010900860be85d1257a20143dd90dd0655007e427804b00a2117c41d800303ba0084341848305e201a400f806d02f60d7c9fd9285016e0b3c2a740218096014422f848305e220ec035806900da01bc026802104de20fc4298855264a2112010c83b05e2012c028845f09060afc010804f10850afe025805108be120c4474021809a0bc400391d91076117c0288021003e012c15f8853108e17441e683c508520f740c58dcf033a3c421e2c45f00a2012c20e84c508790afe41d82f10096014422f8483009f000c0bd84772c190136025805108be120c44684a11076212c178806b00d2013c026806d02f609bc7288477057e0c84291944f059e0f1443342f1909e0bc4234852900a2117c02584830942223a234c04b009a0704214806b00d201b40378321186e20ec001804b009a3664452445f909e117c41d806b00d201b40378003289e583461b433b8676357a22fc489243a128c244883b00d601a4036806f0006077461b8469066a120425393fb04de0bc422f85190852357a240c83b00060774028804d0916129428f85190d4a1202252c01f107601a4028804b251202dc0358021027210ba251c48900d601a4b0b4489907601ac0348051009a122429385210a56138c19881d68913213c025804d03811206271826e88f707bc1844477870205ea234c06b00d2008400f804b009a01b4037818b1ca230da22fc52505e10afe1bf82bf1882144a21ec5e9210d1076028804b009a3b4c2338dd484c7098c71440c78d924a62062d30b083245d411886770bfe54bc92584f92612305406280850902120c97b85b7018e21f487786370ac10dae3a9835906962a9a172c2c311b90aee14c8245887a117c15d86ab048a4f5cb32825916462c546c38b1c848b180c21e845f06d60b0c12242bb85ca0b0c16082bb06d71aac1b5923d035623721b5c25913f50aee30183832cde033c622874d057618c4b0a95e727490b9621e8369087a117c1a692070ba2506a122c34d0ba21a042f7824506d611a4346861d0c420b946c880b90ece1f1c3e6965f083a454a234c2450bde1a0440688050e8e1f1c86e8df52cbe594c05c848d1e81117e22f81ab12910f8e0ee8ba70509093e2f2824f07c5117e30188130d56088a21ec43d0d562a1412c923d035623ea21ed0cb0702554c21dc6ab086b000c09943c5850e004c44c893486e725b400188ec8683113c170432da56e4cd433a84f2857b0cb426d92c68157043c05581508403502c9b341df800623720bbc1df0ae5053608793f8815f0dc45b540ab89b6135427f405381be37c4610400f9ff602ac75d8cad00a63fd428e8519278a3cf47fe8ff11cc603b401a815f02ee05343848d430346080408b80911fbe375c6fd87a308ce02bc7f184db09aa13647f583f5001e1f2c28b8351057a1b9c9da818b043a3eac1424201837210f20a6c17700a63fd428e8f3d01563aec9e28e6302be14647f880ed1ffa074439087270f0a1e2c0a684f709b23fac23183bb2756550c4198fe6829b05dc0a688ce82ef014c7fa80ab1d7605ac2608153029b014c7fa851d0a323fc40558ebb278a398c0578dfb2abe1c2479e80ed02be0744393878b1ffa05dc04780f1029a118430c93d71ed505de0558ebb00a63fd428e85191fe24f1473180af1bf6557c3848f3d01da3bd40af81d10e4647740b58d951b1613d4208843128da0efa0a6d5612b3610c4aa78fe6815f3cf47fe80ab1d7605ac05795651de902be0af81951a4d014e0558ebb009a13b401185211ffa014c26084c31fd651640558ebb15d63bd47f884011ffa059c2768cad1cc600d40b0810b015e365407c85031bae37ec252846726ce1bf438386e7043a080468f92c5025d02be01a80ab1d762bac77a8ffd1fe2059c70b819b015e07540d98dd71bf6119c9b395710dfa3f9c373821d1a3d02be05593351d75014e0558ebb009a13b4011816700a606b48f84053829a02ac75d804d09da008c29080af1b2a3fc47fe80ab1d76059c0298dfb01e606cc0eb405388ce014a057cef501563aec02684ed004614847f88ffd195a140c6fd84a508ce02348f986fd0f6a02bc7318161068105360558ebb009a13b401185211fe210047fe8cad029a140c6fd846702ee3bd405f84312b2200949fc8201878a3f320bbc117012206b40c5414d81563aec02684ed004602bc42e8127822e06b495b40af81564f1475d40ab828210d479e8ffb01563fc428c8ffd1fea131405780230096007c17893eb1086365402081a51b323f7a057c4351ff602ac7f885191fea3ff4262802305e220b2055c0ab015e10d47fd8429004502ae0558dfb015e10d479e954902e23ff477a846726f6130426594631fd502ae05784351e7a03b47fd8cad009602ac274956101e2008c9a0844f2a9205c4b078fe71ffa3bd409380411c9e216410e89bd1fd5049e21a8ffb015602bcab0844f1fce00e40258023268207746569519095e041c0b880f11e7a056c26084f709ae050caa38feb0e2608740a640ab809602bc21a8ffb1b2a02ac0938e2c8157012c05784351e7a03b4246815b03a21c8c8ee81772afe02ac7f384312b023fac7fe853510b2552477a4177886a) (ReplayFast.packedGroup 6 0x15429d9335098205743c387b31ab6334426c8cd907fa12e4277415d821e049c612810b003a333401c853f0a7a14e43bd806119b21364668804907e61b3c1db808d011610c45e2885f173d043e129806399ba146c67540578a4a33aa00ec01d008f33742918cea803b011c00e92df17c630940b18c48808f00749368cae803b018c64a801d024e06ec023401d803a338a023c2d518910076612804719aa007466c840100ae334408781b3178a119cb8b80be821f011c00e823280af011c66a801d19b210040318c9501de14f423184c30402128c5e2401d803a309402b8248803b011c66a8063192a14f408b875f1d8e06e4671939d199613045e28cd1051a4eaca04801c80af015c6248063192a043c04682f2821f042c02b8c49032a00d40238cd500aa14fc29e805b0e421b34024946b19a1015e0238cd500c6325429f853d0a76049c0da81b3184a332c6718bc518f60a34021808d19a24fb49ce86fb020e043c367803517c5011e0238cd900ae149c62440578512092418a8cd10092018c64a80eb008e33640b58055006a07cc0e887210f0a1bb4671805702a255940ae802d184a303c0458b9e80af05ac29e853b0982015c1e983d719ce0194235820b178a31fc1188bd2862b426466e4289a5be2f8c0f988d4808f011c15e420b8a7e14ec10582890516332c0df8bc485e72f140df82d5871e332a023c40f00c6325402a853f0a7a059c5d881270202087461282d5266a4adc96f84c1004a041c5f18035195e0bc45c58ce718fe101402382f3178a0384046919c85e714fc424888519a10b560938c25043a018c64a853f0a7606d40d98ccb178a03841468d4b0dfa1cec1058c7f045e32ba0aac1b902a90af6276825380463372124d3c517c507ce0d08195173e30949cc8cdc82c7065446a415d8a7e14f40a881070d9a0c7a031d75f195d01861fe853d0a7212e41dc405b81da074202bc53d0a76130426c8cd107f20f4a02ac0551892056c602815f17c632bc0b18cd902ae2e24055405580aa049c60281592ac62f8a02accaf184a018c5f1831b02b230140b08cd90216016c02b805500c22e2429f853d0a720b9c0ee82bd036a06cc6658bc5011a1b3c36a86fb0e66352ca9a81f3050e31fc8778c6680c7018c5c4853d0a7609243c3815d180a516487084c103ba0bcc1e984df19a105760ae824b99b214a4675424980c21cb4a43853f0a720b9c17e81f318cd04d64789680817b0c9c12685e5183609f405a81ff009502a61c088d48017245c00580a91292252c8b789328153002c27e80a8817314b4298965d18d902a600589490016245c20f85ed091e174c33d8923097e5c0c40687930f8e21ac21c8617075e028c160893904be34c43e6893304825cfc0bc88d50bbe4acc6de963c801701740058917083e123c36490e31272248c32b8135018e250202ec00b122e123c491805d1b1a24e429c894b0cfa107c2f685d3076615c421b80a32356206c2f187c70f9a185c120965680bb252c1f189331246438cb4982d51271002e005869f0d2e07742478431207242849a594c9094d002e48b848f01521a8434e80bd1266002c4a585112145002e49189330d3a0d1c20f85ed0ba6031c12492170f821e4c3cc8fd30bae11bc23683af127202e41e496630016017418184ba8493250428688d51256094c6dc88dd052a23ea05ec519298a008a054c347122e123c27f841f0bda174c8d5881b0bc6117c71287930f321f1c1b988fb2e621ef4308942d058a0b1c1258249062a522463580a90dde24cc8f08511017a11ba18ac36d235620643ad85630cd62d8c18a83970416056c39e81d089ff05fc2ed40378a3200da27ec4310a15123e247891682ff1b240bf44f5821a2ffa24fd0d5093e0c32279d1ab2886205a01bc521006d1346ad3820284bb4d04a5e825c899f2714001894a899b0314a1c44c788be131a16cc2d91335131e16c84c712410b6622f82d907c6133c18642d9899a152416c845f0bc60d848c48385099f000c491438584a257f4ad38385040513361b084cd07c6363459144cd88be0d84871830d0006247a16cc43105b113262128542898f000c4cd44bba68252f401144ad81f24412252d3012ce9128e0d98232892f10c424b845f094657b412c82d88947125c18d800307122f0c0c694fd1df1125e22f843105b226041b9448b91da1d2447d4489825638fa1f0c5ff07c1120616181ea826b160c09a42d985b22ad424084890006268418d80030d9257b458e818d02d23bfa244c92711ca1b24b8f86a70c620d8447b952111ba4e7c46a4481ac622ad216ccab50a12120416c93bd11ca000c4b342d9956a1224542834905b227ec36987fd0cce572c8d78b272536207c570858d16390b66341850715c22c7416c892289130b9c1b68975000623da240c5090bc231cc4918003133907de1a681f688d35834a1040c587ca031222fd301277a0f8e28f85230a3608ca026c04d09c1007e00f83e28467007c1194323803e0c8a0e3c01f038d027600f809c806f007c01b4023803e008a00ac01f002910f600f885a8133007c04c4147803e051a168c01f05a110a600f8be4883b007c70a4327803e0c9a082c01f02090f7600f8ac886f7007c1bd43cd803e35721e2c01f1a890d7e00f85468657007c60a42f1803e2222167c01f14250afe00f886882f7)) (q (ReplayFast.packedGroup 6 0x10c4a3a8e0f0f0a1e2cb05821d093241041d0843307a236bc2c48d4d0832415202cc05b01123b1c02c4067811213b4191401181ca00446d7405b8982022c0448f5d009e411c29a80ed09b2410c02483f5015639f401a815f00b6157c03384310f1e02b202dc0891eba02ac73e815f009e14d426c904309ee05ac82384c1043a012c05f805b0112013c29a93c700b102fe0448f5d015639f40af804f0a6a136482190470982016c02c83c3037603ec50d405b87ea022c0448f5d00b61ca439084310f0a02b61dd957920820e7cb0540ab809e022429a84db19e207ba027c089009d026628c904e811b05ac0448f5d19e2057c80680ab1cf9022e044808b009f013c827408b8112118482990470a6a118c0464089829a029c8248055208e1004829808b0112383c2338099035a000c783904f017e10c4980850a8113022c73e8cf10a06022204cc08b1cfa059c0eb80f90113323c044408b814e02b4260904900aa411c2008e7d024e3c1c085951d2d0614b40458daf089e0262045c0a7015a13048248055208e100473e81271e0e042ca8e968301d2022cabe84310133560406f905300aa411c8218463015a029c0d981b50132120c81f836911e9022e0938f07011602b473e810b0dde1c6406f81b5030240fcb82836d1295037e043900c815b4cd457580a720a606cc0da9459209e14847838e7d021641240b08e0f208e1004071846726ce02fc37e84310e0e02b4001812f122e5a0cac08482815b0b9c96b80410259029e28e904e814b10f4806408d96f2410a044c1271e0d021e9a9807b2209018e011904e80b34f14154404f8a32008a008ccf101da03ac06f90471fbe383cab085e5087e098423a829f1ed500068238daf01d205cc07f800120aa108417882bf208641048248433239e414a000c77f208e36bc074804f047200047c7806320924c8c9a98ecc800336bc823804f0472004402c800080231dfc37a86ff208e36bc074804f07e205cc82180110822410421983a1076e15244288e7d2b4a021a008d0430472004473e805985fa49f2008d0490dfe411c6d780e9006605cc0b0801100b2021e78380870111016637a8daf191e0162044d021035e55b4707408788c2119437b8e0e80031dfc37a80e91cfa102c2039049208210cc00080ac80c70fc42058411208641041d084332c9d018616f830680ab1484827401da772303a00ac063014a00546668b890a76018466c8411003a00d445a8be302e207bc023c67709f5007666a8047189203b40308cd9002a333400e8c0500aa14f40448b9f19c6021c5f181090342074439087270f0a1c343c58c85294a334426080a6810f02340434089810e022400a8ccd01e231d466e40a7a51a560423084312bee043a044c08719aa00746028bc5011a2f8c08480a701122e7c66e8cd5002a333400e8c05089e560466880f50996338a046c0612a923362043ccd5003a3014612810d010e2f1404680a6810f30940ae808701162e7c0788015022233320aec04718920074602810d002a3334022853f0a7a1b3437794ed173e03c40478111ab36337207ac53d0a76060a030c061008e3122053c0e3002a333400e8c05008a015429f853d0d9e029c387846108ca050c66884c12519029e29f853d15a5018627681cb04a5005629e8539002a018c66c83fd00c20edc5f1843119ba029c66a8433173e0b8401140a780c6029666e80578a42008a00ac01507f633541fe805719b100560528c49014e33640b1801517c600e43c180a719b20074602804500aa019c07a8c95044208a41128caf18fe339c6338b5705fa4d5a07ac01d180a011402a87830072019c10e80a719b200545f181710ef60b3c66a80f5178a318c20c8ce72eb6089c63f8c67054643ba07ac0a719b200545f18171014a31243be86f30ef21e1401c80f519a2044407d8b9f0fa2552461240f58a7a14ec0f9401580721e0c0528c49014e33643bd87230ef21c343c2801d180a011402a853f0a7a14ec08486cd0ff613040dc806701ea05745e28c9501122e7c07d8caf002a01b466a840b19a207ce23283d083730294624816381d603b464a8cd5002a32ba07ac01d180a1fec260804500aa019c0ae8c9501ea332c5d491bf184903d607a801d180a0c446578c7f05462d5c8778ce7044e319a0aec229021f32bcacc8ce6814f0af4052c0a7014a057466c84b917c6043ca5e415d8efa1bcc2938cd502ba03cc07c8bc52a4e2e7a0aec52719aa05d405387790f0a00e400e8c05022233442788ce282231e0c00e8c05008a015420589bd043a019c0778c9500da32ba053c3fb07fe3354673843d195d02963c1870b0ef61e7c3bc87850072007460280450a7e14f429d811117c604241ea8cbf0d9a0b9c043800302ba30940b18b9f0112029c0528bc50dee11841e88cd11092125466a416382221e0c385801d180a2f8c1ea8cbf05ce000c87b8173195d05765f1801d171205e40cd808d173e32645e241118ef21c3401c801d180a011402a8b890a7e14f40b693f9020e04443668c25011a022c5e28b9f01e613a40db814319c6332c2658311098a33446578c7f19b208bc4de410f85ce1e04399853f0a7207d463382fd195d0076087801d029a2f8a00ec10f024e309400e8ccd007214fc29e810b02ba06cc5e28043011a1b343bc806104950576087801d199a) (q (ReplayFast.packedGroup 6 0x3e6475a8f2b1f663ee411280eb008a056c094871300b7016c2608d4880cb003403181b70006079c22982fb1981018e88084e8802f003404780f1186a13a400181b7037e4ef400b80558576035200bc00d186a13a40db8ee5037e3a940ad80450006583cab083871286434415785cf08823bcc49b8eed05ba3c340a38f130442041c094805b0e265632006c00d00aa021c0018017011215d202dc06500c5005e043800d00aa03cc00b81b71e123a940b683111dfa016c7764087801a5d2402a800d0aea021c044c2fb1df9021e02a800d010e00949308efc810f003409e800d020e015496f808726820032043cf191d4a3c5c26281e10e2e14bc3dc884907ee3c3a02ac00d00aa15d4b5580552be101960d581f080c711dc0f8405f8a5e14cc35c81ee80b305c4b7e405580aa0034079816d2e99015602a8053001a018c02a8059175e4b7c03290e080ab018c02f800d00aa08bc9b4405580be018c02c95f1001a03cc0b6852903ae000c0ee82f700920154038c63b0c8a139202ac16d01e6075c294804f050a19dc03880cf00aa086a038c16d009e0a1433b84e327f200b401595e107d1018e152800d0aea03cc02f822f02de4414a87800305fa336a02fc00d00be018c0b68071010e0bf4a6c827a810f0a94038c00d00c6017c17d805300cf0c5c809406585ee07749de81650d960124027854080c7003402f857505f657c202fc05f063657c202fc05f0019016600681931b8e067c02c805f05f640e202fc16d01e610b202ac02b27f1013e31f82fe801b003439880f300a6015402781b71b660c44461817300b636240cd8e5a80ab38c40cd8d648093000cb078040801b38f46b5812301461cc40cd800d01e601246d980551d4a0c444618eed02e6016e9ac8b8a80ab048c051800d0e62014e07981b32c91012639881b7009d003609180a30e62066c04d800d00aa017c752805b2ada01241ca852700a501260cd812301461cc402a800d00be3a94024819b0246028c3988055001a017c7528173034e01c43e78eeb013603743fd8713264650a478d405f836a021a024c19b0091016e0cd81230146015437e87110ff6130402d80490729016e09180a30e624d2c88285290661015609180a31185014e35b8f18801b048c051809b1186028c0918db3034e01c4398819b02e601540eb800305ce0be4775800d29b23bca006c17301ba0b041468225001a0b2478e852b00a50156051873102e6037407f810126ae57ec17382f9051a3bac112800d0592014ea1480d6809f1cc40799105118501262628f18802b11d47b54011a6ae075a000c001002a00447ae40158002005470780e300a90056000805f01b6005482480491d9a0164678804f0a8a023c7838e93209e566cb41814e809f00046d780e900a9000600a80491d26013c00a904900923b3402c8e7d0212018ca5a8053043a4034027806300b61e8400a904900923b3402c8e7d02125a0c82781e10e26008c0b9852120a6411c0328e0f01e6000468f81af06c5019600a904900b239f40248ecd10c64eb4b8b9042800333c49f284e920aa0004114800e80a7013c03180152092012476680591cfa04240ac8035008a014a031c01520920164031405b809e0054824805900b6018e2008405208e4154052833a80b7012476680591cfa0054824803527e60874827900d257e008a027c015009e016c02484e31255013e00a904900b239f402d8065209e5a0c0248ecd2b0210c4222844f208e36bc200806300ce3c1c02786f30f42046c24a8e0f08c21bda027c0152092012476680591cfa00d402793f280cf0424ad291d503c1018e00a806280cb012476680591a1239f202dc01500923a4a027c21d257e403200ac0491d9a016473e810902b233bc00a80a71eba0044027805b2a22074439087230e1a1c143fd8865098212a432d82d3288240343a7959905d6089c82a405b80ca016c8214065814e0164829833b208e168402780651eba00440248ecd1cfa04240ac84630996337c0a18e0f0e2655843c5958680b7016405385a10816016c07d806d2019016e027800f044208a41128fad20aa05dc7c7404f814e3d7400880491d9a016473e8159006a011402d8e0f00ce0cec2d082a9208e013c82986e708ce1bf42af91cb018610c416187451fbd019e0538f5d0022012476680591cfa056401a804500ce51d202dc05b00cf013c04c9046809f029c7ae801100923b3402c8e7d02b20fd420183fb2086415482083a300ce0744390870d0ff613040274067814e01642d095411abd016e0538f5d0022012476680591cfa056401a804528ea1b5c154805b0e1a000c0de87fb2c1a1304020405b80b233c427485a080b3011c02c805580aa411a02cc059209210040248ecd00b63c1c27a905280b7558c0234059814e011a029c3df0dad011e191817100923b347ae905319e2004402384c1027255240f7802d020e3c1c26b94a52aee410c389904f032e1e2428c9541208e410423183ba808f414c1918f5d002205c40248ecd1eba33c409c954903de00b401281071e0e011c82188590996065ca52904f27d61c4caa090470f1213c482040478816011cb99404fab324032024c067209251ac0448f5d0022019c824805902d6016c04590430092013c82383f528b23b1c0a8808d1cfa3c1c01681d10e5200d402987210e4e) (ReplayFast.packedGroup 6 0x458c29580f903ae05d40ab94eb1916229491496bb0bca10c4a6182512a961a1c2a280910d56460424d86bb0d721b24877845108b6374405c855303f64ebc01c8e07000a3fda01cd019013d001607080cd006a00e400285c11cda3a2494a8e84819b03840f18d0115b61e84066828b01aa1b9412c809f05e903367d1824308ca119c7da40c9808e03e400981b103ae05d4a758c8b114a0944aa586870a8a5aecaf680cd019208548c08001001e382c7d480d5851623741aa8359139d027e04f8b1c81931a1c12880472d76004c0d880f903ae05d4066954b224a0322066c4b109a614b2064c04701f25aec00994eb0362530c2f2838b09921a1c2a28f2503ae05d4914916307d2138c090903a8027011c07c82510d0e4cfcb06831d01221514aa582e3032217640c5800311ba0a44023933f0d0e151407c82512a960644b068091063a0b8c0c5800311ba176429180128177142c81c4069846e01a205cc82109a102ae1ab800080ff2354044800080df28c456f8ae30b0e2b92023c07f0176229412880b90c820d0c19e80ab00de03240d886cb008e3d341c8800e819301fc05d88a5015601bc7b18a9b215a1b2c007893b2076389c3b480f31bb2121c8158e0b207a119c307898e817709ec8568251017219041a1833d015601bc36580bb046e166c9848323036248a205dc0c90156094403786cb017219041a1807f153642b413d80ad0d9640ec49d903d061e049c76490390a3a23b4a44903301764b6c49640c98156094403786cb00fe02e43208343256a24ea05cc07f015609ec0378a9b215a032405c830f22921644365903c817302e403f80ab00de583c16d86870199032605c807f015601bc54d90ad04f61a1c0649149061e583c16d80cd88f61b2cab18322819342b4055806f2912183436580bf86b2000205dc3570d96000205cd0ad04f62a6c03f88a5061e45242c880ab00de1b2c81e9489015b00046d181a71cdd01fe60892bf0156304403786cb00fd02ae1288c1b1ec62a6c85680ab070201cc32086750d7219cc1a180ad0172304495f40b9a302226491480bb0172015c24383ed01920ed405f40c98b22030e0078481207902fe81d83ef081902e68b1972d017102ee914817509f502b60398a9b01561ae449d8c1100ff4f2c191407395361afc03780ab04a20f8c1c0827b215a3d8c60d807f0686458c8c090ef00e614ac44c92291042121c2cd83c1257e58641f488d504c6401c1ac8aaf048e1e52039ca9b0d7e01bc055825107c609ec856807f06860e041b3918121de0a04343807303de08cc1d588d5071a02b47ac8237076102b62c09619137607aa039c6bf07c601cc46a407f87020ce417182db275201fc410813b054102aeb00831c814f0e4c49240a5a236087c1a140a3ac160efc207852c8143071446a409d804614da04dc90b0016251a010c353004102660a08186811f4c0405d407380e610ba02dc66b00b5013e31b804e811b06ac23b408b8d0a0cb2044c0030311021e0b084b680df1a1c2a7406580f6032202bc51900ad018e0ee891280b70ddc189404d8a961532024c41b21250116785819d1d0500be6db81a71d05007e8308ed120be3c2c1419068802f17943429615002e0aec274401787c629a2006c00d002e007c2748cf90d0e1a14a7e401f801a0134136804500a6016c00f8c59071e328a00fc049001a0134001804500a6005cb0693bd011e05240a5801f00c600bc325806500a1018e9de86750d9614c2017c00d009a000c022801700a609b40ee828505de24d200fc053277a077413682732ac2023c07884d5273a136c00f8861050a109c90f83ad05de152c02584470a6600bc11f92830d9500be01782b1227a0f847b5405b801a0114026800300a6005c13683cb18dd0116006804d002e070c022804904e63e4404780f1098209b47f08ecf19f2000cb0693bd03ba0b9c0e9805b00c60a1433b806500de0bec809406f8c9e3a04a2d87fb1f5e1c54399934480cb00ac16e813913460c843274063898233e402780511d0207643fd938d0fcd011600180172c1a0114024966506e20f62030c371170d016e320864b00de13ac272852700a9011600b800d000658347b5805b008a012202dc0170386003402682672ac2179467c82ab00c101561d183a6809b003400b933f009a13a4305897b19c101360068017267e016c026806300aa1a141ba8cf880c7003402d804d1ed6014c00b933f08fe180c1ba80618092138c294906680ab55847b58425000607742f2808f01e2093c13b849d03a6465c92580491a3e02742bc8060809b01940069561002e014c02685c700c50136ab085e50006015412681dd011e1124026842705be021c0b684af017a020c0248677042e033413582b6810f000c16f83cd061207fc95f4065801a55842de85bf00b6140c031c1d30006179405e910f0142012202dc01711be0c1202ad29d05460b72022d57b06e9005e006808f01e2018c00181b7037e4ef4b078055070e0034ab0801700c606dc00185e5054e0ab4022827d060a0bf47a38199200d0116006801700c606dcab081bf00ca033c22085cf054e0abc0018273008a016c75781951c620bec761405b80060b9c02d8f371ed23dc479183fb01de26b40ac8f4705f6393202dc19500060b9c02d93451cb20bec7c4405b8e561c3402d40459f02)))) (q (q (ReplayFast.packedGroup 6 0x6cabd843501b1006e00c86c9006208ac04b8009002e0f8c00d82bb2d0a4e0c2c9401b812e03449ae8079003500c6ab3918502aa00243a6956700325cdc0188233019a2c5404c8ec11d8a130c75e4031aace001c14c4027804e46f49248598804f106420b823280372354883820880330c6c00bd60d00130e0435c86bb07c61b2400b8009066a235400c831b0112401a00cc339066a0e041bf868503ba047c00c807308f6035c11992ef263e452c060832a8033009c1af4009802e006411980a907020dfc35d83e30d921a1400d800912c1006e2468685003626fc004c35904a2583c18d8485200e09e4004401b8bde0b0c4e1835900750066054801707020dfc35c83e30d0a1aac12c81ef133625541828731058609b48b8401786fe0e04aed8017066a00e200bc0190702005c41092bf0a521ae401888d500d6059c27283e30d56006c81a4031803252f400b83810a5214ac35d83e30c6e022c3258821257e48a434288d5118600c41288342806303dc1398279012a15842cd8efd203240b481390351d860cdc68c40198702208495f86b90d0a077400c401b84b2027a00bc6b9002e0e040ee8821257e1a1400cc4e706ba229200bc381104248a4294852b0d721b2400b86bb07c652f400c80470036139425a8662803352f41c092290d92005c35d852b003214a435c807307c64cd4018902d206a406476184c5123500c635c86c9002e01cc1bf86bb07c601ac98f80b1006200f4461401b803201cc1bf80c305a207ec2cc803d1f4a230ca44801b1245011e36486ab02ce01bc099403d86660dfc12886852ac203dc139827900121534241807d00f601e407c823300be13eca3580c3042208641bd403187c61b2400b80b107020dfc1288039008e4ff4ab0927f006200f410940b187020dfc12883350072011cab08de1016243bc01840d785b60d74b07847b0072011c6f0823280e70dfc18d934b27920d74b07939700e503569a084bb297a14c2066c40927410326a44903c806708a401980e7073622b2062c6c92479030e1f280c52d42120c27194050465030611c862c81770c6c1b3960d01730dc40c240ad86e6000c4ce8981053102ae2f1918906c259b41c2409b86f257e2047c37300063c7425d8489133900460b9801080ff1164290845c80d70044001902124522084035802b027e01bc047842b00eb000c6b3406f827e00ac00181d724522084035801120420404079800f085640e473780ad2056382c6d1851d1b565d1481d9033202e119c200828d026a21342198cfb0452089480e903d0aaa3e32015c523002240d4291801100ea404c0019021002248a4410806b03ae03cc080806f0a52148c03a802b256a01fc09384c11d8639ac8138d9f1f8e1fec38986ff1c0a119c14680c080ff000c9888e6b204e38146cf902d1d86119cab68109098a433c0f0402b800600ac03f8483118604ec089802d07d617fc24385c9068a53f4809407f80060482015c8c321c204ec08a802b2d9e019e10b806680eb000c291806f2452208403580112042026c001852310424aa43658d8d00e901be00181d701e648a4410806b0022408403780ab0006148c41086c9000638147e3807f2e8a3834809828d12bd01fe03f90068157000c0378523245220840358011013704fc461406f8006208491481d70202408494c859900d60044037813f015501be001902103ae04049148821002201ac04d813f00dd026e008813f013501be94c85990006313403783652e8a463cb82815304320a4c5b740ab8006026c6268797031a0b64053c12b06e5026e001896b133604ac737407f808e07b2008c003002101be3cb88d3034e0002034d457074900f603d9397060a2352018d27f0a1623541828179006225544a7895912c2254425582ec806326ec01881a31bce3cac1458f368063398472d828b1b990016023800527fa09441a1864105c600e4009838106fa06dc03780312c1e000c47685270a524cf401e80b100fd00f628e8529007a40e2018c0f904a21794059835f0a4e09f401891250a3a01a402a84831a8d01be0028251068618e4037930d0a461d92037c2510072004c0da847d036e0df4002960f00060e041a18639008e1a1c320813705c64ff407c806f0bca02cc13e8031007a026c30c849d2512420c0e983a300aa2e141f1945d01860a6204dd035089e148c75080a680ff02ac04d406f84a200e400981b508fa0014b0780030702011c0378103014d01be128847d2c1e000c12883430c721a1c320813701f202dc28580a70052028cb4c403d82e643f201cc251000a0d0c171864b0c72583c9fe8047104248a401c803d0bca02cc1af844f04fa00c4ad080b910c215b47d2403d800a00e4291933d0a1500e612880050686192c32082e3256e011c07c81d702ea139491488210d0e13a488286392c1e04dc9fe9189007a080cad685e5078e01fc29580b1007240d201ec251000a0d0c31c80470d0e583c320813701f2075c0ba91890c960b8c95b84e524522084009910527fa177c13e803d0a56099405d80b3093a111c01894552b42218430085fd0a0100f62ef84e906ce14b406480b70a9a00a435d9125077e00f41c583c504c604840f4806e819302cc0bd40058026011c07c81b1000a0944aa594eb191622940648523017236343654005802606c402380c90a46) (ReplayFast.packedGroup 6 0x164294851d0a4e00a422b8cd7121100a60b6802903ae012604480410a522f52014ce2700060d7402040259af201246bc85fb01f202dc014839d04e609b400795611e3a38ac7c980e1044a0094855809b013e0fc41fe83bf2101027e74f90ab02c200d4ab08e2b1bae1b5c5d591e12d324d9c00e958104c5026e1738011207100966bc839d04da003c2fd827301f202dc7c982252ac238ac0708e9f006a3c7485880250052375c293960b214242041fd81f90dfa1b9c0ac8ed92d8640e2024c4c1013217ec07c80b700520e74139826d001e55846eb80a30596420474f8e2b1f260384112809b1db20124855969907fa587a024cf1d098217ec29384d90092428204dc7fb02b21c4c094950d2142149c855409985c214c4299817101fa532a01bced9006e419c0da853080575c140158530806f0d9cb828149006e00ae0d6802b1e39002e0058b2e812f002c122409580160daa047c00b170d022e0058b688103002c0404089801609ba043c00b0c9d01fe005919a80f7002c53f40798016252203bc00b154d01d60058a9680e7002c4a6406f80162df2033c00b143901860058aa280b7002c54e403d8016142a015d3c5216206cc71584c10056016c29680e308ce07e426c86fd0e02424c3bb87a507ea4eac20d8495073e420421880a28057419c030803d0a4e14ac0d9817903a601ac17390ab1c563a7c6bc810b02c209b400e802b2d32038414681312766352a01ec52b02f20e740ea94c300c236f43618641252600f2030c0bb2071016e01c90a08077016c01d8009253248f433a922900c259fc03c9267256d018691494c32cfd016e005803b0012204c2df85b3253248f433a8685036a0e040e984e303f64d34b3f82ff224610249ac803d0a5a4a4c285864f00fd00ee02184f70a4e002440986750d0a10a41c0805b007a01846b9803a80c30a640049299248e0d1c0e5836700c2019c4ed8a0d00422372033c3990ee21b640fb8815254901860058a1d117e2a9a02fc38108aa237202ec6f70019016e005825d27f207742574039801600e2023c00b00c100fe00582ba807b002c00188ed06ca000439c88fc807707fc9c5403786ce4c74a6c9038802f17f40048812801700dc01d8509007a005c01f9247018a2374980849f0532002c392403f807e011c01b8017237618c4aa980c7007a4f5c1c088dd261a16b41a3866f1281011e01e88d4807f00dc063803d002e23549eb88dd093e051201ec017260200f400189b0807b005c980803f0006063400b80d5007a011c001833e808f029c71f403f802e127c01b403d898e005c9808003031a005c0b4831b1dfd00de01e845f006e02b44768047053100f622f84ce8077005c252403788be005c93984bb0a12438c1b08037000601d401d803d12fa26844d989711786026a01ec01724e6142425d829921c60d8401b8075000600ec01e89751302258a01ec0030bd60db401e8b1d12ce05a401f403d800600f4b168968807b000c1b6812b07123a0a01dc003156a25cc4b2898302fa122201bc01724e6142446a89090532005c93980370a121974871805d007a016cac084832ac200ec9fa855d08264c7c11d403b8532005c93990e30cba142401b805d007a00ec46e405b8532005c93990e30cba142401b805d007a2374958803b84d20b0c01d403d849a033c241958128de4ac40fe82690ae65b9a00bc299002e00f40bf845f0005010e00b8298807b0f8c9de8373053200240218d8d008e000c24b80ab0079011e33e91ab0cd624cc49c892305a62064255865880870f8c9de8373053217ac004834706c200f48d58835107219ac05c848b11f624cc16991c11036016c1cb86d32262165c16082c7058a1e64102801702b623741e782410b5e55dcb7394750a1e245c248846e807b4ef400181db0712083c0c68f0880770f8c007402b83aa074c77981b31fee37e4021800f0a5614a47f68ff301c607e437e848d1fee13b4200852d0f6a1c1c7f98e61006a058408586e700763f94ae68087025e0b9c015403b843a347c9d38fe880730024365402786b2235200bc8d5004e270c00b89c508be02b2013c027002e591a013c02706e600e498089c30076235201cc979002e271401383732602270c1ed88d4804f0b9c00b89c5015a235200bc0090072270c00b8373004e463c92c895e804f23544e1837306b60d940004017801223544d88039138600ec4bc820f06a6009c40290dd002d00ee1ae80be8073002401c930106e500e600488d505ce0c340c6820f011d00c609393c70645009e34786910c3e18842d18077065d006e16e80ca803308641064017852e2352004c6ab06521aac12c80090d92006414c8a85002e2c9c14a89fb2cca010412f40198d921aac12c80090e9a17f4339838305322a1411188a113f5005e542834d0445002600b80390032002400d92b7266a049c08c86752e7a0d1200dc019063600e400483e30e9a2084aef80668033005c01894b100121d3400d801907c600ec14382570c0a1d8c97a9181004e18c413695d9041252246d082071c1100ee0048019002e0f8c01d800311ba0dbc809403b87c61b2446a808904120ef480340318036006400483e300622ddc05040318012005c34296730c72190428a401b806200641f186ab003600e49ae95f1119900e600b843a8037002401880170d56)) (q (ReplayFast.packedGroup 6 0x6600c8127009e015c293802b836a00aa00cc52703aa074c02b8033257e01a49ac94d9171608d4007803700325a74008401980320224271800303ba0fa4891855b005a04e4b4c94b9216500de0e994d9001e4afc11a81d526b22e2c00182e700ae06c40db80d28067149c001803f036206dc01d804900e24d34271960f070e1024918842903fe0c2c019822d07d100ce0e98409064e003c12682870a4e015c24e8c9b2dce02648c68e2b006e42ac6e38033216500fe2938003003202249a684e3007e11e40e4820d21e2558c185403f8a4e006404484e3081210a49a6800307d200b44d1820c804f07bc27383228043355414c401f80a600fa00bc05300b50026021802f00fa005c00f8b5f005e2a540049665141a009c14a401f812e002401780552cca007cb3285d1005e108c02c94190956202c40288110f521eec36f95eb003201241b384ed0042194c01384bd007d0166b3285d1005e2a1416b89fa80ab00bc03e401f94fa21dc4f6401780724a62004c02f0012010c00b804100f10026037802f00ee002403380950529002600480428027017402a851d0a4614842608f0b1da2418400f905f021a0784387803d23ba10c40098e8309722fec82d844f1b6d004e29180132d56405a02ac0430392014c006803e80a70184021800300a6594402c807280a7014c035804300aa0184001805906361a1c14382550072382c1038da300be018cb748507059a4e5a031c28700061864260806503a604ec73781271d921fec38986ff27da40ac02b903880bf018402c805300720c6c0218003050e382c1038da304a24cfc1a2825b04da09e431c88030c2a0ad411892a70191014e035804300aa016403080030636018c029805f2ca2033c0364073863601d2031c04300c2000c02c831b00c601ccb2880758072405a039c06b0086015402c806100060c6cb5b806d8c3200e4032c32309ee13e4193835080c701ac021805500c2000c02c831b04a206bc1a2805f2ca2033c30c934d0a52147481c405f80be01661b3806100da23b4021805506fa016414c806500c501b60308003008501ae01c8061063640ea032c4f300f1018eaab807280c300e41ae829900c20d74128911b2c1e010c1be81e480c3094488d800f00c20df40214061805e0e2c161805880bf00e4234405d8386010a02dc09b008500c606786070906135c018405983be0d740338039014100be01c802f0085013e23880888093016400c40458c8a013a01dc08d0111002600493d680633864031402f806259da009c001002611a401f401380263d940cc81a31e163a0cb0990168027004c0b990168027004c017834700d64a7c135803b008a0a3cb0e403b804e0d1c017801300d64a7c1a5902120d2006403f80750a2201ec0448cff009e133454f9067241209c41a0881b0c0e4acc3ee806113b6486c02d402f9b6e00bc0d2819f1eca558c7854013868e405c50d8f6502e6004c01d806b005e0bf413d403b8026405c1a380a300bd004e009834714363d9480b800f004e0064256929f007e01fc1a5906900ea144403d8061058639c44ed4013a02e0d1c50d8f6502e601ac4769017068e286c7b2817300d60d241a3801311f500a601d8018800b14a40328005000202040328005009202a4014817503aa10a45c58235271601741c381b72db5012627b9229009200fa002c065000a094407f806d29920b6c0524065805205d403280ff00da466427b835d007e02248e440658aae14a428e852711920a6202ec5290a3a419c4108083005214740ba83750176107402e80648053029c00c803b005214a49e58239046a4e2c35f8641053502a607f935900d9029e00c80a7015200fc1c08820815305d401f835d0631029e00c803b011a20849e5405f80be00fa051d60d007d02860138000813f063c15c409b800600fa013c35906ae026c4768347004e4a1446e9257013e19acb4588170db24a84498835906ae026c4768347004e4a1446e809f0cd65a2c40b86d92542583c0bc9257117a247a04fc3591296026c1ac8031001259dc46a409b86b200fa03ec041007f01e401f83a9129500fe180800927ae2352010c2e50023010c1618011007e019a008c06700060d1c1ae89db00fa287c00883670042283203ec87500cd01561c0801980124914008c0092e0a01f43618019236a015400880411256245447c88dd128a24fa03ec07d002226ba03ec011001246d4b82805512ba26e44c785a9134d01a611e92be80230024b8291b500aa004436180190082051446e401180125c14003832300125c148da88d500d2577cb069335043600441064069abb6002400788d500aa5c148da82c313b6255c4ad8959107a124c4a9405f982201a202cc00900760c8a018c0190702010a00cc009231e017c339801921da01640048dad0062083200cc059001219cc33a805f06a24cd4410801880b3016402fd60d0635016600480591b7a19cc1a881af00be0a449b780090d8a16cc31886731b7a0d440d7829121e2430423980c880b300245ea86730c624bbc98f91bd2bb211cca6c80c880ab0024aa9403f86b200e40004029805201f40b684fa8053149c28e80590136015404f80290a52161401f861921610156205805507d60f9c55085591c324c1c2ff854c813f1564241403f800e4a649eb803f1ed609d425089148137) (q (ReplayFast.packedGroup 5 0x10c02081dd2862001c9cd800d013a14cc01e84f70bca070402e800b049a434415980bd06060bec13f8cc909a500360028001064a016c0ee80430082000ca18800700124e6c022801102fa3c7428e96cf0012000419280430082001402d81dd000650c4003939b001600440be8f1d007a4b641b18139005a0fa49ac8efe80170e1c1ba801280134f1400240018002014c04a40078d0a19d417f4001800a005c0ee80010d0a00bc02180410cea009a000c01700020d74554809f00ed0016002805300860104003802900160e1c01e800925b20044255800d001e023c5f6807a8023022c04f8b6a801b014c00280070086010400581b5005200f402d851d269a4a4c1a38431001206dc0d8836703961304b1d817d0e3a3a9c71f8ddb0fd206a2005c053008601040038029000a0034005803d001202bc02392d90ba218cc40287bb001e58fc1b68b0a801f027c554400d80a6010c020800700520dd4005c005000e1474830800320be1004741803502c2014c021804100520754a1884c1007a002425c812520b6113c6b88db7024e06bc6c984e31da2375c68f821d24a50026598809f0015001e0028053008601040118009000e13dc01e8003286200341ba8327001e0d441c785570d25003602d8003053a44fc2cf961d012202d408e804b07ba3504532400780a6010c0208005007a179401184f7000650c40038c13078606f44cc824d064e0414010400780a6010c02d8041000a008c27b803d000650c42608443089e02d405982cb2566012c10e8387006202f4193800f058e001c6eb800d0b3e58743af93b507ba041c043869316de2e2cae381cd11e635dc929400d80060d3c2ee84e10c021642003c1bd05660d3c0494005800614cc29680052071000e02180110646000c00380888007004419184150006077402b84f9001a0064aa496791abe09cc0488de1276a007400a805305ba2a84042859f08965874028874b0b7a045c2b240198bf634d40f74015882a5524b3c8d5f276a0062006c011064613e420a800300ae190433b84db001a552400a967921e2006607e8b8b0615003600681c0802b004419184150006077402b95492cf2357c6f0844d04e60074218945506164f341658f7b1f7642cc8408f93039a073c2c582e92eb50046293800300324a640448033002a06c409381af269a138cab184090852350400782b50021005600c9299011200cc33b852703aa074c00180570056191432584b3096a011494980251af2021421f844d009a071c3a58601002a15f437884dd003500ae044802b09c900ce00c92990112149c00180570056149cb67934d09c612d420489a30851) (ReplayFast.packedGroup 0 0x3e0a6401c8009000a000c000832500b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35817 : (runProg 6 (evenMask 217) (s35817,get4 s35817 0) p35817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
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
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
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
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h28 h32 h46 h60 h64 h78 h86 h91 h96 h106 h109 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35817 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R Z7689 u28 28),(R u1 Z4 1)⟩,⟨(R u86 Z908 86),(R Z5277 u109 109),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1836 4),Z6182,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2845 117),(R Z6985 u28 28),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4502 u60 60) u124 124),(R (R Z7814 u46 46) u64 64),(R u68 Z172 68)⟩,⟨(R u86 Z1126 86),(R (R Z5543 u106 106) u109 109),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2024 u111 111),Z6410,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7141 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4839 u78 78) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1330,(R (R Z5744 u60 60) u124 124),Z1330,Z1330⟩,⟨(R Z2318 u46 46),Z6602,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3390,Z7353,Z3390,Z3390⟩⟩,⟨⟨(R Z620 u15 15),(R Z4993 u15 15),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1595,Z5868,Z1595,Z1595⟩,⟨Z2666,(R Z6792 u64 64),Z2666,Z2666⟩,⟨Z3639,(R Z7497 u46 46),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3975 u15 15) u78 78),(R Z7713 u28 28),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),Z5312,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1879 53),(R Z6249 u28 28),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2918 57),(R Z7021 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z225,(R (R Z4609 u60 60) u124 124),(R (R Z7839 u46 46) u64 64),Z225⟩,⟨Z1160,(R (R (R Z5581 u60 60) u120 120) u124 124),Z1160,Z1160⟩,⟨(R u112 Z2065 112),(R Z6478 u46 46),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3204,(R (R Z7171 u64 64) u111 111),Z3204,Z3204⟩⟩,⟨⟨Z436,(R (R (R Z4864 u78 78) u106 106) u120 120),Z436,Z436⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5767 u106 106) u109 109),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2495 112),Z6666,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3469,Z7398,Z3469,Z3469⟩⟩,⟨⟨Z663,(R (R Z5020 u15 15) u106 106),Z663,Z663⟩,⟨(R u1 Z1663 1),Z5990,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2724 53),(R Z6837 u28 28),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3691,(R Z7579 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4084 u15 15) u106 106),(R Z7747 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R (R Z5374 u106 106) u109 109),Z1023,Z1023⟩,⟨Z1957,Z6298,Z1957,Z1957⟩,⟨(R u121 Z2938 121),Z7070,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z304,Z4730,Z304,Z304⟩,⟨Z1182,(R (R Z5683 u109 109) u120 120),Z1182,Z1182⟩,⟨Z2189,(R (R Z6520 u28 28) u46 46),Z2189,Z2189⟩,⟨Z3259,(R Z7243 u28 28),Z3259,Z3259⟩⟩,⟨⟨Z493,(R (R (R Z4895 u60 60) u78 78) u124 124),Z493,Z493⟩,⟨Z1497,(R (R Z5804 u60 60) u124 124),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6722,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3506,(R Z7435 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z5053 u15 15) u120 120),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1761,Z6054,Z1761,Z1761⟩,⟨(R u117 Z2745 117),(R Z6874 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3738,(R Z7635 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4214 u106 106),(R Z7790 u64 64),(R u4 Z155 4)⟩,⟨(R u86 Z1105 86),Z5407,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1977,(R Z6348 u64 64),Z1977,Z1977⟩,⟨(R u121 Z2981 121),(R Z7114 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4785 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5714 u60 60) u106 106) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2236 u111 111),(R Z6556 u46 46),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3341,Z7297,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z561 4),(R Z4935 u15 15),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u86 Z1535 86),(R Z5831 u109 109),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2611,Z6746,Z2611,Z2611⟩,⟨Z3589,(R Z7457 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z843 65),(R Z5250 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1803,(R Z6126 u28 28),Z1803,Z1803⟩,⟨(R u117 Z2787 117),(R Z6935 u28 28),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3801,(R Z7656 u46 46),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R (R Z7694 u28 28) u111 111),(R u1 Z11 1)⟩,⟨(R u27 Z935 27),Z5284,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1851 68),Z6202,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2857 u120 120),(R Z6990 u28 28),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u1 Z176 1),Z4520,(R Z7819 u46 46),(R u1 Z176 1)⟩,⟨Z1134,(R Z5551 u109 109),Z1134,Z1134⟩,⟨(R Z2028 u111 111),Z6430,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3158,Z7147,Z3158,Z3158⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4846 u60 60) u78 78) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1337,(R (R Z5750 u60 60) u124 124),Z1337,Z1337⟩,⟨(R u112 Z2388 112),(R Z6618 u111 111),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3417,(R Z7366 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z5002 u15 15) u106 106),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5914,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2673,(R Z6814 u46 46),Z2673,Z2673⟩,⟨Z3645,(R (R Z7518 u28 28) u46 46),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3994 u78 78),(R Z7721 u28 28),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R Z5353 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),Z6258,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2926 57),(R (R Z7031 u46 46) u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z249 u22 22),(R (R (R Z4640 u60 60) u109 109) u124 124),(R Z7844 u46 46),(R Z249 u22 22)⟩,⟨Z1164,(R (R Z5585 u60 60) u124 124),Z1164,Z1164⟩,⟨(R u57 Z2086 57),(R Z6490 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3209,Z7190,Z3209,Z3209⟩⟩,⟨⟨Z453,(R (R Z4868 u78 78) u109 109),Z453,Z453⟩,⟨Z1469,(R (R (R (R Z5783 u60 60) u106 106) u120 120) u124 124),Z1469,Z1469⟩,⟨(R u112 Z2499 112),Z6682,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3475,(R Z7412 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R Z676 u46 46),(R (R (R Z5026 u15 15) u60 60) u124 124),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1700 65),Z6006,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2729 53),(R Z6844 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3710,(R (R Z7587 u28 28) u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4106 u15 15) u120 120),(R Z7762 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5380 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1964,Z6309,Z1964,Z1964⟩,⟨(R u121 Z2943 121),Z7074,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z321,(R (R Z4739 u15 15) u78 78),Z321,Z321⟩,⟨(R Z1205 u22 22),(R (R Z5695 u60 60) u124 124),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2202,(R (R Z6532 u28 28) u64 64),Z2202,Z2202⟩,⟨(R u112 Z3293 112),(R (R Z7247 u28 28) u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z526,(R (R (R Z4901 u60 60) u78 78) u124 124),Z526,Z526⟩,⟨(R u32 Z1501 32),Z5810,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2560,(R Z6728 u111 111),Z2560,Z2560⟩,⟨Z3545,(R (R Z7441 u28 28) u111 111),Z3545,Z3545⟩⟩,⟨⟨(R Z757 u111 111),(R Z5198 u106 106),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1765,Z6078,Z1765,Z1765⟩,⟨(R u117 Z2751 117),(R Z6883 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3753,(R (R Z7640 u28 28) u111 111),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4242 u60 60) u124 124),(R (R Z7795 u64 64) u111 111),(R u68 Z160 68)⟩,⟨(R u86 Z1113 86),(R Z5413 u120 120),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1990,Z6362,Z1990,Z1990⟩,⟨(R u57 Z3011 57),(R Z7123 u28 28),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4794 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1305,Z5719,Z1305,Z1305⟩,⟨(R Z2240 u111 111),Z6562,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3355,(R Z7306 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4944 u15 15) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R (R (R Z5835 u60 60) u109 109) u124 124),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2635,Z6769,Z2635,Z2635⟩,⟨Z3595,(R Z7464 u46 46),Z3595,Z3595⟩⟩,⟨⟨Z859,(R Z5260 u109 109),Z859,Z859⟩,⟨Z1814,Z6142,Z1814,Z1814⟩,⟨(R u53 Z2807 53),Z6959,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3823,(R Z7669 u46 46),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R Z7700 u28 28),(R u1 Z15 1)⟩,⟨Z956,(R Z5291 u109 109),Z956,Z956⟩,⟨(R u68 Z1859 68),(R Z6218 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2880 u64 64),Z7001,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4565 u106 106),(R (R Z7827 u46 46) u111 111),(R u65 Z206 65)⟩,⟨Z1146,Z5558,Z1146,Z1146⟩,⟨Z2036,(R Z6446 u64 64),Z2036,Z2036⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7155 u111 111),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4850 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u27 Z1358 27),(R Z5755 u106 106),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2415,Z6634,Z2415,Z2415⟩,⟨Z3425,(R Z7380 u111 111),Z3425,Z3425⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z5009 u15 15) u60 60) u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1620 32),Z5966,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6823,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3671,(R Z7535 u46 46),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4026 u78 78),(R Z7725 u28 28),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),(R Z5363 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,Z6274,Z1924,Z1924⟩,⟨(R u121 Z2930 121),(R Z7049 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u86 Z257 86),(R (R Z4682 u60 60) u124 124),(R (R (R Z7850 u46 46) u64 64) u111 111),(R u86 Z257 86)⟩,⟨Z1174,Z5662,Z1174,Z1174⟩,⟨(R u57 Z2102 57),(R Z6494 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3234 u64 64),Z7200,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z464,(R (R Z4877 u78 78) u109 109),Z464,Z464⟩,⟨Z1473,(R (R (R Z5787 u60 60) u106 106) u124 124),Z1473,Z1473⟩,⟨(R u112 (R Z2503 u111 111) 112),(R (R Z6697 u46 46) u64 64),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3493,Z7424,Z3493,Z3493⟩⟩,⟨⟨Z734,(R (R (R (R Z5033 u15 15) u60 60) u109 109) u124 124),Z734,Z734⟩,⟨Z1723,(R Z6018 u111 111),Z1723,Z1723⟩,⟨(R u53 Z2736 53),Z6850,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3725,(R Z7604 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4114 u15 15),(R Z7766 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5388,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1969,Z6322,Z1969,Z1969⟩,⟨(R u57 Z2951 57),Z7080,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z328,(R (R (R Z4743 u15 15) u78 78) u109 109),Z328,Z328⟩,⟨Z1235,Z5700,Z1235,Z1235⟩,⟨Z2215,Z6541,Z2215,Z2215⟩,⟨Z3321,(R Z7264 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R Z543 u91 91),(R Z4925 u15 15),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1507,(R (R Z5814 u60 60) u124 124),Z1507,Z1507⟩,⟨Z2600,(R Z6737 u28 28),Z2600,Z2600⟩,⟨Z3566,Z7445,Z3566,Z3566⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z5207,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1788,Z6094,Z1788,Z1788⟩,⟨(R u53 Z2755 53),Z6904,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3763,Z7644,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4302 u60 60) u124 124),Z7801,(R u68 Z164 68)⟩,⟨(R u86 Z1118 86),Z5417,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2003,Z6378,Z2003,Z2003⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7128,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4798 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1316,Z5723,Z1316,Z1316⟩,⟨(R Z2266 u60 60),(R Z6568 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3373,Z7333,Z3373,Z3373⟩⟩,⟨⟨(R u68 Z587 68),(R Z4951 u15 15),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R (R (R Z5857 u60 60) u120 120) u124 124),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2648,Z6781,Z2648,Z2648⟩,⟨Z3615,(R Z7475 u46 46),Z3615,Z3615⟩⟩,⟨⟨(R Z887 u22 22),Z5267,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1818,(R Z6156 u46 46),Z1818,Z1818⟩,⟨(R u53 Z2817 53),(R Z6970 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3829,(R Z7677 u64 64),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R (R Z7708 u28 28) u46 46),(R u65 Z21 65)⟩,⟨(R Z968 u91 91),(R (R Z5304 u60 60) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1864 68),Z6234,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2884 u64 64),Z7010,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4578 u60 60) u106 106) u124 124),(R Z7834 u111 111),(R u65 Z213 65)⟩,⟨Z1154,Z5572,Z1154,Z1154⟩,⟨(R Z2055 u48 48),Z6456,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3198,(R Z7163 u46 46),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z427 65),(R Z4858 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5763 u106 106) u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2491 112),(R Z6650 u64 64),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3441,(R (R Z7392 u46 46) u111 111),Z3441,Z3441⟩⟩,⟨⟨Z655,(R (R Z5015 u15 15) u106 106),Z655,Z655⟩,⟨(R (R u32 Z1630 32) u64 64),Z5982,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6830 u28 28),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3684,(R Z7574 u46 46),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4039 u60 60) u78 78) u124 124),(R (R (R Z7729 u28 28) u46 46) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5370 u60 60) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1948 u46 46),Z6286,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2934 121),Z7058,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z281,(R Z4714 u120 120),Z281,Z281⟩,⟨Z1178,(R Z5671 u106 106),Z1178,Z1178⟩,⟨Z2151,(R Z6506 u28 28),Z2151,Z2151⟩,⟨Z3244,Z7228,Z3244,Z3244⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4891 u60 60) u78 78) u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1485,(R (R (R Z5793 u60 60) u109 109) u124 124),Z1485,Z1485⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6706 u64 64) u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3500,(R Z7431 u111 111),Z3500,Z3500⟩⟩,⟨⟨Z742,(R (R Z5047 u15 15) u120 120),Z742,Z742⟩,⟨Z1736,Z6034,Z1736,Z1736⟩,⟨(R u117 Z2741 117),Z6857,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3732,(R Z7619 u46 46),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4190,(R Z7773 u111 111),(R u4 Z150 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z5394 u60 60) u109 109) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1973,(R Z6336 u46 46),Z1973,Z1973⟩,⟨(R u57 Z2955 57),(R Z7091 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z333,(R (R Z4750 u15 15) u78 78),Z333,Z333⟩,⟨(R u57 Z1254 57),(R (R Z5706 u60 60) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2224,Z6549,Z2224,Z2224⟩,⟨Z3331,(R (R Z7289 u46 46) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4929 u15 15) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1516 32),(R (R (R Z5825 u60 60) u109 109) u124 124),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2607,Z6742,Z2607,Z2607⟩,⟨Z3574,(R Z7450 u111 111),Z3574,Z3574⟩⟩,⟨⟨Z811,(R Z5231 u120 120),Z811,Z811⟩,⟨Z1792,Z6114,Z1792,Z1792⟩,⟨(R u53 Z2761 53),(R Z6928 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3786,(R Z7648 u46 46),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4410 u60 60) u124 124),Z7806,(R u68 Z168 68)⟩,⟨(R u86 Z1122 86),(R Z5534 u109 109),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2010,(R Z6398 u64 64),Z2010,Z2010⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7134 u111 111),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4822 u78 78) u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1325,(R Z5730 u109 109),Z1325,Z1325⟩,⟨(R u112 Z2275 112),(R Z6588 u46 46),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3382,(R Z7344 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z599,(R (R (R Z4976 u15 15) u60 60) u124 124),Z599,Z599⟩,⟨Z1568,(R (R (R Z5863 u60 60) u120 120) u124 124),Z1568,Z1568⟩,⟨Z2660,Z6787,Z2660,Z2660⟩,⟨Z3632,(R Z7484 u46 46),Z3632,Z3632⟩⟩,⟨⟨Z894,(R (R Z5273 u106 106) u120 120),Z894,Z894⟩,⟨(R u4 Z1828 4),(R Z6168 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2821 53),(R Z6978 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3837,(R Z7683 u46 46),Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R Z7691 u28 28),(R u1 Z5 1)⟩,⟨Z914,(R Z5281 u120 120),Z914,Z914⟩,⟨(R u4 Z1837 4),(R Z6190 u28 28),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2846 117),(R Z6986 u28 28),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4503 u60 60) u124 124),(R (R Z7816 u64 64) u111 111),(R u68 Z173 68)⟩,⟨(R u86 Z1127 86),(R (R Z5547 u106 106) u120 120),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2025 u111 111),Z6418,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7144 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4840 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1331,(R (R (R Z5747 u60 60) u120 120) u124 124),Z1331,Z1331⟩,⟨(R Z2319 u46 46),Z6606,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3412,Z7356,Z3412,Z3412⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4994 u15 15) u109 109),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1599,(R (R (R Z5869 u60 60) u120 120) u124 124),Z1599,Z1599⟩,⟨Z2667,(R Z6795 u28 28),Z2667,Z2667⟩,⟨Z3641,(R Z7501 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3982 u78 78),(R (R Z7714 u28 28) u46 46),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),(R Z5330 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),(R Z6250 u28 28),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2920 57),(R Z7023 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z228,(R (R Z4612 u60 60) u124 124),(R (R Z7841 u64 64) u111 111),Z228⟩,⟨Z1161,(R Z5582 u120 120),Z1161,Z1161⟩,⟨(R u112 Z2067 112),(R Z6480 u46 46),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3205,(R Z7172 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z440,(R (R (R (R Z4865 u60 60) u78 78) u106 106) u124 124),Z440,Z440⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5776 u60 60) u106 106) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 Z2496 112),(R Z6670 u64 64),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3470,(R Z7407 u46 46),Z3470,Z3470⟩⟩,⟨⟨Z664,(R (R Z5021 u15 15) u109 109),Z664,Z664⟩,⟨(R u65 Z1689 65),Z5994,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2725 53),(R (R Z6838 u28 28) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3692,(R Z7582 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4088 u15 15),(R Z7753 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1036 53),(R Z5377 u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1959,Z6302,Z1959,Z1959⟩,⟨(R u121 Z2939 121),(R Z7071 u28 28),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z306 u15 15),Z4732,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u32 Z1191 32),(R (R (R Z5684 u60 60) u109 109) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2194,(R Z6526 u28 28),Z2194,Z2194⟩,⟨(R Z3260 u111 111),(R (R Z7244 u28 28) u46 46),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4896 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1498,Z5806,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6724,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3538,(R Z7438 u28 28),Z3538,Z3538⟩⟩,⟨⟨(R Z754 u111 111),(R (R (R Z5054 u15 15) u60 60) u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1762 u106 106),(R Z6058 u28 28),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2747 117),(R (R Z6878 u46 46) u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3739,(R Z7637 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4222 u109 109),(R (R Z7791 u46 46) u111 111),(R u4 Z156 4)⟩,⟨(R u86 Z1107 86),(R (R Z5409 u60 60) u124 124),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1982,Z6350,Z1982,Z1982⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7117 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4787 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1280 121),(R Z5715 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2237 u111 111),(R Z6557 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3351,Z7301,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z564 4),(R Z4938 u15 15),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u86 Z1544 86),(R (R (R (R Z5832 u60 60) u109 109) u120 120) u124 124),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2613,(R Z6747 u64 64),Z2613,Z2613⟩,⟨Z3591,Z7459,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5255 u60 60) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,Z6129,Z1805,Z1805⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6936,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3803,(R Z7659 u64 64),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R Z7695 u28 28),(R u1 Z12 1)⟩,⟨Z940,(R (R Z5288 u109 109) u120 120),Z940,Z940⟩,⟨(R u68 Z1853 68),Z6206,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2865,(R (R Z6991 u28 28) u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z180 1),(R Z4538 u120 120),Z7821,(R u1 Z180 1)⟩,⟨Z1135,(R Z5555 u120 120),Z1135,Z1135⟩,⟨(R Z2029 u111 111),(R Z6434 u46 46),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7148 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4847 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1338,(R (R Z5751 u60 60) u124 124),Z1338,Z1338⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6622,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3420,(R Z7369 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5003 u15 15),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5954,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2678,(R Z6818 u28 28),Z2678,Z2678⟩,⟨Z3647,(R Z7520 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4011 u78 78) u106 106),(R (R Z7722 u28 28) u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z5358,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),Z6262,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2927 57),(R (R Z7033 u46 46) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z250,(R Z4647 u109 109),(R (R Z7845 u46 46) u64 64),Z250⟩,⟨Z1165,Z5586,Z1165,Z1165⟩,⟨(R u57 Z2089 57),(R Z6491 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3211,(R Z7191 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z459,(R (R (R Z4873 u60 60) u78 78) u124 124),Z459,Z459⟩,⟨Z1470,(R (R Z5784 u106 106) u120 120),Z1470,Z1470⟩,⟨(R u112 Z2500 112),(R Z6686 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3488,(R Z7419 u46 46),Z3488,Z3488⟩⟩,⟨⟨(R Z677 u46 46),(R Z5028 u15 15),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1703 65),Z6010,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2731 53),(R Z6845 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3712,(R Z7593 u46 46),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4108 u15 15) u120 120),(R (R Z7763 u46 46) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5381 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1965,Z6310,Z1965,Z1965⟩,⟨(R u121 Z2944 121),Z7076,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z322,(R (R Z4740 u15 15) u78 78),Z322,Z322⟩,⟨(R u86 Z1209 86),Z5696,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2207,Z6533,Z2207,Z2207⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7253 u46 46),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z532,(R (R (R Z4902 u60 60) u78 78) u124 124),Z532,Z532⟩,⟨(R u32 Z1503 32),(R (R (R Z5811 u60 60) u120 120) u124 124),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2576,Z6732,Z2576,Z2576⟩,⟨Z3547,(R Z7442 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z758,(R Z5200 u109 109),Z758,Z758⟩,⟨Z1776,Z6082,Z1776,Z1776⟩,⟨(R u117 Z2752 117),(R Z6890 u28 28),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3754,(R Z7641 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4246,(R Z7796 u64 64),(R u68 Z161 68)⟩,⟨(R u86 Z1114 86),(R Z5414 u120 120),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1995,Z6366,Z1995,Z1995⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7124 u28 28) u46 46),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4795 u78 78) u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1310 u28 28),Z5720,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R Z2241 u111 111),(R Z6565 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3357,(R Z7316 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4948 u15 15) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1555 32),(R (R (R Z5836 u60 60) u109 109) u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2639,(R Z6775 u46 46),Z2639,Z2639⟩,⟨Z3596,Z7466,Z3596,Z3596⟩⟩,⟨⟨Z864,(R Z5264 u120 120),Z864,Z864⟩,⟨Z1815,Z6146,Z1815,Z1815⟩,⟨(R u53 Z2808 53),(R Z6960 u28 28),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3826,(R Z7672 u64 64),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R (R Z7701 u28 28) u46 46),(R u1 Z17 1)⟩,⟨(R Z964 u91 91),Z5298,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1860 68),(R Z6222 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2881 u64 64),(R Z7005 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4566 u106 106),(R (R Z7829 u46 46) u64 64),(R u65 Z207 65)⟩,⟨Z1150,(R (R Z5562 u109 109) u120 120),Z1150,Z1150⟩,⟨Z2040,(R Z6450 u28 28),Z2040,Z2040⟩,⟨(R Z3183 u46 46),(R Z7159 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4851 u78 78) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u27 Z1363 27) u28 28),(R Z5756 u106 106),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨Z2418,(R Z6638 u46 46),Z2418,Z2418⟩,⟨Z3427,(R Z7384 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R Z651 u109 109),(R Z5011 u15 15),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 (R Z1627 u28 28) 32),Z5970,(R u32 (R Z1627 u28 28) 32),(R u32 (R Z1627 u28 28) 32)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6825 u46 46),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3675,(R (R Z7563 u46 46) u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4034 u78 78) u120 120),(R (R Z7726 u28 28) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z5364,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,(R Z6278 u46 46),Z1937,Z1937⟩,⟨(R u121 Z2931 121),(R Z7052 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u86 Z264 86),Z4686,(R (R Z7851 u46 46) u64 64),(R u86 Z264 86)⟩,⟨Z1175,(R (R Z5668 u106 106) u120 120),Z1175,Z1175⟩,⟨(R u121 Z2123 121),(R Z6497 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3235 u64 64),Z7220,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z466,(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124),Z466,Z466⟩,⟨Z1474,(R Z5788 u106 106),Z1474,Z1474⟩,⟨(R u112 (R Z2504 u111 111) 112),(R (R Z6698 u46 46) u64 64),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3495,Z7427,Z3495,Z3495⟩⟩,⟨⟨Z736,(R (R Z5035 u15 15) u109 109),Z736,Z736⟩,⟨Z1729,Z6022,Z1729,Z1729⟩,⟨(R u117 Z2737 117),(R Z6852 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3726,(R Z7608 u46 46),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4116 u15 15),(R (R Z7767 u64 64) u111 111),(R u4 Z144 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5389,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1970,Z6326,Z1970,Z1970⟩,⟨(R u57 Z2952 57),(R Z7081 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z329,(R (R Z4746 u15 15) u78 78),Z329,Z329⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2217,Z6542,Z2217,Z2217⟩,⟨Z3323,Z7272,Z3323,Z3323⟩⟩,⟨⟨(R Z544 u91 91),(R Z4926 u15 15),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1510,(R (R Z5815 u60 60) u124 124),Z1510,Z1510⟩,⟨Z2601,Z6738,Z2601,Z2601⟩,⟨Z3569,Z7446,Z3569,Z3569⟩⟩,⟨⟨(R u112 Z791 112),(R Z5225 u106 106),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1789,Z6102,Z1789,Z1789⟩,⟨(R u53 Z2756 53),(R Z6906 u28 28),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3778,Z7645,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4398,(R Z7802 u64 64),(R u68 Z165 68)⟩,⟨(R u86 Z1119 86),(R Z5528 u120 120),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2004,(R Z6386 u46 46),Z2004,Z2004⟩,⟨(R u121 Z3036 121),Z7129,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4814 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1317,(R Z5726 u109 109),Z1317,Z1317⟩,⟨(R (R Z2267 u48 48) u60 60),Z6570,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3375,(R Z7339 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z589 68),(R Z4967 u15 15),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1562 32),(R (R Z5860 u60 60) u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2649,(R Z6782 u28 28),Z2649,Z2649⟩,⟨Z3616,Z7477,Z3616,Z3616⟩⟩,⟨⟨Z888,(R Z5268 u106 106),Z888,Z888⟩,⟨(R u4 Z1822 4),(R Z6158 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2818 53),(R Z6971 u28 28),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3830,(R Z7678 u46 46),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R Z7710 u28 28),(R u65 Z22 65)⟩,⟨(R Z969 u91 91),(R (R (R Z5307 u60 60) u120 120) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1865,Z6238,Z1865,Z1865⟩,⟨(R u57 Z2914 57),(R Z7013 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4581 u106 106),Z7835,(R u65 Z214 65)⟩,⟨Z1155,(R (R Z5574 u60 60) u124 124),Z1155,Z1155⟩,⟨(R Z2056 u48 48),Z6462,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3199,(R (R Z7167 u46 46) u111 111),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4859 u78 78) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z5764 u106 106) u109 109) u120 120),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2492 112),Z6654,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3446,(R Z7393 u46 46),Z3446,Z3446⟩⟩,⟨⟨Z657,(R (R (R Z5017 u15 15) u106 106) u120 120),Z657,Z657⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5985 u28 28),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6833 u28 28),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3686,Z7576,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4040 u60 60) u78 78) u124 124),(R (R (R Z7731 u28 28) u64 64) u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),Z5371,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1949 u46 46),(R Z6290 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2935 121),Z7062,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z291,(R (R Z4721 u60 60) u124 124),Z291,Z291⟩,⟨Z1179,Z5675,Z1179,Z1179⟩,⟨(R Z2157 u46 46),(R Z6510 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3246,(R Z7237 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z490 u106 106),(R Z4892 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1487,(R Z5794 u109 109),Z1487,Z1487⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6710 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3501,Z7432,Z3501,Z3501⟩⟩,⟨⟨Z743,(R (R (R Z5048 u15 15) u60 60) u124 124),Z743,Z743⟩,⟨Z1738,Z6038,Z1738,Z1738⟩,⟨(R u117 Z2742 117),Z6861,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3733,(R (R Z7629 u46 46) u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4198,(R Z7775 u64 64),(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R Z5395 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,(R Z6338 u111 111),Z1974,Z1974⟩,⟨(R u57 Z2956 57),(R Z7103 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z334,(R (R Z4774 u78 78) u106 106),Z334,Z334⟩,⟨(R u121 Z1268 121),Z5707,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2225,Z6550,Z2225,Z2225⟩,⟨Z3335,(R Z7292 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u4 Z551 4),(R Z4932 u15 15),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1519,(R Z5827 u109 109),Z1519,Z1519⟩,⟨Z2608,Z6743,Z2608,Z2608⟩,⟨Z3575,Z7451,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5232 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1796,Z6118,Z1796,Z1796⟩,⟨(R u117 Z2784 117),(R Z6931 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3787,(R Z7649 u111 111),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4414,Z7810,(R u68 Z169 68)⟩,⟨(R u86 Z1123 86),(R Z5538 u120 120),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2013,Z6402,Z2013,Z2013⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7135,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4823 u60 60) u78 78) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1326,(R Z5731 u109 109),Z1326,Z1326⟩,⟨(R (R Z2292 u106 106) u124 124),Z6594,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3384,(R Z7347 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z605,(R Z4977 u15 15),Z605,Z605⟩,⟨(R u27 Z1571 27),(R Z5864 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2661,(R Z6789 u46 46),Z2661,Z2661⟩,⟨Z3633,(R (R Z7485 u46 46) u64 64),Z3633,Z3633⟩⟩,⟨⟨(R u86 Z895 86),(R (R (R Z5274 u60 60) u106 106) u124 124),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1831 4),Z6170,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2822 53),(R Z6981 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3841,(R (R Z7684 u46 46) u64 64),Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R Z7692 u28 28),(R u1 Z7 1)⟩,⟨Z917,(R (R Z5282 u60 60) u124 124),Z917,Z917⟩,⟨(R u4 Z1838 4),Z6193,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2847 117),(R (R Z6988 u28 28) u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4514 u106 106),(R Z7817 u64 64),(R u68 Z174 68)⟩,⟨(R u86 Z1128 86),(R (R (R Z5548 u60 60) u106 106) u124 124),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2026,Z6422,Z2026,Z2026⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7145,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z384,(R (R Z4841 u78 78) u109 109),Z384,Z384⟩,⟨Z1335,(R Z5748 u120 120),Z1335,Z1335⟩,⟨(R Z2320 u46 46),Z6610,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3413,(R Z7358 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z637,(R (R (R Z4999 u15 15) u60 60) u124 124),Z637,Z637⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R (R Z5870 u60 60) u120 120) u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2670,(R Z6802 u46 46),Z2670,Z2670⟩,⟨Z3642,Z7502,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3986 u78 78),(R (R Z7715 u28 28) u111 111),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R (R Z5337 u60 60) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),Z6253,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2921 57),(R Z7026 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z230,(R Z4626 u109 109),(R Z7842 u64 64),Z230⟩,⟨Z1162,(R Z5583 u120 120),Z1162,Z1162⟩,⟨(R u112 Z2071 112),Z6486,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3206,(R Z7184 u46 46),Z3206,Z3206⟩⟩,⟨⟨Z447,(R (R Z4866 u78 78) u106 106),Z447,Z447⟩,⟨Z1447,(R Z5778 u106 106),Z1447,Z1447⟩,⟨(R u112 Z2497 112),(R Z6674 u46 46),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3471,Z7409,Z3471,Z3471⟩⟩,⟨⟨Z666,(R Z5023 u15 15),Z666,Z666⟩,⟨(R u65 Z1692 65),Z5998,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2726 53),Z6839,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3696,(R (R Z7584 u28 28) u46 46),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4092 u15 15) u109 109),(R Z7756 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5378 u106 106) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1961,(R Z6305 u28 28),Z1961,Z1961⟩,⟨(R u121 Z2940 121),Z7072,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z316,(R (R Z4735 u15 15) u78 78),Z316,Z316⟩,⟨(R u32 Z1200 32),(R Z5686 u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2196,(R (R Z6529 u28 28) u64 64),Z2196,Z2196⟩,⟨(R Z3261 u111 111),(R (R Z7245 u28 28) u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z520,(R (R (R (R Z4898 u60 60) u78 78) u120 120) u124 124),Z520,Z520⟩,⟨Z1499,(R (R Z5808 u60 60) u124 124),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6725,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3539,(R Z7439 u28 28),Z3539,Z3539⟩⟩,⟨⟨(R Z755 u111 111),(R (R (R Z5055 u15 15) u60 60) u124 124),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R Z1763 u106 106),Z6061,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2748 117),(R Z6879 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3741,(R Z7638 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4230,(R Z7792 u46 46),(R u4 Z157 4)⟩,⟨(R u86 Z1108 86),Z5410,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1984,(R Z6358 u28 28),Z1984,Z1984⟩,⟨Z2999,(R Z7118 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4789 u78 78) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1282 u91 91),(R Z5716 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2238 u111 111),(R Z6558 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3352,(R Z7303 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z574 68),(R Z4940 u15 15),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5833 u109 109) u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2623,(R Z6760 u46 46),Z2623,Z2623⟩,⟨Z3593,(R Z7460 u64 64),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z851 65),(R Z5258 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,Z6130,Z1808,Z1808⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6940,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3806,(R Z7663 u46 46),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3877,(R (R Z7696 u28 28) u64 64),(R u1 Z13 1)⟩,⟨Z944,(R (R (R Z5289 u60 60) u109 109) u124 124),Z944,Z944⟩,⟨(R u68 Z1854 68),Z6210,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2871,(R Z6997 u46 46),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z186 1),(R Z4540 u120 120),(R Z7822 u64 64),(R u1 Z186 1)⟩,⟨Z1137,(R (R Z5556 u60 60) u124 124),Z1137,Z1137⟩,⟨Z2030,(R Z6438 u111 111),Z2030,Z2030⟩,⟨(R Z3180 u64 64),(R Z7149 u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4848 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1339,Z5752,Z1339,Z1339⟩,⟨Z2412,(R Z6626 u64 64),Z2412,Z2412⟩,⟨Z3422,(R Z7373 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z5004 u15 15) u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1609 32),Z5958,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2679,Z6819,Z2679,Z2679⟩,⟨Z3649,(R (R Z7521 u28 28) u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4016 u78 78),(R (R Z7723 u28 28) u46 46),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),(R (R Z5360 u60 60) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),Z6266,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2928 57),(R (R Z7035 u64 64) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z251 u22 22),Z4674,(R (R Z7847 u64 64) u111 111),(R Z251 u22 22)⟩,⟨Z1169,(R (R Z5660 u60 60) u124 124),Z1169,Z1169⟩,⟨(R u57 Z2095 57),(R Z6492 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3232 u64 64),Z7196,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z461,(R Z4874 u78 78),Z461,Z461⟩,⟨Z1471,(R (R Z5785 u106 106) u120 120),Z1471,Z1471⟩,⟨(R u112 (R Z2501 u111 111) 112),(R (R Z6690 u46 46) u111 111),(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3489,Z7421,Z3489,Z3489⟩⟩,⟨⟨Z732,(R (R Z5030 u15 15) u109 109),Z732,Z732⟩,⟨Z1706,(R Z6014 u46 46),Z1706,Z1706⟩,⟨(R u53 Z2732 53),Z6846,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3713,(R Z7596 u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4110 u15 15) u60 60) u124 124),(R Z7764 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5386 u120 120),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1966,Z6314,Z1966,Z1966⟩,⟨(R u121 Z2945 121),(R Z7078 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z323,(R (R (R Z4741 u15 15) u78 78) u106 106),Z323,Z323⟩,⟨(R u86 Z1211 86),(R Z5698 u120 120),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2208,Z6537,Z2208,Z2208⟩,⟨Z3317,(R Z7256 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z540 u91 91),(R Z4903 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1504 32),(R Z5812 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2581,Z6733,Z2581,Z2581⟩,⟨Z3550,(R (R Z7443 u28 28) u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u32 Z770 32),(R (R Z5205 u60 60) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1782,(R Z6086 u46 46),Z1782,Z1782⟩,⟨Z2753,(R Z6897 u46 46),Z2753,Z2753⟩,⟨Z3756,(R (R Z7642 u28 28) u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4282 u109 109),Z7797,(R u68 Z162 68)⟩,⟨(R u86 Z1116 86),(R (R Z5415 u60 60) u124 124),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1998,Z6370,Z1998,Z1998⟩,⟨(R u57 Z3013 57),(R Z7126 u28 28),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4796 u60 60) u78 78) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1311 u28 28),(R Z5721 u120 120),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2242,(R Z6566 u64 64),Z2242,Z2242⟩,⟨Z3359,(R Z7328 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4949 u15 15) u60 60) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1557 32),(R Z5837 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2645,Z6777,Z2645,Z2645⟩,⟨Z3613,Z7468,Z3613,Z3613⟩⟩,⟨⟨Z879,(R (R Z5265 u60 60) u124 124),Z879,Z879⟩,⟨Z1816,Z6150,Z1816,Z1816⟩,⟨(R u53 Z2809 53),Z6964,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3827,(R Z7674 u46 46),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R Z7703 u28 28),(R u1 Z18 1)⟩,⟨Z966,(R (R Z5300 u60 60) u124 124),Z966,Z966⟩,⟨(R u68 Z1862 68),Z6226,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2882,(R Z7008 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4574 u106 106) u120 120),(R (R Z7831 u64 64) u111 111),(R u65 Z208 65)⟩,⟨Z1151,(R (R (R Z5563 u60 60) u109 109) u124 124),Z1151,Z1151⟩,⟨(R Z2052 u48 48),Z6453,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3196,(R Z7160 u111 111),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4855 u78 78) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u27 Z1364 27) u28 28),(R (R (R Z5758 u60 60) u106 106) u124 124),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z6642 u111 111),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3428,(R Z7387 u64 64),Z3428,Z3428⟩⟩,⟨⟨Z653,(R (R Z5012 u15 15) u106 106),Z653,Z653⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z5974,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R Z2715 u120 120),(R Z6828 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3677,(R Z7567 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4037 u60 60) u78 78) u124 124),(R (R (R Z7727 u28 28) u46 46) u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5365 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1945 u46 46),(R Z6280 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2932 121),Z7053,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u86 Z270 86),(R (R Z4697 u60 60) u124 124),(R (R Z7852 u64 64) u111 111),(R u86 Z270 86)⟩,⟨Z1176,(R (R (R Z5669 u60 60) u106 106) u124 124),Z1176,Z1176⟩,⟨(R u121 Z2125 121),(R Z6498 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3237,(R Z7223 u46 46),Z3237,Z3237⟩⟩,⟨⟨Z469,(R (R Z4881 u78 78) u109 109),Z469,Z469⟩,⟨Z1476,(R Z5790 u109 109),Z1476,Z1476⟩,⟨(R u112 (R Z2505 u111 111) 112),(R (R Z6700 u46 46) u64 64),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3496,Z7428,Z3496,Z3496⟩⟩,⟨⟨Z737,(R Z5042 u15 15),Z737,Z737⟩,⟨Z1734,(R Z6026 u64 64),Z1734,Z1734⟩,⟨(R u117 Z2738 117),(R Z6853 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3727,(R Z7615 u111 111),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4118 u15 15),(R Z7768 u64 64),(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),(R Z5392 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1971,Z6330,Z1971,Z1971⟩,⟨(R u57 Z2953 57),(R Z7084 u28 28),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z330,(R (R (R (R Z4748 u15 15) u60 60) u78 78) u124 124),Z330,Z330⟩,⟨(R u57 Z1242 57),(R Z5703 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,Z6545,Z2219,Z2219⟩,⟨Z3325,Z7276,Z3325,Z3325⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4927 u15 15) u106 106),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1512 32),Z5816,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2602,Z6739,Z2602,Z2602⟩,⟨Z3570,Z7447,Z3570,Z3570⟩⟩,⟨⟨(R u112 Z793 112),Z5226,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1790,Z6106,Z1790,Z1790⟩,⟨(R u53 Z2758 53),Z6910,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3780,Z7646,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4406 u120 120),Z7803,(R u68 Z166 68)⟩,⟨(R u86 Z1120 86),(R (R Z5529 u60 60) u124 124),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2007,(R Z6390 u111 111),Z2007,Z2007⟩,⟨(R u121 Z3037 121),Z7131,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4815 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1319,(R (R Z5728 u109 109) u120 120),Z1319,Z1319⟩,⟨(R (R Z2268 u48 48) u60 60),Z6578,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3376,(R Z7342 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4969 u15 15) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u27 Z1564 27),(R (R Z5861 u60 60) u124 124),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2658,Z6783,Z2658,Z2658⟩,⟨Z3619,(R Z7478 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z5269 u106 106) u109 109),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u4 Z1825 4),Z6162,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2819 53),Z6972,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3833,(R Z7681 u64 64),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R (R Z7711 u28 28) u64 64),(R u65 Z23 65)⟩,⟨Z970,(R (R Z5310 u60 60) u124 124),Z970,Z970⟩,⟨Z1871,Z6242,Z1871,Z1871⟩,⟨(R u57 Z2916 57),Z7017,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4586 u106 106),(R (R Z7837 u46 46) u111 111),(R u65 Z218 65)⟩,⟨Z1157,Z5575,Z1157,Z1157⟩,⟨(R u112 Z2058 112),Z6469,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3200,(R Z7168 u46 46),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R (R Z5765 u60 60) u106 106) u109 109) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2493 112),(R Z6658 u46 46),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3451,(R (R Z7394 u46 46) u64 64),Z3451,Z3451⟩⟩,⟨⟨Z658,(R (R (R (R Z5018 u15 15) u60 60) u106 106) u124 124),Z658,Z658⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z5986 u28 28),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨(R u53 Z2721 53),(R Z6834 u28 28),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3689,(R Z7577 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4053 u15 15),(R (R Z7732 u28 28) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),Z5372,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1952,(R Z6292 u64 64),Z1952,Z1952⟩,⟨(R u121 Z2936 121),(R Z7064 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4722 u60 60) u124 124),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1180,(R (R Z5677 u60 60) u124 124),Z1180,Z1180⟩,⟨(R Z2159 u46 46),(R Z6514 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3255,(R Z7241 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4893 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1495,(R Z5795 u109 109),Z1495,Z1495⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6716,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3503,(R Z7433 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z745,(R (R (R (R Z5051 u15 15) u60 60) u120 120) u124 124),Z745,Z745⟩,⟨Z1744,Z6042,Z1744,Z1744⟩,⟨(R u117 Z2743 117),(R Z6870 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3735,(R Z7633 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4206,(R Z7783 u46 46),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R Z5396 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1975,Z6342,Z1975,Z1975⟩,⟨(R u121 Z2977 121),(R Z7107 u28 28),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4781 u60 60) u78 78) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),(R Z5708 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,(R Z6553 u46 46),Z2230,Z2230⟩,⟨Z3337,Z7295,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4933 u15 15) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u86 Z1531 86),(R (R Z5828 u109 109) u120 120),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2609,(R Z6744 u46 46),Z2609,Z2609⟩,⟨Z3577,(R Z7452 u64 64),Z3577,Z3577⟩⟩,⟨⟨(R u1 Z817 1),(R Z5248 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1799,Z6122,Z1799,Z1799⟩,⟨(R u117 Z2785 117),Z6933,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3789,Z7650,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4490,(R (R Z7812 u46 46) u111 111),(R u68 Z170 68)⟩,⟨(R u86 Z1124 86),(R (R Z5539 u60 60) u124 124),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2016,(R Z6406 u28 28),Z2016,Z2016⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7136 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4824 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1328,(R (R Z5740 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2310,(R Z6598 u64 64),Z2310,Z2310⟩,⟨Z3385,(R (R Z7349 u28 28) u46 46),Z3385,Z3385⟩⟩,⟨⟨Z609,(R Z4978 u15 15),Z609,Z609⟩,⟨Z1593,(R (R Z5866 u60 60) u124 124),Z1593,Z1593⟩,⟨Z2663,(R Z6790 u111 111),Z2663,Z2663⟩,⟨Z3635,(R Z7488 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R u86 Z897 86),(R Z5275 u106 106),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1833 4),Z6174,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2843 117),(R Z6982 u28 28),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3854,(R (R Z7686 u64 64) u111 111),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R (R Z7693 u28 28) u46 46),(R u1 Z8 1)⟩,⟨(R u27 Z922 27),Z5283,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u68 Z1848 68),Z6194,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2848 117),(R (R Z6989 u28 28) u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z175,Z4517,Z7818,Z175⟩,⟨Z1129,(R Z5550 u106 106),Z1129,Z1129⟩,⟨(R Z2027 u111 111),Z6426,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7146,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z387,(R (R Z4845 u78 78) u120 120),Z387,Z387⟩,⟨Z1336,(R Z5749 u120 120),Z1336,Z1336⟩,⟨Z2321,(R Z6614 u46 46),Z2321,Z2321⟩,⟨Z3415,(R Z7361 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z639,(R Z5001 u15 15),Z639,Z639⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5872 u60 60) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2672,(R Z6807 u28 28),Z2672,Z2672⟩,⟨Z3644,(R Z7514 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3988 u78 78),(R (R Z7719 u28 28) u46 46),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),Z5338,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),Z6254,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2922 57),(R Z7028 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z237,(R (R (R Z4637 u60 60) u109 109) u124 124),(R (R Z7843 u46 46) u111 111),Z237⟩,⟨Z1163,(R (R Z5584 u60 60) u124 124),Z1163,Z1163⟩,⟨(R Z2079 u120 120),(R Z6489 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3208,(R Z7187 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z452,(R (R Z4867 u78 78) u106 106),Z452,Z452⟩,⟨Z1450,(R (R (R Z5780 u60 60) u106 106) u124 124),Z1450,Z1450⟩,⟨(R u112 Z2498 112),(R Z6678 u111 111),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3472,Z7411,Z3472,Z3472⟩⟩,⟨⟨Z669,(R (R Z5025 u15 15) u120 120),Z669,Z669⟩,⟨(R u65 Z1698 65),Z6002,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2728 53),Z6842,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3707,(R Z7586 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4104 u15 15),(R Z7758 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1039 53),(R (R (R Z5379 u60 60) u106 106) u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1963,(R Z6306 u28 28),Z1963,Z1963⟩,⟨(R u121 Z2942 121),Z7073,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z317,(R (R Z4737 u15 15) u78 78),Z317,Z317⟩,⟨(R u32 Z1202 32),(R Z5694 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2198,(R (R Z6530 u28 28) u64 64),Z2198,Z2198⟩,⟨(R Z3263 u111 111),(R Z7246 u28 28),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z523,(R (R Z4899 u78 78) u120 120),Z523,Z523⟩,⟨Z1500,Z5809,Z1500,Z1500⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6727 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3540,(R (R Z7440 u28 28) u46 46),Z3540,Z3540⟩⟩,⟨⟨(R Z756 u111 111),(R Z5056 u15 15),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1764 u106 106),Z6070,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2749 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3750,(R (R Z7639 u28 28) u46 46),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4240 u120 120),(R (R Z7793 u46 46) u64 64),(R u4 Z158 4)⟩,⟨(R u86 Z1110 86),(R (R (R Z5412 u60 60) u120 120) u124 124),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1986,Z6361,Z1986,Z1986⟩,⟨(R u57 Z3010 57),(R Z7119 u28 28),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4793 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1288,(R Z5717 u109 109),Z1288,Z1288⟩,⟨Z2239,Z6561,Z2239,Z2239⟩,⟨Z3353,Z7305,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4942 u15 15) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1553,(R (R Z5834 u109 109) u120 120),Z1553,Z1553⟩,⟨Z2634,Z6764,Z2634,Z2634⟩,⟨Z3594,Z7462,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z854 65),Z5259,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1813,Z6138,Z1813,Z1813⟩,⟨Z2806,(R Z6942 u46 46),Z2806,Z2806⟩,⟨Z3809,(R Z7666 u64 64),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R Z7699 u28 28),(R u1 Z14 1)⟩,⟨Z950,(R Z5290 u109 109),Z950,Z950⟩,⟨(R u68 Z1857 68),Z6214,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2878,(R Z7000 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4544 u60 60) u124 124),(R Z7824 u111 111),(R u65 Z202 65)⟩,⟨Z1143,Z5557,Z1143,Z1143⟩,⟨Z2033,Z6442,Z2033,Z2033⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7151 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4849 u78 78) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1340,(R (R Z5753 u106 106) u109 109),Z1340,Z1340⟩,⟨Z2413,Z6630,Z2413,Z2413⟩,⟨Z3424,(R Z7379 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5008 u15 15) u120 120),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1614 32),Z5962,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2696,Z6821,Z2696,Z2696⟩,⟨Z3651,(R Z7530 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4018 u78 78) u109 109),(R (R Z7724 u28 28) u111 111),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),Z5362,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1919 u109 109),Z6270,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2929 57),(R Z7042 u28 28),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z254 u22 22),(R (R Z4681 u60 60) u124 124),(R (R Z7849 u46 46) u111 111),(R Z254 u22 22)⟩,⟨Z1172,Z5661,Z1172,Z1172⟩,⟨(R u57 Z2100 57),(R Z6493 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3233 u64 64),(R Z7198 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z462,(R Z4875 u78 78),Z462,Z462⟩,⟨Z1472,(R (R (R Z5786 u60 60) u106 106) u124 124),Z1472,Z1472⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z6694 u46 46),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3491,(R Z7423 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z733,(R (R (R Z5032 u15 15) u109 109) u120 120),Z733,Z733⟩,⟨Z1712,(R Z6016 u46 46),Z1712,Z1712⟩,⟨(R u53 Z2735 53),(R Z6847 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3719,(R Z7601 u46 46),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4112 u15 15) u60 60) u124 124),(R (R Z7765 u46 46) u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5387 u60 60) u124 124),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1968,Z6318,Z1968,Z1968⟩,⟨Z2946,(R Z7079 u111 111),Z2946,Z2946⟩⟩,⟨⟨Z327,(R (R Z4742 u15 15) u78 78),Z327,Z327⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5699 u60 60) u124 124),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2210,Z6538,Z2210,Z2210⟩,⟨Z3319,(R Z7261 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z541,(R Z4921 u15 15),Z541,Z541⟩,⟨Z1506,(R Z5813 u120 120),Z1506,Z1506⟩,⟨Z2585,Z6734,Z2585,Z2585⟩,⟨Z3563,Z7444,Z3563,Z3563⟩⟩,⟨⟨(R u32 Z772 32),Z5206,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1787,(R Z6090 u111 111),Z1787,Z1787⟩,⟨(R u53 Z2754 53),(R Z6898 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3757,Z7643,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4301 u60 60) u124 124),(R Z7800 u111 111),(R u68 Z163 68)⟩,⟨(R u86 Z1117 86),(R (R Z5416 u60 60) u124 124),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2001,Z6374,Z2001,Z2001⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7127 u28 28) u64 64),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4797 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1315,(R (R Z5722 u60 60) u124 124),Z1315,Z1315⟩,⟨(R Z2264 u48 48),(R Z6567 u64 64),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3372,(R Z7332 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z586 68),(R Z4950 u15 15),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u27 Z1558 27) 32),(R (R Z5854 u60 60) u124 124),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2647,(R Z6778 u64 64),Z2647,Z2647⟩,⟨Z3614,Z7472,Z3614,Z3614⟩⟩,⟨⟨(R Z885 u22 22),Z5266,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1817,(R Z6154 u46 46),Z1817,Z1817⟩,⟨(R u53 Z2810 53),(R Z6967 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3828,Z7676,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R (R Z7704 u28 28) u64 64),(R u65 Z20 65)⟩,⟨(R Z967 u91 91),(R Z5303 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1863 68),(R Z6230 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2883 u64 64),Z7009,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4577 u60 60) u106 106) u124 124),(R Z7832 u64 64),(R u65 Z212 65)⟩,⟨Z1153,(R Z5564 u109 109),Z1153,Z1153⟩,⟨Z2053,Z6454,Z2053,Z2053⟩,⟨Z3197,(R Z7162 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4856 u60 60) u78 78) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1367 27),(R Z5760 u106 106),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6646,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3430,(R Z7388 u46 46),Z3430,Z3430⟩⟩,⟨⟨Z654,(R (R (R Z5013 u15 15) u106 106) u109 109),Z654,Z654⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z5978,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R Z2716 u124 124),(R Z6829 u28 28),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3683,Z7568,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4038 u60 60) u78 78) u124 124),(R (R Z7728 u28 28) u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5369 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1947,(R Z6282 u111 111),Z1947,Z1947⟩,⟨(R u121 Z2933 121),(R Z7057 u28 28),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z276 u78 78),Z4702,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1177,(R Z5670 u106 106),Z1177,Z1177⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z6502 u28 28),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z3242,(R Z7227 u28 28),Z3242,Z3242⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4882 u78 78) u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1479,(R (R Z5792 u109 109) u120 120),Z1479,Z1479⟩,⟨(R u112 Z2506 112),(R Z6702 u111 111),(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3498,(R Z7430 u46 46),Z3498,Z3498⟩⟩,⟨⟨Z739,(R (R (R Z5044 u15 15) u60 60) u124 124),Z739,Z739⟩,⟨Z1735,Z6030,Z1735,Z1735⟩,⟨(R u117 Z2740 117),(R Z6855 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3729,Z7616,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4120 u15 15),(R Z7772 u46 46),(R u4 Z149 4)⟩,⟨(R u117 Z1064 117),(R (R Z5393 u109 109) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1972,(R Z6334 u46 46),Z1972,Z1972⟩,⟨(R u57 Z2954 57),Z7087,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z332,(R (R Z4749 u15 15) u78 78),Z332,Z332⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5705 u60 60) u124 124),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2223,Z6546,Z2223,Z2223⟩,⟨Z3327,(R Z7282 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z546,(R Z4928 u15 15),Z546,Z546⟩,⟨(R u32 Z1513 32),(R Z5823 u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2606,Z6740,Z2606,Z2606⟩,⟨Z3572,(R Z7449 u46 46),Z3572,Z3572⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5227 u109 109),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1791,Z6110,Z1791,Z1791⟩,⟨(R u53 Z2759 53),(R Z6916 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3782,Z7647,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4409 u60 60) u124 124),(R Z7805 u111 111),(R u68 Z167 68)⟩,⟨(R u86 Z1121 86),Z5533,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2009,Z6394,Z2009,Z2009⟩,⟨(R u121 Z3039 121),(R Z7133 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4816 u78 78) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1320,(R (R (R Z5729 u60 60) u109 109) u124 124),Z1320,Z1320⟩,⟨(R u112 Z2273 112),(R Z6586 u46 46),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3380,(R Z7343 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z592 68),(R Z4970 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u27 Z1566 27),Z5862,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2659,Z6784,Z2659,Z2659⟩,⟨Z3620,(R (R Z7483 u46 46) u111 111),Z3620,Z3620⟩⟩,⟨⟨(R u86 Z891 86),(R Z5272 u106 106),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u4 Z1827 4),(R Z6166 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2820 53),Z6976,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3835,(R (R Z7682 u46 46) u111 111),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R Z7712 u28 28),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R (R Z5311 u60 60) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),Z6246,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2917 57),(R Z7018 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4604,(R Z7838 u46 46),(R u65 Z219 65)⟩,⟨Z1158,(R (R Z5578 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u112 Z2061 112),Z6470,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3203,(R (R Z7169 u46 46) u64 64),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4862 u78 78) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5766 u106 106) u109 109),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u112 Z2494 112),(R Z6662 u111 111),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3454,(R Z7397 u64 64),Z3454,Z3454⟩⟩,⟨⟨Z660,(R (R Z5019 u15 15) u106 106),Z660,Z660⟩,⟨Z1659,Z5989,Z1659,Z1659⟩,⟨(R u53 Z2722 53),(R (R Z6835 u28 28) u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3690,(R Z7578 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4080 u15 15),(R Z7740 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1018,(R Z5373 u106 106),Z1018,Z1018⟩,⟨Z1954,Z6294,Z1954,Z1954⟩,⟨(R u121 Z2937 121),(R Z7067 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4726 u60 60) u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1181,Z5679,Z1181,Z1181⟩,⟨(R Z2161 u46 46),(R (R Z6518 u28 28) u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3258 u111 111),(R Z7242 u28 28),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4894 u78 78) u120 120),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1496,Z5802,Z1496,Z1496⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6719,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3505,(R Z7434 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z748,(R (R Z5052 u15 15) u120 120),Z748,Z748⟩,⟨(R Z1760 u106 106),Z6050,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2744 117),(R Z6873 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3737,(R Z7634 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4210,(R Z7786 u64 64),(R u4 Z154 4)⟩,⟨(R u86 Z1104 86),(R (R Z5405 u60 60) u124 124),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1976,(R Z6346 u64 64),Z1976,Z1976⟩,⟨(R u121 Z2979 121),Z7108,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4782 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),(R (R Z5713 u106 106) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,(R Z6554 u46 46),Z2235,Z2235⟩,⟨Z3339,(R Z7296 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4934 u15 15) u60 60) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1533,(R (R (R Z5829 u60 60) u109 109) u124 124),Z1533,Z1533⟩,⟨Z2610,(R Z6745 u111 111),Z2610,Z2610⟩,⟨Z3579,Z7455,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z840 65),Z5249,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1802,(R Z6125 u28 28),Z1802,Z1802⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6934,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3792,(R Z7651 u64 64),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4501 u60 60) u124 124),(R Z7813 u46 46),(R u68 Z171 68)⟩,⟨(R u86 Z1125 86),Z5540,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2022,Z6409,Z2022,Z2022⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7139,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4825 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1329,(R Z5743 u120 120),Z1329,Z1329⟩,⟨(R Z2316 u46 46),(R Z6600 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3386,(R (R Z7352 u28 28) u64 64),Z3386,Z3386⟩⟩,⟨⟨Z619,(R (R Z4992 u15 15) u106 106),Z619,Z619⟩,⟨Z1594,(R (R Z5867 u60 60) u124 124),Z1594,Z1594⟩,⟨Z2665,Z6791,Z2665,Z2665⟩,⟨Z3637,Z7495,Z3637,Z3637⟩⟩,⟨⟨(R u86 Z901 86),(R Z5276 u106 106),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1834 4),Z6178,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2844 117),(R Z6983 u28 28),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3861,(R Z7688 u28 28),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35817 ok35817)
