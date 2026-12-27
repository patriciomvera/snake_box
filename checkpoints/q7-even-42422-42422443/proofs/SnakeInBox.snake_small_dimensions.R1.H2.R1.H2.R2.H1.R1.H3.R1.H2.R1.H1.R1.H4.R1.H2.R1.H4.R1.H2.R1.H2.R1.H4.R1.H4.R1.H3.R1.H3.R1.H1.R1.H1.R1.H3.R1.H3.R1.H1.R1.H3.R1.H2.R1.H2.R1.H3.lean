import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s9098 : Store4 := (node (node (node (node (node (lf 1138821) (lf 3522875) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 10603937822) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 1163278) (lf 7047094345) (lf 7047094345)) (lf 909387)) (node (node (lf 1630343) (lf 3375473) (lf 1630343) (lf 1630343)) (node (lf 11879686313) (lf 475190) (lf 11879686313) (lf 11879686313)) (node (lf 62128917192783) (lf 114359544709146) (lf 62128917192783) (lf 62128917192783)) (lf 13577312605488510992432)) (node (node (lf 139277) (lf 3506559) (lf 139277) (lf 139277)) (node (lf 11584825526706189451290) (lf 1015866) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 53332690034767) (lf 15638143161)) (node (node (lf 10268893333) (lf 1106046) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705591) (lf 917600) (lf 69823216705591) (lf 69823216705591)) (lf 15571132612) (lf 3547567))) (node (node (node (lf 1597603) (lf 3457359) (lf 1597603) (lf 1597603)) (node (lf 3959791659) (lf 10604232734) (lf 3959791659) (lf 3959791659)) (node (lf 15638143177) (lf 103364428267546) (lf 15638143177) (lf 15638143177)) (lf 7584194661)) (node (node (lf 7379454317793767374980) (lf 3187075) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103916265447573) (lf 786486) (lf 103916265447573) (lf 103916265447573)) (node (lf 14497120404) (lf 103366441533496) (lf 14497120404) (lf 14497120404)) (lf 974965)) (node (node (lf 1812127763) (lf 1105974) (lf 1812127763) (lf 1812127763)) (node (lf 68723570860077) (lf 13825458254) (lf 68723570860077) (lf 68723570860077)) (lf 69825498701855) (lf 208915598835820)) (node (node (lf 1302559) (lf 8926396470) (lf 1302559) (lf 1302559)) (node (lf 499761) (lf 15301853284) (lf 499761) (lf 499761)) (lf 13208400242012120989734) (lf 3195149))) (node (node (node (lf 1220741) (lf 3391835) (lf 1220741) (lf 1220741)) (node (lf 103915728511117) (lf 11543511084) (lf 103915728511117) (lf 103915728511117)) (node (lf 13960249484) (lf 107764756545596) (lf 13960249484) (lf 13960249484)) (lf 8389500973)) (node (node (lf 9887652990688889487364) (lf 3416479) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93696104730989123407855654) (lf 1032246) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1777879) (lf 974899)) (node (node (lf 810731505810817156) (lf 15435874311) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548468) (lf 14362312790) (lf 1548468) (lf 1548468)) (lf 69825364451359) (lf 1711436585663037500)) (node (node (lf 99517413531813) (lf 117656670568534) (lf 99517413531813) (lf 99517413531813)) (node (lf 1876165) (lf 1032304) (lf 1876165) (lf 1876165)) (lf 1908841) (lf 3211543))) (node (node (node (lf 188423) (lf 3424615) (lf 188423) (lf 188423)) (node (lf 103365704188044) (lf 12080332852) (lf 103365704188044) (lf 103365704188044)) (node (lf 114363102445710) (lf 1704016) (lf 114363102445710) (lf 114363102445710)) (lf 8523735143)) (node (node (lf 9961376916589078724614) (lf 3383707) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12416622745) (lf 786490) (lf 12416622745) (lf 12416622745)) (lf 1558297154224275530) (lf 8523800679)) (node (node (lf 1677910037) (lf 1106044) (lf 1677910037) (lf 1677910037)) (node (lf 4228341791) (lf 1015898) (lf 4228341791) (lf 4228341791)) (lf 6510338129) (lf 1720444884026638398)) (node (node (lf 1035920284480454790) (lf 125353252061284) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466154191170060422) (lf 117655261069366) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1049465172316979368) (lf 3359035)))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 10603986974) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 1212436) (lf 15638012103) (lf 15638012103)) (lf 909355)) (node (node (lf 79791760605869320014184452) (lf 3457393) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879686289) (lf 13825065014) (lf 11879686289) (lf 11879686289)) (node (lf 14027448465) (lf 118757591285786) (lf 14027448465) (lf 14027448465)) (lf 13577312605488510795824)) (node (node (lf 9731956877) (lf 3539327) (lf 9731956877) (lf 9731956877)) (node (lf 4094124085) (lf 1032250) (lf 4094124085) (lf 4094124085)) (lf 69825498701915) (lf 1900760)) (node (node (lf 12416393365) (lf 117656670355510) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705567) (lf 1015904) (lf 69823216705567) (lf 69823216705567)) (lf 15571132580) (lf 3383707))) (node (node (node (lf 106501) (lf 3178841) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 98967589650476) (lf 1417261) (lf 1417261)) (node (lf 6107553867) (lf 1343524) (lf 6107553867) (lf 6107553867)) (lf 8389533805)) (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 101716973625493) (lf 15435874358) (lf 101716973625493) (lf 101716973625493)) (lf 1761367) (lf 958547)) (node (node (lf 10403094675) (lf 1105978) (lf 10403094675) (lf 10403094675)) (node (lf 4094074925) (lf 14362034262) (lf 4094074925) (lf 4094074925)) (lf 52232909938767) (lf 1711436585663037500)) (node (node (lf 2080595991) (lf 125353251864634) (lf 2080595991) (lf 2080595991)) (node (lf 466993) (lf 15435956326) (lf 466993) (lf 466993)) (lf 128108608413863) (lf 3211535))) (node (node (node (lf 1351813) (lf 3490139) (lf 1351813) (lf 1351813)) (node (lf 103915460010125) (lf 11543740460) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465414) (lf 118759872987196) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7584211047)) (node (node (lf 1206973497100812292) (lf 3473789) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 93696104730989123407855638) (lf 13825065018) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14564384969) (lf 679987)) (node (node (lf 1237015) (lf 1106032) (lf 1237015) (lf 1237015)) (node (lf 1548460) (lf 14362329174) (lf 1548460) (lf 1548460)) (lf 69825364418639) (lf 1720444884563640414)) (node (node (lf 125906229502117) (lf 8926265434) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1032316) (lf 1630279) (lf 1630279)) (lf 62129454243941) (lf 3375405))) (node (node (node (lf 319495) (lf 3457383) (lf 319495) (lf 319495)) (node (lf 11812520078) (lf 12080382004) (lf 11812520078) (lf 11812520078)) (node (lf 122059751022734) (lf 1769560) (lf 122059751022734) (lf 122059751022734)) (lf 7449927759)) (node (node (lf 13892837519) (lf 3408255) (lf 13892837519) (lf 13892837519)) (node (lf 11584834534455804051498) (lf 15301640250) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1558297154224275482) (lf 8523800663)) (node (node (lf 5972893719) (lf 1032197) (lf 5972893719) (lf 5972893719)) (node (lf 8523341883) (lf 1032282) (lf 8523341883) (lf 8523341883)) (lf 6510288977) (lf 14093884494345342271550)) (node (node (lf 3825541159) (lf 94568603549726) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 7516979254) (lf 7047028807) (lf 7047028807)) (lf 909421) (lf 3391803)))) (node (node (node (node (lf 1335435) (lf 3522881) (lf 1335435) (lf 1335435)) (node (lf 15637749925) (lf 125354929586206) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 91269531746326) (lf 14564335817) (lf 14564335817)) (lf 614443)) (node (node (lf 1253521) (lf 3482023) (lf 1253521) (lf 1253521)) (node (lf 3959873587) (lf 14362001462) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 101166881374256) (lf 6107619411) (lf 6107619411)) (lf 13577312605488242360368)) (node (node (lf 11879456909) (lf 11543830572) (lf 11879456909) (lf 11879456909)) (node (lf 4094124077) (lf 13825343566) (lf 4094124077) (lf 4094124077)) (lf 53332690034719) (lf 1900728)) (node (node (lf 50031738740763) (lf 8926216246) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216672799) (lf 1032288) (lf 69823216672799) (lf 69823216672799)) (lf 15369535652) (lf 3211529))) (node (node (node (lf 172037) (lf 3277145) (lf 172037) (lf 172037)) (node (lf 90673421238059478307651620) (lf 11543167020) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1712269) (lf 103365233573926) (lf 1712269) (lf 1712269)) (lf 7584194605)) (node (node (lf 1812045835) (lf 3375485) (lf 1812045835) (lf 1812045835)) (node (lf 103915996881045) (lf 917558) (lf 103915996881045) (lf 103915996881045)) (lf 12691792317210438467608) (lf 958515)) (node (node (lf 10182836929063844724740) (lf 13825064967) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8389107765) (lf 14362083414) (lf 8389107765) (lf 8389107765)) (lf 69825364451415) (lf 208915598835772)) (node (node (lf 794655) (lf 117656670388310) (lf 794655) (lf 794655)) (node (lf 1441185969646010416) (lf 15436054630) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 15571148998) (lf 3195157))) (node (node (node (lf 1613957) (lf 3539291) (lf 1613957) (lf 1613957)) (node (lf 103365905588388) (lf 11543756844) (lf 103365905588388) (lf 103365905588388)) (node (lf 100949364644900102929465358) (lf 1540156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523751535)) (node (node (lf 11611021453) (lf 3506557) (lf 11611021453) (lf 11611021453)) (node (lf 1515577) (lf 14362001466) (lf 1515577) (lf 1515577)) (lf 14564384921) (lf 8389566565)) (node (node (lf 84023517438318590189256710) (lf 1089660) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685050028) (lf 786522) (lf 12685050028) (lf 12685050028)) (lf 122609976598687) (lf 1720444884563640382)) (node (node (lf 6641602578041397330052) (lf 8926396512) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687948871) (lf 86868935229470) (lf 56630687948871) (lf 56630687948871)) (lf 15638257893) (lf 3457325))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 12080611380) (lf 1450033) (lf 1450033)) (node (lf 122059683840142) (lf 1818718) (lf 122059683840142) (lf 122059683840142)) (lf 8523735119)) (node (node (lf 1140973581) (lf 3441023) (lf 1140973581) (lf 1140973581)) (node (lf 11584834534455804051482) (lf 15435874362) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1558297154224209946) (lf 8523800631)) (node (node (lf 466969) (lf 1089662) (lf 466969) (lf 466969)) (node (lf 8523341879) (lf 15301640288) (lf 8523341879) (lf 8523341879)) (lf 1585320401457315920) (lf 3416479)) (node (node (lf 3825541157) (lf 98966650126366) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 103363488743436) (lf 5973286981) (lf 5973286981)) (lf 893003) (lf 3473723)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 10604216350) (lf 15637881001) (lf 15637881001)) (node (lf 15638077641) (lf 1228822) (lf 15638077641) (lf 15638077641)) (lf 1630363545496010794)) (node (node (lf 1646745) (lf 3449251) (lf 1646745) (lf 1646745)) (node (lf 1482805) (lf 737334) (lf 1482805) (lf 1482805)) (node (lf 1777813) (lf 103365904662576) (lf 1777813) (lf 1777813)) (lf 13577312604388730732592)) (node (node (lf 1543675923) (lf 12080701492) (lf 1543675923) (lf 1543675923)) (node (lf 8389107771) (lf 13825441870) (lf 8389107771) (lf 8389107771)) (lf 69825498701911) (lf 1769656)) (node (node (lf 10403070090) (lf 125353251864630) (lf 10403070090) (lf 10403070090)) (node (lf 499769) (lf 15301836900) (lf 499769) (lf 499769)) (lf 13208400242012188368966) (lf 3260681))) (node (node (node (lf 1155205) (lf 3359067) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651596) (lf 11543199788) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1613965) (lf 103366441533496) (lf 1613965) (lf 1613965)) (lf 8389501029)) (node (node (lf 10403029131) (lf 3391869) (lf 10403029131) (lf 10403029131)) (node (lf 103366442524820) (lf 1015862) (lf 103366442524820) (lf 103366442524820)) (lf 1549287205854838808) (lf 974931)) (node (node (lf 12147957909) (lf 15301927012) (lf 12147957909) (lf 12147957909)) (node (lf 8389107757) (lf 14362214486) (lf 8389107757) (lf 8389107757)) (lf 69825364451407) (lf 208915598770236)) (node (node (lf 11208532131) (lf 117656670437462) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 1015920) (lf 15369543875) (lf 15369543875)) (lf 15571148966) (lf 3162391))) (node (node (node (lf 122887) (lf 3490145) (lf 122887) (lf 122887)) (node (lf 103365905588364) (lf 12080070708) (lf 103365905588364) (lf 103365905588364)) (node (lf 122059751022790) (lf 1605700) (lf 122059751022790) (lf 122059751022790)) (lf 7584211023)) (node (node (lf 774698310208405636) (lf 3359103) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416622761) (lf 737338) (lf 12416622761) (lf 12416622761)) (lf 1777817) (lf 8389566517)) (node (node (lf 1253401) (lf 1015815) (lf 1253401) (lf 1253401)) (node (lf 4228341815) (lf 917594) (lf 4228341815) (lf 4228341815)) (lf 14967029918) (lf 1720444884563509310)) (node (node (lf 1368103) (lf 125353251962980) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 113257214492726) (lf 127008023109831) (lf 127008023109831)) (lf 15638241481) (lf 3424567))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 7583703085) (lf 12080627764) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 1900648) (lf 1712209) (lf 1712209)) (lf 13577312605488510992464)) (node (node (lf 3288473615) (lf 3473791) (lf 3288473615) (lf 3288473615)) (node (lf 11584834534455803985946) (lf 917562) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 53332690034775) (lf 7986798679)) (node (node (lf 729113) (lf 1032199) (lf 729113) (lf 729113)) (node (lf 8523341855) (lf 15435874400) (lf 8523341855) (lf 8523341855)) (lf 57731139018789) (lf 3514795)) (node (node (lf 7046832169) (lf 10603642910) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 1146892) (lf 5973352521) (lf 5973352521)) (lf 892971) (lf 3506491)))))
set_option maxRecDepth 524288 in
private def p9098 : Prog := (q (q (ReplayFast.packedGroup 6 0xf2051c2810512050c141404b8146012a056c0ad05ca047416940ad81f2047405d4067815a019a050c19f051e033c1604067827e03ac073832480970284008402f805e012c033414d834e05ec0d2413f813a03a4075411d828e04fc16d40ff8632056418e40cb81960a5c062828a8177050c1654049819202240c881a9017500e602480ff007103e6166814d05a903be0ad8320816306f405840e381c6052403281e2811f03740de80c7014a002e005802d045a07aa03cc0cf011201e203ac14300ea05a4175821703ae08440dd82f705f203dc17a40758332066a028c089032a027c077808e800f0144003807480ab031c06d81d5047607ec0ee81cd035a0cca014c05503fe03e2008c011005103de0aa80f681af063c0c1408d831a0232005c0dd01ad000e005800281ef03dc08e413d82fa073a081c21d04320722060c23f02a60cea00ac1950341004e0ca82308023004400a8013065e099a00ac011002a030413b401580260054081816504f1040e12e818b018205fc11d81dd03d609aa061c1dd040d0306009832e8023004411b82548023097406081bd002a0044096822d0656040c0ca80c303a5040e12e81bd045a0cac1388275028e040a061c0c304de050c136410381ba075a061c147029a09ca060c015002204b4116832b04ba098c1348195044e0992041c18b039d00f609e8185018100ae06380c2802f00ac01e801680b3020c081816b02f1008e0de82a08007008c0f48002801b016400641ab852a031416140018002003a0b1c17502c506a60d681ca833706e40ed4183836a079a03cc0db00f2060c0d681f0830707540d480788303084c12082150402036c0c1413b824a05340dd8180806706cc0d781ab018e036c016819b0066072a060c065018206cc09d41e5841e088a0d8c0dd0421060e0ec81d7030606c20a7c14f042d05a60ca81d8808f05cc02a401d82e6011a00dc01d003605a20f1c1e3047207b40ec8213035205ec0f24157828e06ec10e414b837a0c1208bc117023200ec0ab40f5824a052c07a419f818e0ca20b4c1b902d1047601d811c8327065c090819e808f064c0cf400d808e0032061c0c305390d0e09081a2867706540cf405b82860d0a01cc05b00710cd601d809a833700b40cd41c9831607220f9c195044d05a60cc816881df04c40f94009801203bc1064329818a0a4a047c18d011d08360b2808500e905fe06e817e840b037c0a881d883df089c092814d0669035e0de832b066e07540c180d683cf031c0e5822d066e036c0de80d70306066a019c22d030600ca0cdc20503a904c6062813081030294040417f832a0ca202ac19b00a9059e0dc81668103022407080ba80670cdc05d402d82f605fc106402182060082001c02d006500060008003005101be040806e8263036c04481e6825b04c40944039807207bc096406f80de01d2042c165010a0582194c1bd03a9089e0dd8226860b03740ea408d813e0232118c18d067507f60ca80db03f907ae06381ce8063001c0028066802f00c400b4105820e041206cc18b036e03340e54031806207a40f5400d801a036401c41e786560cdc0f341fd830e07f411f81e6841b07540f8c231017507b60a183288033006c00c83048197030c065828e825f06440e740d983da07c2031c063041a04ba05ec06501b2031c05e416d81ee05b2060c06501810d0e0e4821903ad0cb603981628653078c0eb42fb836e073217ac2f500da0bea193c07302c902fe0628089017d08de0c781b5039108960ba81be83030cb409c817d0302072410c81d284470cac09c818103a5081610c81ca83cb08d40e441bf81e2058207ac10b027101560df80f4809b053c102400d801a0132018c00b006100ce00580328073006402a4017802e00e20c3c225030d054e11282228047079401140f9833a054a00fc083003d008601080f880a300440284075802601d2075c32901d60c9a115c131038d08a6143806d05c507e60da818f039507d611281f480f3072c03c81f8841308941044227829a074a105c089018a035a0b3c19902cd07be105822903dd07b611581ec816702cc11e81f7844e07da0f4c22b03d1041608281c28123024406942078322033c0e74201840e080210dc225043507e611b81f903cf07540d8c1b10175035e06b81e6827b01940a2813c843f063410f4339837206640e940f581ea059a11cc1e30671018e0318022843b06540e94187843a061a117c1bb03ad07760ee822e841f08e41074339827a04ec0c08338842f06740ec4211837a075a0f1c2370476078c0ee822d04220d0a0efc1df042d0d0e09e813b02fa06ac0e44341837206640ea421383be084a19fc14f067a072411681e3041e08dc102433d829e042c0ce81a90356074c19ac139066a084219dc09f034107fe0ff823c867306bc0e941538376054c0e9421f813e068a10cc079046d07fe113821883cf029405d4079847208b2031c21f03cd00de00880630051007e0b58103003e01e400480f8801f003c01b41d183f207fc0f181df045a084c09d813d035605f40e84337847207e219ac1dd047508160ce810b03a606bc09c41e183c20812199c1cf02fe02ea198c073065f03c40b240bd817a06b41974231847607ee11881fa865f02fc0bf81ca865b083c10881e303ba08b411d81c902f6074a195c239046d) (q (ReplayFast.packedGroup 5 0x3c419780850222001400381bf000201140558066800305dc0004005804a013c002800e80930aa417082e5032a0ae417181bd00a900d60258097012a00d40388010803706540bf82a101b6075407380dd00920a8c07b801a809305fc15080db029e0a9a00dc07d040a05fc1534013802608ec00d40138186004c168806d002601240ab823f047607d40a981fb04ae0144160407981e6045a00dc013003501b600982030656006e0bf80bc8027006c114801b00fa037c0368341048607840098171013e033c04680ec80db006c03e801302e201e40b6806d05bd01e603c80bf056501e60098171017e065403c80c4803702fc0098171014608fc11d824303ea054c0fd81e1003605b412680510565006e00d80a30486078411f8153047607ec0fa825100a20af200dc0cd0146090c0f0823f02a608ec0fd81f50436006c02880bf02aa0aca066c0a30486078411f8153047607ec0fa821b003601440ca821f023e02fc159803b0235028e0bf80ef068206540ec817f017e04ac05182a8818b0b1c0b682ec817f063405f82a1018a02240fe810b054d02fe0c6809f032a052c11f823b02a607ec02e820b0571004e0c6809f002a0884195817f00260a8205ec2a503e60a9a051c149014601f415180f7055502b616982b505a2023c15240a382fe0a92046c0b50389004e0ca801280fb028c143828900fa08b419581b104fd01f6103823704f60a14198827d019a0bea032c0650159012e032804a806f019401b401180ca004200ec1890039004e09882210025019612c824b0492094c130817f0476077406c8247032a01e406b82450662093a02ec197068500f6032814503a200f41098235017901460ca80db00a208c202dc1bd00b50036181800d060d01460ca818d018a0224028809f017e023407681a300fa040402e800281ff038415740f9830e08ca077c0db0541033613e80cd050d03760ea8341037a0aaa031c195033a0b12019c0c700650146062805080bf017c03140bb81de0c8a05bc17502c102ce06e81bd0166052a01cc15b00710016002811c815b02dc0e3407380e6058a024c2e3059a0b9415c80bb052202b402440bb857203fc17182cd05ca02b405d80db045e08ec0ee833101f103fe171829b036e0b9407f82cc823b03c410640ff82760b5207cc1f905b903ae08680fe81cf06ec0de82a4818303040b44079832201e2024c0db045e08ec0fd81dd009102de05c80b68177031c17140338066036c0a18075030208ec09c81dd027902de05b8010809b0cf40e6822d041e0cac02640a3814602ec172815105a902ee0a2814905b501060c5819280070104001403d828a) (ReplayFast.packedGroup 4 0xada000c2c1056e0afc00c82bb01e202dc00082bd064e06e400881b7002500661608143036a008c08140138286040a004c0d10011002e0c5810b032e0504020812100ba03d408a811302ba01fc01f80fb00bd0016005800505b5002e005800505e5002e009800b000a06ac14a82c90322022408582f1032e03e40974013800a0b0a005c005052a00141588001000a0ba400280a103f208b419b820b0585001602480050016004c00c828f03220cfc15980010576050c0de81b5046e04ec02d8103045a0394195807d0672074c175806301ee0b3a00cc005056d004e14680130559002e149801305dd0016024800505b20a4c0cf800b00ea08ec0fd8081055d002e07f8005800a028407080a5037a002a002c01900920a9c0a180e300fa0a8c1468005025e006c11680ad065603dc19c82aa803706ec09281e5045a073c0bd817d03dd006604782a7000a0132008c297053e0a640248033053900061128000801f006c10c81ea801300ac18a400780d600e2002c2a1055e03241464001837e00040788129021202140e0812d026e000c008811100860464010800901a602ba001c10702460042000c12701e202140df832f0002041c091810d006e004402b804f00c20474037801901aa00c40658313061e0c34188830905fa01ec07e80028003))) (q (q (ReplayFast.packedGroup 3 0x8fc0a9800d038a05c4060814d01d200b2006c0b5038202c4196807705ce05bc00e82ec800f002c056800d000e0aba006c027004a04d40324007815a08ac005804905e600041148069014a02b41778195014e001405a80b300a6003405480ab006a02640998105005e02ec18d80070631002e024801103160004063800f001600f416d400b80020024063831503160014007808304b6097c16d8233045a08d41048153041e077c009800b0591004e03e808b00760c0400b833105fe0ba40498091021e03ac086830b01360c5c0aa811702be007c18f401180020bc401982d68003012416182c1057e062c00082b3067e) (ReplayFast.packedGroup 2 0x27401d833500b20462007c07902cd00360e2832d016a0b9c058807702de0bb40b9831e8007029406d81bb028e075c11e81f7047e086c00182c7001a05c40e2832d016a0b9c058804700ee05bc176400d828e0304014818905da01cc1734003801a070c0e380870172000c18c400d814a036c0eb823d03ee)) (q (ReplayFast.packedGroup 1 0xabc005804905e6000406d8229014a001c0dd814703ae08f40fb823f02a6086c095800505de000c08f8121058e00340b8800f05da01cc1738189002a) (ReplayFast.packedGroup 0 0x80090016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9098 : (runProg 5 (evenMask 217) (s9098,get4 s9098 0) p9098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h64 h78 h87 h91 h96 h102 h109 h112 h120 h122 h123 h124 h125
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u125 (R u117 Z2739 117) 125)
  have u119 := (R u125 (R u117 Z2743 117) 125)
  have u101 := (R u125 (R u117 Z2749 117) 125)
  have u85 := (R u125 (R u117 Z2750 117) 125)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u117 Z3136 117) 121) 125)
  have u127 := (R u125 (R u121 (R u117 Z3142 117) 121) 125)
  have u93 := (R u125 (R u121 (R u117 Z3149 117) 121) 125)
  have u128 := (R (R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126) u127 127)
  have u49 := (R (R u125 (R Z5950 u64 64) 125) u128 128)
  have u110 := (R (R u125 (R (R Z6700 u46 46) u64 64) 125) u128 128)
  have u106 := (R (R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112) u126 126)
  have u42 := (R u106 Z2136 106)
  have good : Claims4 f s9098 := ⟨⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4743 u14 14) u78 78) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),(R (R u125 (R Z6100 u64 64) 125) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2728 53)⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z3826,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1209 87),(R (R (R (R Z4799 u14 14) u78 78) u91 91) u93 93),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2038,(R (R Z7387 u64 64) u128 128),Z2038,Z2038⟩,(R Z2881 u64 64)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3885,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R Z1472 u61 61),(R (R (R (R Z4824 u14 14) u78 78) u93 93) u126 126),(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2403,(R u124 Z3098 124)⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4048 u14 14) u78 78) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1566,(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),Z1566,Z1566⟩,(R (R (R Z2607 u113 113) u118 118) u122 122),Z3339⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3684,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4750 u14 14) u78 78) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1864 68),(R u125 Z6256 125),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2754 53)⟩,⟨⟨(R u68 Z174 68),Z3866,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1326,(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),Z1326,Z1326⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R Z7696 u64 64) u128 128),(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1509,(R (R (R Z4858 u14 14) u78 78) u127 127),Z1509,Z1509⟩,Z2411,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨Z705,(R (R Z4354 u91 91) u120 120),Z705,Z705⟩,⟨(R u32 (R u16 Z1620 16) 32),(R (R (R Z4893 u14 14) u78 78) u127 127),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,(R Z2639 u49 49),Z3373⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3735,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1116,(R (R (R Z4761 u14 14) u78 78) u112 112),Z1116,Z1116⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u118 118),(R u125 Z6540 125),(R (R u102 (R Z1973 u101 101) 102) u118 118),(R (R u102 (R Z1973 u101 101) 102) u118 118)⟩,(R u53 Z2762 53)⟩,⟨⟨(R Z249 u14 14),Z3875,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1363,(R (R (R (R Z4812 u14 14) u78 78) u91 91) u127 127),Z1363,Z1363⟩,(R u124 (R u106 Z2271 106) 124),(R u57 Z2922 57)⟩,⟨⟨(R Z487 u78 78),(R (R Z4031 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R (R (R Z1549 u78 78) u93 93) u96 96) u126 126),(R (R (R Z4874 u14 14) u78 78) u126 126),(R (R (R (R Z1549 u78 78) u93 93) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u93 93) u96 96) u126 126)⟩,Z2417,(R (R Z3183 u46 46) u61 61)⟩,⟨⟨Z901,(R Z4606 u120 120),Z901,Z901⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R (R (R Z4900 u14 14) u78 78) u120 120) u127 127),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z2666,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3787,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z1127 u85 85) u118 118),(R (R (R Z4791 u14 14) u78 78) u109 109),(R (R Z1127 u85 85) u118 118),(R (R Z1127 u85 85) u118 118)⟩,⟨(R (R Z2026 u101 101) u119 119),(R (R u125 (R Z6672 u64 64) 125) u128 128),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,(R u53 Z2817 53)⟩,⟨⟨(R Z302 u23 23),Z3881,(R Z302 u23 23),(R Z302 u23 23)⟩,⟨(R u124 Z1436 124),(R (R (R (R Z4819 u14 14) u78 78) u93 93) u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R (R Z2316 u46 46) u61 61),(R u57 Z3010 57)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4044 u14 14) u78 78) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1556 32),(R (R (R (R Z4881 u14 14) u78 78) u109 109) u126 126),(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u16 Z2463 16),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z967 u91 91),(R Z4686 u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1815,(R (R Z5477 u91 91) u120 120),Z1815,Z1815⟩,(R Z2715 u120 120),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z4744 u14 14) u78 78) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),(R (R u125 (R Z6168 u64 64) 125) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2729 53)⟩,⟨⟨(R u4 Z158 4),Z3829,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1211 87),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u102 Z2060 102),(R (R Z7391 u64 64) u128 128),(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u68 Z361 68),Z3886,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1501 32),(R (R (R (R Z4825 u14 14) u78 78) u93 93) u127 127),(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2404,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u68 Z586 68),(R Z4334 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1569,(R (R (R (R Z4887 u14 14) u78 78) u112 112) u126 126),Z1569,Z1569⟩,(R (R (R Z2608 u113 113) u118 118) u122 122),Z3341⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3725,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,(R (R Z4752 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u53 Z1885 53),(R (R u125 (R Z6400 u64 64) 125) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2755 53)⟩,⟨⟨(R u1 Z176 1),Z3868,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1328,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1328,Z1328⟩,Z2189,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z3996 u14 14) u78 78) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1511 32),(R (R (R Z4868 u14 14) u78 78) u109 109),(R u32 Z1511 32),(R u32 Z1511 32)⟩,Z2412,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u16 Z706 16),(R Z4398 u93 93),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,Z2649,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3739,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1119,(R (R (R Z4766 u14 14) u78 78) u126 126),Z1119,Z1119⟩,⟨Z1998,(R u125 Z6552 125),Z1998,Z1998⟩,(R u53 Z2807 53)⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3877,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1364,(R (R (R Z4815 u14 14) u78 78) u93 93),Z1364,Z1364⟩,(R u124 Z2276 124),(R u57 Z2928 57)⟩,⟨⟨Z493,(R (R (R Z4036 u14 14) u78 78) u120 120),Z493,Z493⟩,⟨(R (R (R (R Z1550 u78 78) u93 93) u96 96) u126 126),(R (R (R Z4875 u14 14) u78 78) u127 127),(R (R (R (R Z1550 u78 78) u93 93) u96 96) u126 126),(R (R (R (R Z1550 u78 78) u93 93) u96 96) u126 126)⟩,Z2418,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z908,(R (R Z4622 u109 109) u112 112),Z908,Z908⟩,⟨Z1765,(R (R (R (R Z4903 u14 14) u78 78) u126 126) u127 127),Z1765,Z1765⟩,Z2667,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3789,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R u87 (R Z1178 u85 85) 87) u119 119),(R (R (R Z4792 u14 14) u78 78) u112 112),(R (R u87 (R Z1178 u85 85) 87) u119 119),(R (R u87 (R Z1178 u85 85) 87) u119 119)⟩,⟨(R (R Z2027 u101 101) u119 119),(R (R u125 (R Z6688 u64 64) 125) u128 128),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u87 Z327 87),Z3882,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R Z1469 u61 61),(R (R (R Z4820 u14 14) u78 78) u93 93),(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R (R Z2318 u46 46) u61 61),(R u57 Z3011 57)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4045 u14 14) u78 78) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1557 32),(R (R (R (R Z4882 u14 14) u78 78) u109 109) u127 127),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u16 Z2472 16),(R Z3237 u61 61)⟩,⟨⟨(R u4 Z978 4),(R (R Z4733 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2721 53),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3619,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R (R Z4745 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),(R u125 Z6184 125),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u68 Z168 68),Z3830,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1248 57),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),(R (R Z7642 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z2884 u64 64)⟩,⟨⟨(R u68 Z372 68),(R (R Z3980 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1502 32),(R (R (R Z4855 u14 14) u78 78) u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2405,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z615,(R (R Z4338 u91 91) u109 109),Z615,Z615⟩,⟨Z1572,(R (R (R (R Z4888 u14 14) u78 78) u112 112) u127 127),Z1572,Z1572⟩,(R (R (R Z2611 u113 113) u118 118) u122 122),Z3352⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3729,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1098,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1098,Z1098⟩,⟨(R u110 (R u102 Z1965 102) 110),(R u125 Z6412 125),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,(R u53 Z2757 53)⟩,⟨⟨(R u1 Z180 1),Z3873,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1331,(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),Z1331,Z1331⟩,(R Z2264 u42 42),(R u57 Z2918 57)⟩,⟨⟨(R Z461 u14 14),(R (R Z4007 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1513 32),(R (R (R Z4869 u14 14) u78 78) u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2413,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R Z4590 u109 109),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R (R Z4896 u14 14) u78 78) u126 126),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R (R (R Z2660 u113 113) u119 119) u123 123),Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3741,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1124 u85 85) u118 118),(R (R (R Z4767 u14 14) u78 78) u127 127),(R (R Z1124 u85 85) u118 118),(R (R Z1124 u85 85) u118 118)⟩,⟨Z2001,(R (R u125 (R Z6568 u64 64) 125) u128 128),Z2001,Z2001⟩,(R u53 Z2808 53)⟩,⟨⟨(R u102 Z270 102),Z3878,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1394,(R (R (R Z4817 u14 14) u78 78) u93 93),Z1394,Z1394⟩,(R u124 Z2278 124),(R u57 Z2951 57)⟩,⟨⟨Z515,(R (R (R Z4042 u14 14) u78 78) u126 126),Z515,Z515⟩,⟨(R (R (R Z1551 u78 78) u93 93) u126 126),(R (R (R (R Z4876 u14 14) u78 78) u109 109) u112 112),(R (R (R Z1551 u78 78) u93 93) u126 126),(R (R (R Z1551 u78 78) u93 93) u126 126)⟩,Z2445,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z911,(R (R Z4658 u112 112) u120 120),Z911,Z911⟩,⟨Z1782,(R (R Z4962 u91 91) u120 120),Z1782,Z1782⟩,(R u124 Z2694 124),Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3806,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1182,(R (R (R Z4797 u14 14) u78 78) u126 126),Z1182,Z1182⟩,⟨(R (R Z2029 u101 101) u119 119),(R (R u125 (R Z6708 u64 64) 125) u128 128),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u4 Z335 4),Z3883,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1470 u61 61),(R (R (R Z4821 u14 14) u78 78) u93 93),(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R (R Z2319 u46 46) u61 61),(R u57 Z3012 57)⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R (R Z4046 u14 14) u78 78) u127 127),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u32 Z1560 32),(R (R (R Z4883 u14 14) u78 78) u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R (R Z2475 u46 46) u64 64),Z3331⟩,⟨⟨(R u4 Z984 4),(R (R Z4735 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),(R u125 Z5992 125),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2724 53),Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z4749 u14 14) u78 78) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1863 68),(R (R u125 (R Z6232 u64 64) 125) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R (R u53 (R Z2736 u49 49) 53) u61 61)⟩,⟨⟨(R u68 Z172 68),Z3861,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1288,(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),Z1288,Z1288⟩,⟨(R u110 (R u106 Z2175 106) 110),(R (R Z7651 u64 64) u128 128),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,(R Z2885 u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R Z3988 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1504 32),(R (R (R Z4857 u14 14) u78 78) u126 126),(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2407,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R Z4346 u91 91),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨(R u32 (R u16 Z1618 16) 32),(R (R (R Z4892 u14 14) u78 78) u126 126),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,(R Z2634 u49 49),Z3355⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3733,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1100,(R (R (R Z4754 u14 14) u78 78) u93 93),Z1100,Z1100⟩,⟨(R u110 (R u102 Z1968 102) 110),(R u125 Z6496 125),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,(R u53 Z2758 53)⟩,⟨⟨(R u65 Z206 65),Z3874,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R (R (R Z4811 u14 14) u78 78) u91 91) u126 126),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,(R (R Z2266 u42 42) u60 60),(R u57 Z2921 57)⟩,⟨⟨(R u106 Z482 106),(R (R Z4028 u14 14) u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u32 Z1515 32),(R (R (R Z4872 u14 14) u78 78) u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,Z2415,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u65 Z840 65),(R Z4594 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1744 102),(R (R (R (R Z4899 u14 14) u78 78) u120 120) u126 126),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R (R (R Z2661 u113 113) u119 119) u123 123),Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3762,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1126 u85 85) u118 118),(R (R (R Z4785 u14 14) u78 78) u93 93),(R (R Z1126 u85 85) u118 118),(R (R Z1126 u85 85) u118 118)⟩,⟨(R (R Z2024 u101 101) u119 119),(R (R u125 (R Z6628 u64 64) 125) u128 128),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,(R u53 Z2809 53)⟩,⟨⟨(R Z275 u78 78),Z3880,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u124 Z1435 124),(R (R (R (R Z4818 u14 14) u78 78) u93 93) u109 109),(R u124 Z1435 124),(R u124 Z1435 124)⟩,(R u124 (R u106 Z2284 106) 124),(R u57 Z2953 57)⟩,⟨⟨Z546,(R (R (R Z4043 u14 14) u78 78) u126 126),Z546,Z546⟩,⟨(R u32 Z1554 32),(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z917,(R Z4678 u120 120),Z917,Z917⟩,⟨Z1808,(R (R Z5460 u91 91) u120 120),Z1808,Z1808⟩,(R u124 Z2706 124),Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3823,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1197 32),(R (R (R Z4798 u14 14) u78 78) u127 127),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2030,(R (R u125 (R Z6712 u64 64) 125) u128 128),Z2030,Z2030⟩,(R Z2880 u64 64)⟩,⟨⟨(R u4 Z340 4),Z3884,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1471 u61 61),(R (R (R (R Z4822 u14 14) u78 78) u93 93) u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2402,(R u57 Z3013 57)⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R (R Z4047 u14 14) u78 78) u127 127),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u32 Z1563 32),(R (R (R Z4884 u14 14) u78 78) u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z2576,Z3337⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),(R (R u125 (R Z6028 u64 64) 125) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2725 53),Z3595⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9098 ok9098)
