import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s25465 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117655797940231) (lf 90117) (lf 90117)) (node (lf 3959775267) (lf 1008918473160212556) (lf 3959775267) (lf 3959775267)) (node (lf 101553901283135817486237712) (lf 9396011020) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147495) (lf 7674737355146901635140) (lf 8121147495) (lf 8121147495))) (node (node (lf 13624369291) (lf 138546787336220) (lf 13624369291) (lf 13624369291)) (node (lf 11879702673) (lf 125351842578522) (lf 11879702673) (lf 11879702673)) (node (lf 66526426865737) (lf 127553281785876) (lf 66526426865737) (lf 66526426865737)) (lf 3211529)) (node (node (lf 14295441557) (lf 1026916380069101614) (lf 14295441557) (lf 14295441557)) (node (lf 69823216705583) (lf 1022435872735952918) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229092) (lf 6789194540624220913696) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227973)) (node (node (lf 1318945) (lf 15033221216) (lf 1318945) (lf 1318945)) (node (lf 7047159881) (lf 124807858077766) (lf 7047159881) (lf 7047159881)) (node (lf 1941709) (lf 1153049059096592422) (lf 1941709) (lf 1941709)) (lf 3473785))) (node (node (node (lf 1335435) (lf 12482723868) (lf 1335435) (lf 1335435)) (node (lf 12685025445) (lf 9371909873022863589454) (lf 12685025445) (lf 12685025445)) (node (lf 14295916691) (lf 96766553096206) (lf 14295916691) (lf 14295916691)) (node (lf 1024123) (lf 1153040265822011472) (lf 1024123) (lf 1024123))) (node (node (lf 11745222795) (lf 1144052852273938460) (lf 11745222795) (lf 11745222795)) (node (lf 12685090981) (lf 125352379465828) (lf 12685090981) (lf 12685090981)) (node (lf 52232909840411) (lf 96767089967126) (lf 52232909840411) (lf 52232909840411)) (lf 3195157)) (node (node (lf 3825410069) (lf 12483166266) (lf 3825410069) (lf 3825410069)) (node (lf 1441185969646010416) (lf 1022425977802244128) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 66528037642341) (lf 104464342564896) (lf 66528037642341) (lf 66528037642341)) (lf 3424597)) (node (node (lf 11208532131) (lf 17046683760) (lf 11208532131) (lf 11208532131)) (node (lf 12249124496039062568972) (lf 2097403) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856913489) (lf 1153040263674527792) (lf 62129856913489) (lf 62129856913489)) (lf 113258757996549))) (node (node (node (lf 319495) (lf 927853678659469340) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 116555749474388) (lf 1433647) (lf 1433647)) (node (lf 134704470204565) (lf 5903633724897170210836) (lf 134704470204565) (lf 134704470204565)) (lf 1153060609606910140)) (node (node (lf 10805715087) (lf 837765194242801710) (lf 10805715087) (lf 10805715087)) (node (lf 1531963) (lf 1022405085738827788) (lf 1531963) (lf 1531963)) (node (lf 12913153249393756520526) (lf 87971265249306) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3277089)) (node (node (lf 50031738724379) (lf 123159127523406) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926090784102505085681668) (lf 1022431475763118118) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909387) (lf 17181179936) (lf 909387) (lf 909387)) (lf 3342687)) (node (node (lf 10846892702916925472774) (lf 8265096210403906191418) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 52232238784583) (lf 82472767504396) (lf 52232238784583) (lf 52232238784583)) (node (lf 111830139851395718072385586) (lf 1153035866164822072) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 7516422151))) (node (node (node (lf 1384593) (lf 113257751363612) (lf 1384593) (lf 1384593)) (node (lf 131403519221903) (lf 9298167937122211463254) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804250415303) (lf 96766955749396) (lf 135804250415303) (lf 135804250415303)) (lf 1153061709118619838)) (node (node (lf 10134659219) (lf 9298086850338686091310) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 1022431474152505358) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752589619360) (lf 1153035864151556122) (lf 140752589619360) (lf 140752589619360)) (lf 3277107)) (node (node (lf 10478020867438799912972) (lf 14362034262) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 98531217821732469624815622) (lf 1044959920468590648) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859755) (lf 1153018272770555942) (lf 1859755) (lf 1859755)) (lf 3457387)) (node (node (lf 3825606697) (lf 9298167921729048674362) (lf 3825606697) (lf 3825606697)) (node (lf 8781587041621250719886) (lf 8560117989505461846028) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9224480056518695862450) (lf 127555966140476) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 835591)))) (node (node (node (node (lf 155659) (lf 1135030259721961477) (lf 155659) (lf 155659)) (node (lf 1532075) (lf 1026932872743518284) (lf 1532075) (lf 1532075)) (node (lf 123709085573265) (lf 1153049057351761932) (lf 123709085573265) (lf 123709085573265)) (node (lf 7986798679) (lf 8560226106682844512324) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000833945388945089052676) (lf 123152819290140) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959840787) (lf 139646433362010) (lf 3959840787) (lf 3959840787)) (node (lf 103972048137830297584074776) (lf 84672461881366) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3326217)) (node (node (lf 10256777027746147745798) (lf 95665565515822) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 17114325167) (lf 1022413882771505178) (lf 17114325167) (lf 17114325167)) (node (lf 57731273252903) (lf 8560081971703559094304) (lf 57731273252903) (lf 57731273252903)) (lf 3211591)) (node (node (lf 6509830169) (lf 139653010145376) (lf 6509830169) (lf 6509830169)) (node (lf 6107553867) (lf 124808529166416) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 1153022671488221232) (lf 7584211023) (lf 7584211023)) (lf 3391869))) (node (node (node (lf 7158066364012550996100) (lf 737308) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906349233) (lf 1008919573745631310) (lf 15906349233) (lf 15906349233)) (node (lf 1744981) (lf 8560136005003482988558) (lf 1744981) (lf 1744981)) (node (lf 2072827) (lf 1044949469739335760) (lf 2072827) (lf 2072827))) (node (node (lf 1187857) (lf 116559910174766) (lf 1187857) (lf 1187857)) (node (lf 12684927125) (lf 1144039658134306916) (lf 12684927125) (lf 12684927125)) (node (lf 12765696388194831515674) (lf 8560117995003019984918) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211543)) (node (node (lf 5973155865) (lf 117661435084876) (lf 5973155865) (lf 5973155865)) (node (lf 1441184869865881632) (lf 16845635616) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 66528037642313) (lf 108862389141536) (lf 66528037642313) (lf 66528037642313)) (lf 3227993)) (node (node (lf 1315073083908046852) (lf 7600977394952135344186) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 130306155323589) (lf 6936615359831718608908) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488510992432) (lf 140749300285488) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 229381))) (node (node (node (lf 1368199) (lf 1008918473160097820) (lf 1368199) (lf 1368199)) (node (lf 34637904994319) (lf 1026937270790029396) (lf 34637904994319) (lf 34637904994319)) (node (lf 9002984002601856041108) (lf 6493974571253223391252) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 69826438225983)) (node (node (lf 11879456909) (lf 837765195719196718) (lf 11879456909) (lf 11879456909)) (node (lf 32439015923739) (lf 1022420478901846028) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690018337) (lf 96767358402586) (lf 53332690018337) (lf 53332690018337)) (lf 3227941)) (node (node (lf 102264984453258) (lf 13825409102) (lf 102264984453258) (lf 102264984453258)) (node (lf 125908377182403) (lf 1022424879364341808) (lf 125908377182403) (lf 125908377182403)) (node (lf 614443) (lf 96768029491236) (lf 614443) (lf 614443)) (lf 3514795)) (node (node (lf 783718705347707014) (lf 8265105217603160948794) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100949364644900102929465414) (lf 7674566187574735667212) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007251) (lf 127555697705016) (lf 2007251) (lf 2007251)) (lf 95666438078510))) (node (node (node (lf 1006739467) (lf 1008922871206674460) (lf 1006739467) (lf 1006739467)) (node (lf 131404458745999) (lf 1026938370838528086) (lf 131404458745999) (lf 131404458745999)) (node (lf 135804116066455) (lf 8560117993903508357140) (lf 135804116066455) (lf 135804116066455)) (lf 141304291885280)) (node (node (lf 10403111059) (lf 963865983809404974) (lf 10403111059) (lf 10403111059)) (node (lf 4094124061) (lf 1022401787740766228) (lf 4094124061) (lf 4094124061)) (node (lf 843875) (lf 17181130778) (lf 843875) (lf 843875)) (lf 3440955)) (node (node (lf 10805764239) (lf 14362214486) (lf 10805764239) (lf 10805764239)) (node (lf 113263053914246) (lf 1022431477239513148) (lf 113263053914246) (lf 113263053914246)) (node (lf 9224444023323630321834) (lf 104464745218086) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3441009)) (node (node (lf 11879653543) (lf 1026922977675739194) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 103363488743436) (lf 1712209) (lf 1712209)) (node (lf 8121131093) (lf 1153049060572987452) (lf 8121131093) (lf 8121131093)) (lf 983047)))) (node (node (node (node (lf 548899) (lf 139646433427461) (lf 548899) (lf 548899)) (node (lf 12550758563) (lf 112158239932492) (lf 12550758563) (lf 12550758563)) (node (lf 114912791199888) (lf 7305586271203111387150) (lf 114912791199888) (lf 114912791199888)) (node (lf 66528440295481) (lf 114362497499206) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13758505101) (lf 125351842578460) (lf 13758505101) (lf 13758505101)) (node (lf 1466515) (lf 1026943867859796064) (lf 1466515) (lf 1466515)) (node (lf 123709622509721) (lf 7674566193072293806102) (lf 123709622509721) (lf 123709622509721)) (lf 3260685)) (node (node (lf 14429642899) (lf 112162668904506) (lf 14429642899) (lf 14429642899)) (node (lf 4228358177) (lf 15234973722) (lf 4228358177) (lf 4228358177)) (node (lf 1908841) (lf 8560118000500578123808) (lf 1908841) (lf 1908841)) (lf 3342663)) (node (node (lf 15100813457) (lf 138553766936676) (lf 15100813457) (lf 15100813457)) (node (lf 13758980291) (lf 124809066037336) (lf 13758980291) (lf 13758980291)) (node (lf 7449927727) (lf 104465416306736) (lf 7449927727) (lf 7449927727)) (lf 3506557))) (node (node (node (lf 565253) (lf 917532) (lf 565253) (lf 565253)) (node (lf 15906152589) (lf 1026933972792016974) (lf 15906152589) (lf 15906152589)) (node (lf 12544308436063486623764) (lf 114358739402766) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1711436586065756268) (lf 127557845188696) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5435957263) (lf 125356003328046) (lf 5435957263) (lf 5435957263)) (node (lf 1098979476094877844) (lf 139646433362022) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 69825498701915) (lf 1153025968278323222) (lf 69825498701915) (lf 69825498701915)) (lf 3326231)) (node (node (lf 14563877015) (lf 13691043916) (lf 14563877015) (lf 14563877015)) (node (lf 13356277955) (lf 140754333990944) (lf 13356277955) (lf 13356277955)) (node (lf 15638233256) (lf 936836689732173856) (lf 15638233256) (lf 15638233256)) (lf 3391835)) (node (node (lf 1351843) (lf 918836586618650682) (lf 1351843) (lf 1351843)) (node (lf 1062963875027697860) (lf 7010429357724455305228) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958547) (lf 8560136028093227171896) (lf 958547) (lf 958547)) (lf 112155286536197))) (node (node (node (lf 598033) (lf 112158239719452) (lf 598033) (lf 598033)) (node (lf 91277957943850287122169870) (lf 116556286525524) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232775721031) (lf 87970862596116) (lf 52232775721031) (lf 52232775721031)) (lf 14093884496544365527102)) (node (node (lf 14027202705) (lf 7896125293534955274286) (lf 14027202705) (lf 14027202705)) (node (lf 94905178115550791936065562) (lf 1022435872064864268) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1585320401457315872) (lf 8560117997202043240474) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3162407)) (node (node (lf 15944730714125) (lf 14227816532) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276495052932) (lf 15235153968) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2056429) (lf 1153035864822644772) (lf 2056429) (lf 2056429)) (lf 3457381)) (node (node (lf 1384489) (lf 9371909862027747311674) (lf 1384489) (lf 1384489)) (node (lf 114912858300559) (lf 7231862344203410636812) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023635) (lf 7674701321951836094524) (lf 2023635) (lf 2023635)) (lf 14228168788))) (node (node (node (lf 9597722763) (lf 1135023662652096540) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 1135024762163953750) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076770979996205891734) (lf 104463537258516) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249059040)) (node (node (lf 14161240211) (lf 9298122879135705120814) (lf 14161240211) (lf 14161240211)) (node (lf 1548475) (lf 1022435872601735188) (lf 1548475) (lf 1548475)) (node (lf 1876069) (lf 7674584212968361459744) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 12819062935) (lf 15033172058) (lf 12819062935) (lf 12819062935)) (node (lf 5436416071) (lf 12751495230) (lf 5436416071) (lf 5436416071)) (node (lf 8389501029) (lf 114360350015526) (lf 8389501029) (lf 8389501029)) (lf 3359091)) (node (node (lf 12416524453) (lf 1144016568390189114) (lf 12416524453) (lf 12416524453)) (node (lf 62128917192783) (lf 1153025967607234572) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549861) (lf 118760007204926) (lf 16980549861) (lf 16980549861)) (lf 17046683655)))) (node (node (node (node (lf 1335429) (lf 95663551791132) (lf 1335429) (lf 1335429)) (node (lf 11879669901) (lf 1135019264605880396) (lf 11879669901) (lf 11879669901)) (node (lf 6107603027) (lf 8560009904213916385294) (lf 6107603027) (lf 6107603027)) (node (lf 13872496543863466164280) (lf 17181491270) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9961593089371192508422) (lf 8053899292) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12416606357) (lf 1135030259722092640) (lf 12416606357) (lf 12416606357)) (node (lf 119311374647448) (lf 90170020102166) (lf 119311374647448) (lf 119311374647448)) (lf 3244303)) (node (node (lf 2214797335) (lf 12482986042) (lf 2214797335) (lf 2214797335)) (node (lf 4094107697) (lf 1022408385615937568) (lf 4094107697) (lf 4094107697)) (node (lf 66528037642343) (lf 103364830920736) (lf 66528037642343) (lf 66528037642343)) (lf 3211601)) (node (node (lf 2885984291) (lf 16912449638) (lf 2885984291) (lf 2885984291)) (node (lf 927853687049044106) (lf 2056286) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114718415) (lf 1153030368069730352) (lf 17114718415) (lf 17114718415)) (lf 3408255))) (node (node (node (lf 1613957) (lf 102260621656092) (lf 1613957) (lf 1613957)) (node (lf 1062946280492531852) (lf 8265105231896812109908) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 117112149942421) (lf 127552879132686) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020088513050675347516) (lf 15570108510) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3288604689) (lf 138550143057966) (lf 3288604689) (lf 3288604689)) (node (lf 8120639529) (lf 1022395190134030348) (lf 8120639529) (lf 8120639529)) (node (lf 52232909938767) (lf 127553416003606) (lf 52232909938767) (lf 52232909938767)) (lf 3522845)) (node (node (lf 12416458905) (lf 139651667968076) (lf 12416458905) (lf 12416458905)) (node (lf 14161633475) (lf 15235055652) (lf 14161633475) (lf 14161633475)) (node (lf 893027) (lf 8560262115688654241824) (lf 893027) (lf 893027)) (lf 3539291)) (node (node (lf 15369314469) (lf 8412643141396086767674) (lf 15369314469) (lf 15369314469)) (node (lf 1062963875027648652) (lf 81373255860236) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974899) (lf 8560145035292481929272) (lf 974899) (lf 974899)) (lf 125351036682247))) (node (node (node (lf 1384583) (lf 113255738097692) (lf 1384583) (lf 1384583)) (node (lf 105015240155303) (lf 1026938369496268886) (lf 105015240155303) (lf 105015240155303)) (node (lf 103367511432038939215151174) (lf 7231862348601457147924) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304358887615)) (node (node (lf 1812111379) (lf 927837186790375470) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559963) (lf 1044959917515800588) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345441441) (lf 104463939911706) (lf 141302345441441) (lf 141302345441441)) (lf 3359023)) (node (node (lf 33537319477269) (lf 14227996756) (lf 33537319477269) (lf 33537319477269)) (node (lf 56630151028807) (lf 1022425979412856888) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056431) (lf 17181212708) (lf 2056431) (lf 2056431)) (lf 3424615)) (node (node (lf 7046766631) (lf 102262635184186) (lf 7046766631) (lf 7046766631)) (node (lf 113813078204559) (lf 7674638245168773726220) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056371) (lf 114361826410556) (lf 2056371) (lf 2056371)) (lf 737287))) (node (node (node (lf 10403045515) (lf 123151745499164) (lf 10403045515) (lf 10403045515)) (node (lf 7583703087) (lf 123153356161114) (lf 7583703087) (lf 7583703087)) (node (lf 53332287348821) (lf 8560226080294565445652) (lf 53332287348821) (lf 53332287348821)) (lf 3514795)) (node (node (lf 83418980732527781374738436) (lf 1008901982096457774) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564735) (lf 1022408384944848918) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 6494001599448057430048) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522881)) (node (node (lf 104464343318678) (lf 983130) (lf 104464343318678) (lf 104464343318678)) (node (lf 5973286981) (lf 15235317828) (lf 5973286981) (lf 5973286981)) (node (lf 15906676941) (lf 11140841510) (lf 15906676941) (lf 15906676941)) (lf 3375481)) (node (node (lf 15637881001) (lf 954875278034370636) (lf 15637881001) (lf 15637881001)) (node (lf 62127843418129) (lf 114358605185036) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007269) (lf 127556100358206) (lf 2007269) (lf 2007269)) (lf 963883579015348302))))) (node (node (node (node (node (lf 155653) (lf 7516930055) (lf 155653) (lf 155653)) (node (lf 3959775243) (lf 9298167931624653324364) (lf 3959775243) (lf 3959775243)) (node (lf 101553901350691461298454544) (lf 127552744914956) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147479) (lf 108864805060676) (lf 8121147479) (lf 8121147479))) (node (node (lf 7453250302387237781643) (lf 139646433181724) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318457376912) (lf 7517028442) (lf 97318457376912) (lf 97318457376912)) (node (lf 66526426865689) (lf 17181081620) (lf 66526426865689) (lf 66526426865689)) (lf 3227913)) (node (node (lf 954846693886673028) (lf 1026916380605972526) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819325103) (lf 15234940950) (lf 12819325103) (lf 12819325103)) (node (lf 8707908163813707907236) (lf 6936768493214165762080) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260741)) (node (node (lf 2214830105) (lf 15033303136) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 1044959921408114758) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 7231952435987167510576) (lf 1957999) (lf 1957999)) (lf 3187075))) (node (node (node (lf 1597579) (lf 13825064988) (lf 1597579) (lf 1597579)) (node (lf 11879620749) (lf 1008919572671840334) (lf 11879620749) (lf 11879620749)) (node (lf 14430134467) (lf 8560081961807954444302) (lf 14430134467) (lf 14430134467)) (node (lf 1040507) (lf 13959413840) (lf 1040507) (lf 1040507))) (node (node (lf 13892706443) (lf 102266258800686) (lf 13892706443) (lf 13892706443)) (node (lf 12685090965) (lf 1135032458745266276) (lf 12685090965) (lf 12685090965)) (node (lf 12765696389844703002698) (lf 1153018271696814102) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227925)) (node (node (lf 5972893717) (lf 12483231802) (lf 5972893717) (lf 5972893717)) (node (lf 1441185969646010400) (lf 1022431475360464928) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 62129454227529) (lf 7674728328156437577760) (lf 62129454227529) (lf 62129454227529)) (lf 3490133)) (node (node (lf 12013854883) (lf 16912449656) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082885) (lf 140753059471464) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722695761) (lf 11811930160) (lf 62129722695761) (lf 62129722695761)) (lf 125353386082309))) (node (node (node (lf 581639) (lf 954875276826345500) (lf 581639) (lf 581639)) (node (lf 26941189349415) (lf 8412724220483030745172) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098997070630109380) (lf 6789077440436839301140) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1139548161054703804)) (node (node (lf 11879456911) (lf 8264979110216524578862) (lf 11879456911) (lf 11879456911)) (node (lf 34638710399003) (lf 1022407284762116108) (lf 34638710399003) (lf 34638710399003)) (node (lf 12913288357932668993614) (lf 1153009475872096282) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3326241)) (node (node (lf 10404368996933625331722) (lf 125358150811726) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 97926681079912863791333380) (lf 1022435873809694758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909355) (lf 140748226543648) (lf 909355) (lf 909355)) (lf 3375457)) (node (node (lf 10847144904496058220550) (lf 954865383100809274) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535523106831) (lf 84671790792716) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023669) (lf 118759604551736) (lf 2023669) (lf 2023669)) (lf 139646432673797))) (node (node (node (lf 1384601) (lf 1144027563506122780) (lf 1384601) (lf 1384601)) (node (lf 105015105904783) (lf 9371954913417183887446) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311441649815) (lf 8560081965106489327636) (lf 119311441649815) (lf 119311441649815)) (lf 1153061709118554302)) (node (node (lf 10403094675) (lf 8265096203806836424750) (lf 10403094675) (lf 10403094675)) (node (lf 9224218816401005428890) (lf 1022435872199081998) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140752589553824) (lf 118757591285786) (lf 140752589553824) (lf 140752589553824)) (lf 3309881)) (node (node (lf 10805797015) (lf 123159664394326) (lf 10805797015) (lf 10805797015)) (node (lf 98531217821735768226848774) (lf 140752723574840) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056395) (lf 101166210285606) (lf 2056395) (lf 2056395)) (lf 3285391)) (node (node (lf 7046832169) (lf 9371954898024021098554) (lf 7046832169) (lf 7046832169)) (node (lf 1071971074416656526) (lf 1153022669072302092) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2007157) (lf 17181409340) (lf 2007157) (lf 2007157)) (lf 1089648)))) (node (node (node (node (lf 286731) (lf 125353251881060) (lf 286731) (lf 286731)) (node (lf 1400971) (lf 1026932873280389196) (lf 1400971) (lf 1400971)) (node (lf 123709085556881) (lf 81373390077966) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783959) (lf 127556503011396) (lf 17114783959) (lf 17114783959))) (node (node (lf 9887797105876965343236) (lf 1135030259721961500) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1378133375235407890) (lf 138546787582042) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 103972048137830297449857048) (lf 6493974572352735019030) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3178765)) (node (node (lf 1252047977019793414) (lf 1135002771931316270) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 139650796044462) (lf 1022420479841370138) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563847118798918) (lf 1153018272367902752) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227975)) (node (node (lf 6509830161) (lf 15301656676) (lf 6509830161) (lf 6509830161)) (node (lf 6107521091) (lf 1044959922079203408) (lf 6107521091) (lf 6107521091)) (node (lf 7584210991) (lf 103365904662576) (lf 7584210991) (lf 7584210991)) (lf 3416479))) (node (node (node (lf 106501) (lf 15033171996) (lf 106501) (lf 106501)) (node (lf 15906250893) (lf 9371954909019137376334) (lf 15906250893) (lf 15906250893)) (node (lf 48933972369477) (lf 1153025967741452302) (lf 48933972369477) (lf 48933972369477)) (node (lf 2089211) (lf 140751447769168) (lf 2089211) (lf 2089211))) (node (node (lf 1140973581) (lf 117659421818926) (lf 1140973581) (lf 1140973581)) (node (lf 846777896962130068) (lf 1135032458745413732) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 104576584825607806998102042) (lf 103364159832086) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227927)) (node (node (lf 10268893333) (lf 13690945612) (lf 10268893333) (lf 10268893333)) (node (lf 1597507) (lf 124805307940896) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 8560181050895361425440) (lf 66528037642281) (lf 66528037642281)) (lf 3277145)) (node (node (lf 10773348921001831055364) (lf 8265060181606887161914) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912724033677) (lf 7674485122781442850828) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510795824) (lf 1153049059767681072) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 229383))) (node (node (node (lf 1630343) (lf 1026932871938015260) (lf 1630343) (lf 1630343)) (node (lf 34637770711055) (lf 1026937271326900308) (lf 34637770711055) (lf 34637770711055)) (node (lf 1098995421161226388) (lf 6789122476433113088020) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 14093884496544902529118)) (node (node (lf 14026940557) (lf 837765196256067630) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124558541550665770) (lf 1022421578413490188) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332689952801) (lf 8560081968405024210970) (lf 53332689952801) (lf 53332689952801)) (lf 3260709)) (node (node (lf 18143888236565) (lf 138552290541646) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377247941) (lf 1022425978875985968) (lf 125908377247941) (lf 125908377247941)) (node (lf 109412288176133264657432618) (lf 101166076067876) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375461)) (node (node (lf 92370185240710) (lf 963872582355566650) (lf 92370185240710) (lf 92370185240710)) (node (lf 100949364644900102929465358) (lf 87970325725196) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007219) (lf 17181376568) (lf 2007219) (lf 2007219)) (lf 95666572296238))) (node (node (node (lf 1812045835) (lf 1026937269984591900) (lf 1812045835) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 117655261200470) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1108004270019068102) (lf 7010609506107596963860) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 17249059068)) (node (node (lf 12013723795) (lf 8265105211006091182126) (lf 12013723795) (lf 12013723795)) (node (lf 8389107771) (lf 1022413882368851988) (lf 8389107771) (lf 8389107771)) (node (lf 1876195) (lf 140747823890458) (lf 1876195) (lf 1876195)) (lf 3473723)) (node (node (lf 12819112087) (lf 14362280022) (lf 12819112087) (lf 12819112087)) (node (lf 117661100425350) (lf 15235252284) (lf 117661100425350) (lf 117661100425350)) (node (lf 7584194661) (lf 1153025969352065062) (lf 7584194661) (lf 7584194661)) (lf 3457393)) (node (node (lf 12416524455) (lf 1135009369001164858) (lf 12416524455) (lf 12416524455)) (node (lf 53331750412365) (lf 846753702068322316) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566565) (lf 1153030369009254462) (lf 8389566565) (lf 8389566565)) (lf 16912523388)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11677319196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 112158240014412) (lf 12550758539) (lf 12550758539)) (node (lf 123159329751184) (lf 6493974567954688507918) (lf 123159329751184) (lf 123159329751184)) (node (lf 66528440164409) (lf 8560226107782356140102) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 918813498284261508) (lf 125352379449372) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824099) (lf 123152819339360) (lf 12550824099) (lf 12550824099)) (node (lf 123709622493337) (lf 87970996813846) (lf 123709622493337) (lf 123709622493337)) (lf 3326221)) (node (node (lf 963853893275631750) (lf 113262180548666) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228325425) (lf 16845586458) (lf 4228325425) (lf 4228325425)) (node (lf 62129454243941) (lf 1153022670414479392) (lf 62129454243941) (lf 62129454243941)) (lf 3457357)) (node (node (lf 123156108083344) (lf 139653278580836) (lf 123156108083344) (lf 123156108083344)) (node (lf 13758980235) (lf 1044959922616074328) (lf 13758980235) (lf 13758980235)) (node (lf 8523735119) (lf 8560145030894435418160) (lf 8523735119) (lf 8523735119)) (lf 3539325))) (node (node (node (lf 1155205) (lf 983068) (lf 1155205) (lf 1155205)) (node (lf 15906349197) (lf 113257751642190) (lf 15906349197) (lf 15906349197)) (node (lf 12544308434414017740820) (lf 8560226076996030562318) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14020088513050675347516) (lf 17181638744) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214731789) (lf 11677777966) (lf 2214731789) (lf 2214731789)) (node (lf 1098981675118133396) (lf 138546787582054) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 53332690001999) (lf 114359276273686) (lf 53332690001999) (lf 53332690001999)) (lf 3277083)) (node (node (lf 10805780629) (lf 13691125836) (lf 10805780629) (lf 10805780629)) (node (lf 13624713411) (lf 1022408385884373028) (lf 13624713411) (lf 13624713411)) (node (lf 1908904) (lf 8560226086891635212320) (lf 1908904) (lf 1908904)) (lf 3440987)) (node (node (lf 15369281699) (lf 9298077849736501100602) (lf 15369281699) (lf 15369281699)) (node (lf 936861435992506508) (lf 7231790286609372577804) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958515) (lf 1153024871048380472) (lf 958515) (lf 958515)) (lf 112155286536199))) (node (node (node (lf 79791760605869320014184452) (lf 1135019264605519900) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122137102) (lf 1144030862041284692) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232775720983) (lf 8560009907512451268628) (lf 52232775720983) (lf 52232775720983)) (lf 115457101795695841518534718)) (node (node (lf 7674638256168252850316) (lf 918829989548884014) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 94905178124557991190806554) (lf 15234859020) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401457250336) (lf 7010609509406131847194) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227943)) (node (node (lf 33537051025429) (lf 123159530176596) (lf 33537051025429) (lf 33537051025429)) (node (lf 8412670172895966150788) (lf 16845766704) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941707) (lf 118758262374436) (lf 1941707) (lf 1941707)) (lf 3506533)) (node (node (lf 2751782949) (lf 1008908577555562554) (lf 2751782949) (lf 2751782949)) (node (lf 131405666967751) (lf 90169349013516) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023603) (lf 104466221613116) (lf 2023603) (lf 2023603)) (lf 14362001413))) (node (node (node (lf 10403029131) (lf 1008923970718318620) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715618958) (lf 1144031961552912470) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108004270018969750) (lf 107762072190996) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 17249042656)) (node (node (lf 7748434236364146507923) (lf 1008901980485795886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091067) (lf 15234924564) (lf 16980091067) (lf 16980091067)) (node (lf 57731139018789) (lf 90170691190816) (lf 57731139018789) (lf 57731139018789)) (lf 3375425)) (node (node (lf 12819062927) (lf 15301640282) (lf 12819062927) (lf 12819062927)) (node (lf 5973286983) (lf 15235268670) (lf 5973286983) (lf 5973286983)) (node (lf 7315693645) (lf 1153035864956862502) (lf 7315693645) (lf 7315693645)) (lf 3391859)) (node (node (lf 15637749925) (lf 9372080998813587701818) (lf 15637749925) (lf 15637749925)) (node (lf 62127843434513) (lf 107761535320076) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980549845) (lf 8560262132181328658494) (lf 16980549845) (lf 16980549845)) (lf 102262634921989)))) (node (node (node (node (lf 1138823) (lf 95664357097500) (lf 1138823) (lf 1138823)) (node (lf 12684976293) (lf 963883575995449422) (lf 12684976293) (lf 12684976293)) (node (lf 6107619411) (lf 1153009475066789902) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466033208) (lf 140750776680518) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 9961593105863934074886) (lf 8053981212) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12685041829) (lf 1144037459111051360) (lf 12685041829) (lf 12685041829)) (node (lf 123159866687640) (lf 7231871356900223533078) (lf 123159866687640) (lf 123159866687640)) (lf 3260687)) (node (node (lf 3825410071) (lf 123157785346106) (lf 3825410071) (lf 3825410071)) (node (lf 4094107681) (lf 1022413883174158368) (lf 4094107681) (lf 4094107681)) (node (lf 62129454243913) (lf 8560136014899087638560) (lf 62129454243913) (lf 62129454243913)) (lf 3244369)) (node (node (lf 3422855203) (lf 17046683750) (lf 3422855203) (lf 3422855203)) (node (lf 1679437) (lf 15571116136) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 114361021104176) (lf 17114718383) (lf 17114718383)) (lf 3441023))) (node (node (node (lf 1105927) (lf 102262098051100) (lf 1105927) (lf 1105927)) (node (lf 1062952877965000844) (lf 8412679184486756958292) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 134704738771141) (lf 17181032462) (lf 134704738771141) (lf 134704738771141)) (node (lf 141304224719037) (lf 2097246) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5436088337) (lf 139649654702126) (lf 5436088337) (lf 5436088337)) (node (lf 8120639513) (lf 1022398488668962828) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451415) (lf 17181098006) (lf 69825364451415) (lf 69825364451415)) (lf 3178785)) (node (node (lf 14563942553) (lf 116562057658446) (lf 14563942553) (lf 14563942553)) (node (lf 8338874188302428700867) (lf 1044959919126413348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893003) (lf 1153040262600785952) (lf 893003) (lf 893003)) (lf 3162463)) (node (node (lf 1876133) (lf 927843785336537146) (lf 1876133) (lf 1876133)) (node (lf 1695823) (lf 1153002877862707212) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 1153025970560024632) (lf 811091) (lf 811091)) (lf 125353386082332))) (node (node (node (lf 1253509) (lf 1008919572671741980) (lf 1253509) (lf 1253509)) (node (lf 97318524477583) (lf 117655261102166) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038389123694614) (lf 90169885884436) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 140204310388927)) (node (node (lf 3422724115) (lf 8412643134799017001006) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648923) (lf 140752723214348) (lf 103916399648923) (lf 103916399648923)) (node (lf 141302345375905) (lf 107762474844186) (lf 141302345375905) (lf 141302345375905)) (lf 3408175)) (node (node (lf 33537319477261) (lf 14228062292) (lf 33537319477261) (lf 33537319477261)) (node (lf 56630687948871) (lf 1022435875017654328) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958091) (lf 6789194543922755797030) (lf 1958091) (lf 1958091)) (lf 3457383)) (node (node (lf 3288670245) (lf 1135009369000984634) (lf 3288670245) (lf 3288670245)) (node (lf 131405532684431) (lf 96766418878476) (lf 131405532684431) (lf 131405532684431)) (node (lf 1859795) (lf 8560226102284798001212) (lf 1859795) (lf 1859795)) (lf 15033171973))) (node (node (node (lf 11476787339) (lf 125351037190172) (lf 11476787339) (lf 11476787339)) (node (lf 7583703081) (lf 1135030259721961562) (lf 7583703081) (lf 7583703081)) (node (lf 66526426882133) (lf 1153035863748902932) (lf 66526426882133) (lf 66526426882133)) (lf 3547567)) (node (node (lf 10182981044251920580612) (lf 9298167915131978907694) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4228341807) (lf 1022413882503069718) (lf 4228341807) (lf 4228341807)) (node (lf 128108474179749) (lf 91270202834976) (lf 128108474179749) (lf 128108474179749)) (lf 3547567)) (node (node (lf 104464343318670) (lf 16912449626) (lf 104464343318670) (lf 104464343318670)) (node (lf 7047028805) (lf 1022431477910601798) (lf 7047028805) (lf 7047028805)) (node (lf 1941733) (lf 127554489745446) (lf 1941733) (lf 1941733)) (lf 3408249)) (node (node (lf 8560118009301034123428) (lf 954875279242330188) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62128917192777) (lf 8560226075896518934540) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007253) (lf 17181425726) (lf 2007253) (lf 2007253)) (lf 117656670486614))))) (node (node (node (node (node (lf 90119) (lf 139646433181703) (lf 90119) (lf 90119)) (node (lf 1433771) (lf 9371954907919625748556) (lf 1433771) (lf 1433771)) (node (lf 101553901350691461164236816) (lf 17181016076) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523800679) (lf 8560181070686570725444) (lf 8523800679) (lf 8523800679))) (node (node (lf 1155085) (lf 1026943867054456860) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 8053981274) (lf 1466419) (lf 1466419)) (node (lf 103971162662587912732344344) (lf 140747421237268) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3260681)) (node (node (lf 1237015) (lf 9298185929530488422446) (lf 1237015) (lf 1237015)) (node (lf 140200551866543) (lf 124804636852246) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003056068993060733092) (lf 7674638256163890004000) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342661)) (node (node (lf 2214830097) (lf 15033368672) (lf 2214830097) (lf 2214830097)) (node (lf 5302231115) (lf 1022435876628267088) (lf 5302231115) (lf 5302231115)) (node (lf 7584211047) (lf 101166881374256) (lf 7584211047) (lf 7584211047)) (lf 3219847))) (node (node (node (lf 1335443) (lf 14227767324) (lf 1335443) (lf 1335443)) (node (lf 15906250917) (lf 113257214591054) (lf 15906250917) (lf 15906250917)) (node (lf 14430134419) (lf 1153018271159943182) (lf 14430134419) (lf 14430134419)) (node (lf 1007707) (lf 127557308317776) (lf 1007707) (lf 1007707))) (node (node (lf 13892968591) (lf 112161863598126) (lf 13892968591) (lf 13892968591)) (node (lf 12416491669) (lf 1144039658134224996) (lf 12416491669) (lf 12416491669)) (node (lf 12765696389844703002650) (lf 7674674279463350894614) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3277077)) (node (node (lf 3825475609) (lf 138550948364346) (lf 3825475609) (lf 3825475609)) (node (lf 1441185969645944864) (lf 1022435873407041568) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 62129454227497) (lf 107762877497376) (lf 62129454227497) (lf 62129454227497)) (lf 3424599)) (node (node (lf 8338730055520019054755) (lf 17046683768) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 5903597691702104670220) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454063665) (lf 127555160834096) (lf 62129454063665) (lf 62129454063665)) (lf 9060532229))) (node (node (node (lf 1171591) (lf 963882476215304220) (lf 1171591) (lf 1171591)) (node (lf 34637904994343) (lf 1008922871609426004) (lf 34637904994343) (lf 34637904994343)) (node (lf 972894631594852500) (lf 82473304375316) (lf 972894631594852500) (lf 972894631594852500)) (lf 2089087)) (node (node (lf 14026940559) (lf 8412553062806469427246) (lf 14026940559) (lf 14026940559)) (node (lf 33539064487963) (lf 1022408384273760268) (lf 33539064487963) (lf 33539064487963)) (node (lf 1843297) (lf 90170288537626) (lf 1843297) (lf 1843297)) (lf 3178789)) (node (node (lf 12550627475) (lf 13825261646) (lf 12550627475) (lf 12550627475)) (node (lf 117111747289283) (lf 15235072038) (lf 117111747289283) (lf 117111747289283)) (node (lf 811083) (lf 1153049058693939232) (lf 811083) (lf 811083)) (lf 3408225)) (node (node (lf 96218610196643) (lf 954865383637680186) (lf 96218610196643) (lf 96218610196643)) (node (lf 52232238784527) (lf 6493974566855176880140) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056437) (lf 1153040264211398712) (lf 2056437) (lf 2056437)) (lf 139646432673799))) (node (node (node (lf 756688309946728580) (lf 963886874261880860) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 105015105872015) (lf 1026938369630568534) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804250415255) (lf 1153018271562596372) (lf 135804250415255) (lf 135804250415255)) (lf 1148555360443678910)) (node (node (lf 12013707411) (lf 954858786031042606) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 15234875406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214162190496) (lf 10335535130) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3359035)) (node (node (lf 10805797007) (lf 125358687682646) (lf 10805797007) (lf 10805797007)) (node (lf 118211393151171) (lf 140754334187576) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056363) (lf 8560118003799113007142) (lf 2056363) (lf 2056363)) (lf 3375473)) (node (node (lf 7046897705) (lf 1026922976467779642) (lf 7046897705) (lf 7046897705)) (node (lf 1071971074416623758) (lf 7010609501709550452748) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389599349) (lf 1044938474623057980) (lf 8389599349) (lf 8389599349)) (lf 983045)))) (node (node (node (node (lf 548875) (lf 125353386098788) (lf 548875) (lf 548875)) (node (lf 11745452195) (lf 9298185946023162839116) (lf 11745452195) (lf 11745452195)) (node (lf 123159329751244) (lf 5903633721598635327502) (lf 123159329751244) (lf 123159329751244)) (node (lf 17047675094) (lf 17181474884) (lf 17047675094) (lf 17047675094))) (node (node (lf 9887797112474236461060) (lf 1144037459110920220) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1532083) (lf 139646433427546) (lf 1532083) (lf 1532083)) (node (lf 123709622509781) (lf 6789122477532624715798) (lf 123709622509781) (lf 123709622509781)) (lf 3195149)) (node (node (lf 1252047976952643590) (lf 1135002771931398190) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4228358201) (lf 1022431474957811738) (lf 4228358201) (lf 4228358201)) (node (lf 108203214782563847118798886) (lf 7674674284960909033504) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260743)) (node (node (lf 10625756950164750401552) (lf 15301738596) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 6107521035) (lf 140752723771472) (lf 6107521035) (lf 6107521035)) (node (lf 8523735143) (lf 8560136023695180660784) (lf 8523735143) (lf 8523735143)) (lf 3441021))) (node (node (node (lf 172037) (lf 15301640220) (lf 172037) (lf 172037)) (node (lf 12684927117) (lf 1026933971584057422) (lf 12684927117) (lf 12684927117)) (node (lf 48933972254741) (lf 108861181181966) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 1153049061915164752) (lf 2056379) (lf 2056379))) (node (node (lf 2214731791) (lf 11677679662) (lf 2214731791) (lf 2214731791)) (node (lf 1098981675520901284) (lf 1144039658134372452) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 53332690034775) (lf 1153024868766679062) (lf 53332690034775) (lf 53332690034775)) (lf 3277079)) (node (node (lf 10805780631) (lf 123158993305676) (lf 10805780631) (lf 10805780631)) (node (lf 4765294659) (lf 1044959918857977888) (lf 4765294659) (lf 4765294659)) (node (lf 1908964) (lf 1153030366995988512) (lf 1908964) (lf 1908964)) (lf 3342681)) (node (node (lf 10773348921001831055364) (lf 8412634134196832010298) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130306155323533) (lf 78074720927756) (lf 130306155323533) (lf 130306155323533)) (node (lf 974965) (lf 7674692312553558081592) (lf 974965) (lf 974965)) (lf 1105948))) (node (node (node (lf 204817) (lf 112157031759900) (lf 204817) (lf 204817)) (node (lf 91277957943850287122169894) (lf 116555749572692) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1098997070629994644) (lf 7010483405318030360596) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 14093884496544902529086)) (node (node (lf 11879587985) (lf 9297996778346138517550) (lf 11879587985) (lf 11879587985)) (node (lf 94905178124558541550665754) (lf 1022425976460066828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287299617) (lf 1153018271965249562) (lf 53332287299617) (lf 53332287299617)) (lf 3309861)) (node (node (lf 18143888236557) (lf 139651802185806) (lf 18143888236557) (lf 18143888236557)) (node (lf 954875284410613892) (lf 1022431476434206768) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1958125) (lf 104464611000356) (lf 1958125) (lf 1958125)) (lf 3391845)) (node (node (lf 95668787273862) (lf 963872582892437562) (lf 95668787273862) (lf 95668787273862)) (node (lf 100949364644899552838074382) (lf 8560009903114404757516) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056439) (lf 140749837156408) (lf 2056439) (lf 2056439)) (lf 12483338298))) (node (node (node (lf 1812062219) (lf 116555749425180) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715651750) (lf 117655798071382) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 972895731106496662) (lf 7674692292762348781588) (lf 972895731106496662) (lf 972895731106496662)) (lf 141304291885280)) (node (node (lf 14161207443) (lf 963865985285799982) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860061) (lf 1022420479438716948) (lf 68723570860061) (lf 68723570860061)) (node (lf 1859779) (lf 1153049058291286042) (lf 1859779) (lf 1859779)) (lf 3506491)) (node (node (lf 12819112079) (lf 138552827412566) (lf 12819112079) (lf 12819112079)) (node (lf 117661570228358) (lf 16845865020) (lf 117661570228358) (lf 117661570228358)) (node (lf 8389533805) (lf 107763280150566) (lf 8389533805) (lf 8389533805)) (lf 3482023)) (node (node (lf 15637749927) (lf 1144016568390123578) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434573) (lf 1153024868095590412) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389566549) (lf 114361960628286) (lf 8389566549) (lf 8389566549)) (lf 17046683653)))) (node (node (node (node (lf 1138821) (lf 927837185984806940) (lf 1138821) (lf 1138821)) (node (lf 11879669925) (lf 1135019264605814860) (lf 11879669925) (lf 11879669925)) (node (lf 123159329734800) (lf 6789122473134578204686) (lf 123159329734800) (lf 123159329734800)) (node (lf 66527500640313) (lf 1153035867104346182) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1171471) (lf 1135032458745249820) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 123153356210272) (lf 12550824083) (lf 12550824083)) (node (lf 123159866687700) (lf 8560009908611962896406) (lf 123159866687700) (lf 123159866687700)) (lf 3162383)) (node (node (lf 1253401) (lf 116560715481146) (lf 1253401) (lf 1253401)) (node (lf 4228325409) (lf 1044959918455324698) (lf 4228325409) (lf 4228325409)) (node (lf 66527500755045) (lf 7010609512704666730528) (lf 66527500755045) (lf 66527500755045)) (lf 3457359)) (node (node (lf 1335331) (lf 917606) (lf 1335331) (lf 1335331)) (node (lf 13893198019) (lf 140752723837016) (lf 13893198019) (lf 13893198019)) (node (lf 8523735087) (lf 1153025970023153712) (lf 8523735087) (lf 8523735087)) (lf 3359103))) (node (node (node (lf 1220741) (lf 16912449564) (lf 1220741) (lf 1220741)) (node (lf 846773498378748044) (lf 1135020364117442638) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 119311307530437) (lf 1153035863346249742) (lf 119311307530437) (lf 119311307530437)) (node (lf 1711436586065756220) (lf 140751984640088) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 3288473613) (lf 11677859886) (lf 3288473613) (lf 3288473613)) (node (lf 1098981675520786580) (lf 139646433427558) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 69825498701911) (lf 1153035863883120662) (lf 69825498701911) (lf 69825498701911)) (lf 3440925)) (node (node (lf 12416393365) (lf 13691191372) (lf 12416393365) (lf 12416393365)) (node (lf 13624729795) (lf 1022425978070679588) (lf 13624729795) (lf 13624729795)) (node (lf 15638233256) (lf 1153035864554209312) (lf 15638233256) (lf 15638233256)) (lf 3473755)) (node (node (lf 1384613) (lf 7896134307331279798330) (lf 1384613) (lf 1384613)) (node (lf 1062963875027697804) (lf 7674512144379207122956) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974947) (lf 7674701319752812838968) (lf 974947) (lf 974947)) (lf 113254932381701))) (node (node (node (lf 1187975) (lf 1144026463994478620) (lf 1187975) (lf 1187975)) (node (lf 105015240155307) (lf 1135023662652391508) (lf 105015240155307) (lf 105015240155307)) (node (lf 48934106488855) (lf 1153009475469443092) (lf 48934106488855) (lf 48934106488855)) (lf 141304358953199)) (node (node (lf 1204243) (lf 7822347324439237607470) (lf 1204243) (lf 1204243)) (node (lf 105016045559987) (lf 16845471756) (lf 105016045559987) (lf 105016045559987)) (node (lf 141302345441489) (lf 7674692296060883664922) (lf 141302345441489) (lf 141302345441489)) (lf 3260711)) (node (node (lf 33537051025421) (lf 125358553464916) (lf 33537051025421) (lf 33537051025421)) (node (lf 1026937276964839556) (lf 124806381682736) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1941675) (lf 1153040262869221412) (lf 1941675) (lf 1941675)) (lf 3359079)) (node (node (lf 3288670247) (lf 1026922976333479994) (lf 3288670247) (lf 3288670247)) (node (lf 114912858267791) (lf 1153011673955860492) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056419) (lf 107764756545596) (lf 2056419) (lf 2056419)) (lf 14362386518))) (node (node (node (lf 11476770955) (lf 1026938369496236060) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 1135024762164019286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108003719927611542) (lf 1153029266679037972) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162371)) (node (node (lf 1220629) (lf 95665565417518) (lf 1220629) (lf 1220629)) (node (lf 16980091067) (lf 16845537300) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280644) (lf 8560027928508030550048) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408193)) (node (node (lf 12819030159) (lf 835674) (lf 12819030159) (lf 12819030159)) (node (lf 7047028807) (lf 16845881406) (lf 7047028807) (lf 7047028807)) (node (lf 8389501005) (lf 118758396592166) (lf 8389501005) (lf 8389501005)) (lf 3424627)) (node (node (lf 12416589993) (lf 8265069198701746569292) (lf 12416589993) (lf 12416589993)) (node (lf 62127843418185) (lf 8560172032700990390284) (lf 62127843418185) (lf 62127843418185)) (node (lf 2072821) (lf 1153040264614051902) (lf 2072821) (lf 2072821)) (lf 102262634921991)))) (node (node (node (node (lf 1204359) (lf 95665565057052) (lf 1204359) (lf 1204359)) (node (lf 11476967565) (lf 8265105228598277226574) (lf 11476967565) (lf 11476967565)) (node (lf 14430150867) (lf 7305658328797149446158) (lf 14430150867) (lf 14430150867)) (node (lf 13872496543862660726840) (lf 1153049061244076102) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 13892722831) (lf 139646433361948) (lf 13892722831) (lf 13892722831)) (node (lf 12685041813) (lf 1135030259722158176) (lf 12685041813) (lf 12685041813)) (node (lf 123159866671256) (lf 7305658333195195957270) (lf 123159866671256) (lf 123159866671256)) (lf 3326223)) (node (node (lf 5972893719) (lf 125356808634426) (lf 5972893719) (lf 5972893719)) (node (lf 4094042145) (lf 1022418281220735008) (lf 4094042145) (lf 4094042145)) (node (lf 62129454243881) (lf 1153024869437767712) (lf 62129454243881) (lf 62129454243881)) (lf 3260753)) (node (node (lf 2886000675) (lf 983152) (lf 2886000675) (lf 2886000675)) (node (lf 44535388872717) (lf 2097251) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040714415) (lf 1153035865627951152) (lf 16040714415) (lf 16040714415)) (lf 3473791))) (node (node (node (lf 122887) (lf 102262634922012) (lf 122887) (lf 122887)) (node (lf 1062952877562298508) (lf 963886875335639124) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 119311307415701) (lf 140747018584078) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153060609606975724) (lf 17181769832) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5436219409) (lf 7527109347266800336942) (lf 5436219409) (lf 5436219409)) (node (lf 1405189058262794264) (lf 1022399588180606988) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 69825364451407) (lf 140747555454998) (lf 69825364451407) (lf 69825364451407)) (lf 3211553)) (node (node (lf 14564139161) (lf 117661569302606) (lf 14564139161) (lf 14564139161)) (node (lf 1613893) (lf 1022413883576811558) (lf 1613893) (lf 1613893)) (node (lf 892971) (lf 10738188320) (lf 892971) (lf 892971)) (lf 3244383)) (node (node (lf 1368103) (lf 927843785873408058) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 6124994649384040972300) (lf 44535523139655) (lf 44535523139655)) (node (lf 811059) (lf 8560172056890246201400) (lf 811059) (lf 811059)) (lf 6845333511))) (node (node (node (lf 1384581) (lf 1026933971449659420) (lf 1384581) (lf 1384581)) (node (lf 105015240155279) (lf 1144031961552732246) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441748167) (lf 8560027921910960783380) (lf 119311441748167) (lf 119311441748167)) (lf 1153061709118619886)) (node (node (lf 1812127763) (lf 927837187595681838) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150620029098) (lf 1022405085873045518) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752589619408) (lf 114359544709146) (lf 140752589619408) (lf 140752589619408)) (lf 3457327)) (node (node (lf 33537050976269) (lf 138552693194836) (lf 33537050976269) (lf 33537050976269)) (node (lf 98530627489893313900199942) (lf 15235219512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958059) (lf 96768163708966) (lf 1958059) (lf 1958059)) (lf 3359083)) (node (node (lf 3825541157) (lf 1144016568389943354) (lf 3825541157) (lf 3825541157)) (node (lf 1071971074416656582) (lf 1153018271025725452) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1859763) (lf 118759872987196) (lf 1859763) (lf 1859763)) (lf 15033171975))) (node (node (node (lf 13624270987) (lf 7516930076) (lf 13624270987) (lf 13624270987)) (node (lf 7583703057) (lf 1144037459110920282) (lf 7583703057) (lf 7583703057)) (node (lf 66526963769431) (lf 118757188632596) (lf 66526963769431) (lf 66526963769431)) (lf 3383707)) (node (node (lf 10182981046451145187332) (lf 9371954891426951331886) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8523341883) (lf 1022425977131155478) (lf 8523341883) (lf 8523341883)) (node (lf 134705543946405) (lf 8560036935707285307424) (lf 134705543946405) (lf 134705543946405)) (lf 3178821)) (node (node (lf 104464343285902) (lf 17046683738) (lf 104464343285902) (lf 104464343285902)) (node (lf 5973352521) (lf 1022435875957178438) (lf 5973352521) (lf 5973352521)) (node (lf 16980484301) (lf 17181229094) (lf 16980484301) (lf 16980484301)) (lf 3424633)) (node (node (lf 1400875) (lf 8265105227498765598796) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 1153035863212032012) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023543) (lf 140750239809598) (lf 2023543) (lf 2023543)) (lf 117656804704342))))) (node (node (node (node (node (lf 548871) (lf 1026943867054456837) (lf 548871) (lf 548871)) (node (lf 1400995) (lf 1026932872072429644) (lf 1400995) (lf 1400995)) (node (lf 123709085573325) (lf 140746884366348) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800663) (lf 1153030369411907652) (lf 8523800663) (lf 8523800663))) (node (node (lf 9887580933094851559428) (lf 123152148201500) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3959840803) (lf 138546787516506) (lf 3959840803) (lf 3959840803)) (node (lf 103972048106303450790821912) (lf 1153049057888632852) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3293449)) (node (node (lf 1252013892092182534) (lf 95665028644910) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 17114325179) (lf 1044959918186889238) (lf 17114325179) (lf 17114325179)) (node (lf 9003074083391570215076) (lf 96767761055776) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162439)) (node (node (lf 6509830173) (lf 138553498501216) (lf 6509830173) (lf 6509830173)) (node (lf 6107537483) (lf 15235416144) (lf 6107537483) (lf 6107537483)) (node (lf 8523751535) (lf 8560118009296671146032) (lf 8523751535) (lf 8523751535)) (lf 3375485))) (node (node (node (lf 1597587) (lf 14362001436) (lf 1597587) (lf 1597587)) (node (lf 12685025421) (lf 1144027563506221134) (lf 12685025421) (lf 12685025421)) (node (lf 963886882651390098) (lf 101164599672846) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1007675) (lf 17181573200) (lf 1007675) (lf 1007675))) (node (node (lf 7600842263877932630150) (lf 113261375242286) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443187349) (lf 1135032458745348196) (lf 16443187349) (lf 16443187349)) (node (lf 12765696389844702937114) (lf 101165136543766) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3162391)) (node (node (lf 5972959257) (lf 139650460008506) (lf 5972959257) (lf 5972959257)) (node (lf 1441185969377509408) (lf 15235022880) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 66527500738601) (lf 7674737335355692335136) (lf 66527500738601) (lf 66527500738601)) (lf 3178841)) (node (node (lf 1351717) (lf 139654889193596) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 6493893502061884063756) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510992464) (lf 17181311024) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 9060614149))) (node (node (node (lf 1237127) (lf 112156226453532) (lf 1237127) (lf 1237127)) (node (lf 26941189316623) (lf 1026937270118940756) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098997070630109332) (lf 84672327663636) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 69826975096895)) (node (node (lf 10805715085) (lf 837765195048108078) (lf 10805715085) (lf 10805715085)) (node (lf 34638576115739) (lf 1022413881831981068) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690018385) (lf 91269800181786) (lf 53332690018385) (lf 53332690018385)) (lf 3195173)) (node (node (lf 12550627467) (lf 13825343566) (lf 12550627467) (lf 12550627467)) (node (lf 125907840311491) (lf 1044959919260631078) (lf 125907840311491) (lf 125907840311491)) (node (lf 811051) (lf 91270471270436) (lf 811051) (lf 811051)) (lf 3490145)) (node (node (lf 783718705347707014) (lf 963872580879171642) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 52232104501263) (lf 7010483400919983849484) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007267) (lf 12348801080) (lf 2007267) (lf 2007267)) (lf 11678031918))) (node (node (node (lf 1138699) (lf 116554273030172) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 1026938370301657174) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211661586583) (lf 101165002326036) (lf 118211661586583) (lf 118211661586583)) (lf 141304359002337)) (node (node (lf 14161191059) (lf 954858786567913518) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 1044959917650018318) (lf 1548349) (lf 1548349)) (node (lf 827491) (lf 127553684439066) (lf 827491) (lf 827491)) (lf 3391803)) (node (node (lf 12819112091) (lf 14362132566) (lf 12819112091) (lf 12819112091)) (node (lf 963883583311200390) (lf 1022425979681292348) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1663147) (lf 103365233573926) (lf 1663147) (lf 1663147)) (lf 3408241)) (node (node (lf 11342766245) (lf 1026922977138868282) (lf 11342766245) (lf 11342766245)) (node (lf 1071970524325265550) (lf 7305757406889440149516) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121131109) (lf 140750105591868) (lf 8121131109) (lf 8121131109)) (lf 1089656)))) (node (node (node (node (lf 286739) (lf 138546787581957) (lf 286739) (lf 286739)) (node (lf 12550791339) (lf 112157703061580) (lf 12550791339) (lf 12550791339)) (node (lf 1008921229322190992) (lf 6124994650483552600078) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 66528440295513) (lf 1153049061109858372) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13758472331) (lf 125351171489820) (lf 13758472331) (lf 13758472331)) (node (lf 1466531) (lf 1026943867188707424) (lf 1466531) (lf 1466531)) (node (lf 119311441764505) (lf 7305631311597431685142) (lf 119311441764505) (lf 119311441764505)) (lf 3244301)) (node (node (lf 14429659287) (lf 1135002771931463726) (lf 14429659287) (lf 14429659287)) (node (lf 4228358193) (lf 1022435873004388378) (lf 4228358193) (lf 4228358193)) (node (lf 108203214782563297027211302) (lf 101165807632416) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3293511)) (node (node (lf 15100813465) (lf 15301804132) (lf 15100813465) (lf 15100813465)) (node (lf 13893214411) (lf 15235481688) (lf 13893214411) (lf 13893214411)) (node (lf 7449927759) (lf 1153024870511509552) (lf 7449927759) (lf 7449927759)) (lf 3473789))) (node (node (node (lf 303109) (lf 835612) (lf 303109) (lf 303109)) (node (lf 15906349221) (lf 1026933972255146062) (lf 15906349221) (lf 15906349221)) (node (lf 12544308436063486623812) (lf 1153030365788028942) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2072701) (lf 14496284760) (lf 2072701) (lf 2072701))) (node (node (lf 3288473615) (lf 123156980039726) (lf 3288473615) (lf 3288473615)) (node (lf 1098981675520901268) (lf 138546787516518) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 53332690034767) (lf 104463671476246) (lf 53332690034767) (lf 53332690034767)) (lf 3293463)) (node (node (lf 12416393367) (lf 125358016593996) (lf 12416393367) (lf 12416393367)) (node (lf 5033730115) (lf 140752723378208) (lf 5033730115) (lf 5033730115)) (node (lf 15638233256) (lf 114359947362336) (lf 15638233256) (lf 15638233256)) (lf 3359067)) (node (node (lf 1315106069458231300) (lf 918836586081779770) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 130305886822541) (lf 6051198665889813790732) (lf 130305886822541) (lf 130305886822541)) (node (lf 958563) (lf 103366441533496) (lf 958563) (lf 958563)) (lf 102263507337244))) (node (node (node (lf 335889) (lf 112157702848540) (lf 335889) (lf 335889)) (node (lf 91277957880799342247591950) (lf 116556286443604) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1761367) (lf 7674566191972782178324) (lf 1761367) (lf 1761367)) (lf 14093884496544902398014)) (node (node (lf 14027071633) (lf 9371783754641110941742) (lf 14027071633) (lf 14027071633)) (node (lf 94905178124558541550600218) (lf 1022431474018287628) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585320401457315920) (lf 101165404979226) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326245)) (node (node (lf 33537319477275) (lf 117661971955796) (lf 33537319477275) (lf 33537319477275)) (node (lf 1026932878448541828) (lf 1022435874480783408) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941731) (lf 7674737337554715590692) (lf 1941731) (lf 1941731)) (lf 3424613)) (node (node (lf 95668720124038) (lf 9298122885732774887482) (lf 95668720124038) (lf 95668720124038)) (node (lf 114912858300615) (lf 1153009474932572172) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023651) (lf 1153049060304551992) (lf 2023651) (lf 2023651)) (lf 13825531982))) (node (node (node (lf 5033385995) (lf 116556286296092) (lf 5033385995) (lf 5033385995)) (node (lf 8781442908838841073806) (lf 117655798153302) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1108004270019068054) (lf 103364025614356) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 141304291885280)) (node (node (lf 12013756563) (lf 963865985822670894) (lf 12013756563) (lf 12013756563)) (node (lf 8389107741) (lf 1022431474555158548) (lf 8389107741) (lf 8389107741)) (node (lf 1859747) (lf 6125057710773940551712) (lf 1859747) (lf 1859747)) (lf 3522875)) (node (node (lf 10403111055) (lf 139652339056726) (lf 10403111055) (lf 10403111055)) (node (lf 4899528773) (lf 1022431477373730878) (lf 4899528773) (lf 4899528773)) (node (lf 7584194637) (lf 7674737338654227218470) (lf 7584194637) (lf 7584194637)) (lf 3539313)) (node (node (lf 11879653541) (lf 1135009369001230394) (lf 11879653541) (lf 11879653541)) (node (lf 62127843434569) (lf 104463000387596) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852564565) (lf 1153035866567475262) (lf 7852564565) (lf 7852564565)) (lf 17046741118)))) (node (node (node (node (lf 1204357) (lf 954858784151683100) (lf 1204357) (lf 1204357)) (node (lf 12685025451) (lf 1144026463994773580) (lf 12685025451) (lf 12685025451)) (node (lf 5839167571) (lf 7674566188674247294990) (lf 5839167571) (lf 5839167571)) (node (lf 13872496543863466164312) (lf 13288325190) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 9961448974183116652550) (lf 7517028380) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12685090995) (lf 123153356292192) (lf 12685090995) (lf 12685090995)) (node (lf 1008925627905638552) (lf 1153009475603660822) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3211535)) (node (node (lf 1677910037) (lf 117660227125306) (lf 1677910037) (lf 1677910037)) (node (lf 4228259873) (lf 1022407286104293408) (lf 4228259873) (lf 4228259873)) (node (lf 57731273498665) (lf 7674692299359418548256) (lf 57731273498665) (lf 57731273498665)) (lf 3178833)) (node (node (lf 2617548835) (lf 983142) (lf 2617548835) (lf 2617548835)) (node (lf 13893197963) (lf 1859678) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 107763951239216) (lf 7449731119) (lf 7449731119)) (lf 3383707))) (node (node (node (lf 1351813) (lf 17046683676) (lf 1351813) (lf 1351813)) (node (lf 1062952877965000868) (lf 963886874530332756) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 119311307530389) (lf 9530228750) (lf 119311307530389) (lf 119311307530389)) (node (lf 1711436586065690684) (lf 1153049062452035672) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5435957261) (lf 11677925422) (lf 5435957261) (lf 5435957261)) (node (lf 1515577) (lf 138546787582064) (lf 1515577) (lf 1515577)) (node (lf 69825498701903) (lf 118757322850326) (lf 69825498701903) (lf 69825498701903)) (lf 3490077)) (node (node (lf 14563877013) (lf 138552156323916) (lf 14563877013) (lf 14563877013)) (node (lf 14161600707) (lf 1022431475628900388) (lf 14161600707) (lf 14161600707)) (node (lf 909421) (lf 118757993938976) (lf 909421) (lf 909421)) (lf 3490139)) (node (node (lf 15369314469) (lf 8265069188806141919290) (lf 15369314469) (lf 15369314469)) (node (lf 1062962225558880396) (lf 7969660049559096819724) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974931) (lf 104465953177656) (lf 974931) (lf 974931)) (lf 117656804573212))) (node (node (node (lf 1253511) (lf 954876376337989660) (lf 1253511) (lf 1253511)) (node (lf 97318524510351) (lf 1008923970718351446) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232641372183) (lf 6789140490831622602772) (lf 52232641372183) (lf 52232641372183)) (lf 141304358953151)) (node (node (lf 1543675923) (lf 7896134300734210031662) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559979) (lf 124803965763596) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709622460577) (lf 103364428267546) (lf 123709622460577) (lf 123709622460577)) (lf 3309863)) (node (node (lf 18143888187405) (lf 14227914836) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 1044959919931719728) (lf 1630279) (lf 1630279)) (node (lf 1958115) (lf 127554355527716) (lf 1958115) (lf 1958115)) (lf 3408231)) (node (node (lf 3825541159) (lf 102262098313274) (lf 3825541159) (lf 3825541159)) (node (lf 131405666967695) (lf 91268860657676) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056403) (lf 108864268189756) (lf 2056403) (lf 2056403)) (lf 737285))) (node (node (node (lf 13624254603) (lf 117655261069340) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 123152819290202) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 114359142055956) (lf 1777753) (lf 1777753)) (lf 3416479)) (node (node (lf 10182728842672787832836) (lf 1008901981559586862) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 2072765) (lf 1022405086409916438) (lf 2072765) (lf 2072765)) (node (lf 107598678076773038304280612) (lf 1153011675298037792) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473729)) (node (node (lf 87971266216078) (lf 917594) (lf 87971266216078) (lf 87971266216078)) (node (lf 5436416069) (lf 140754334236734) (lf 5436416069) (lf 5436416069)) (node (lf 16980484325) (lf 1153040263003439142) (lf 16980484325) (lf 16980484325)) (lf 3252619)) (node (node (lf 15637815465) (lf 8412670172889455689804) (lf 15637815465) (lf 15637815465)) (node (lf 62128917192781) (lf 108861046964236) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443547861) (lf 12751454270) (lf 16443547861) (lf 16443547861)) (lf 102263642062906)))) (node (node (node (node (lf 1204363) (lf 1135002771930857500) (lf 1204363) (lf 1204363)) (node (lf 12684976269) (lf 963883577471844430) (lf 12684976269) (lf 12684976269)) (node (lf 14295916739) (lf 1153012773601722382) (lf 14295916739) (lf 14295916739)) (node (lf 13872496542763149099064) (lf 118761215164496) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 113811198713999) (lf 138546787581980) (lf 113811198713999) (lf 113811198713999)) (node (lf 12013838485) (lf 9372081019704308629600) (lf 12013838485) (lf 12013838485)) (node (lf 52232909905947) (lf 91269531746326) (lf 52232909905947) (lf 52232909905947)) (lf 3178773)) (node (node (lf 2214797333) (lf 12483084346) (lf 2214797333) (lf 2214797333)) (node (lf 3825606689) (lf 1022424878290599968) (lf 3825606689) (lf 3825606689)) (node (lf 66527500754985) (lf 7674701306558673305632) (lf 66527500754985) (lf 66527500754985)) (lf 3342673)) (node (node (lf 3422871587) (lf 16912449648) (lf 3422871587) (lf 3422871587)) (node (lf 12249124497688531386436) (lf 2097379) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 139654017433774) (lf 118759067680816) (lf 139654017433774) (lf 139654017433774)) (lf 3506559))) (node (node (node (lf 188423) (lf 1144016568389681180) (lf 188423) (lf 188423)) (node (lf 1062952877964951692) (lf 963886876543598676) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 134704738771093) (lf 1153049057485979662) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153060609606975676) (lf 140753058463838) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 9731956877) (lf 7896044228741662457902) (lf 9731956877) (lf 9731956877)) (node (lf 12416516248) (lf 1022401787203895308) (lf 12416516248) (lf 12416516248)) (node (lf 69825364418639) (lf 1153049058022850582) (lf 69825364418639) (lf 69825364418639)) (lf 3244321)) (node (node (lf 1269787) (lf 13825163342) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 1022425978204897318) (lf 55531042086981) (lf 55531042086981)) (node (lf 909411) (lf 127554087092256) (lf 909411) (lf 909411)) (lf 3318163)) (node (node (lf 56628003282983) (lf 9298086856935755857978) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535523139599) (lf 6936651388628737638412) (lf 44535523139599) (lf 44535523139599)) (node (lf 679987) (lf 114361557975096) (lf 679987) (lf 679987)) (lf 9060532252))) (node (node (node (lf 1253521) (lf 113257214492700) (lf 1253521) (lf 1253521)) (node (lf 131404458762415) (lf 1008923971792142422) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311441748119) (lf 6789194534027151147028) (lf 119311441748119) (lf 119311441748119)) (lf 9445881521099734106302)) (node (node (lf 3422773267) (lf 927837188803641390) (lf 3422773267) (lf 3422773267)) (node (lf 9224227824150620029082) (lf 1022413881966198798) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709555343520) (lf 8560226083593100328986) (lf 123709555343520) (lf 123709555343520)) (lf 3162419)) (node (node (lf 10478020867438799962132) (lf 139652204838996) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 98531217785703672605851654) (lf 16845832248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859787) (lf 8560081975002093977638) (lf 1859787) (lf 1859787)) (lf 3391851)) (node (node (lf 7046766629) (lf 1008908578629353530) (lf 7046766629) (lf 7046766629)) (node (lf 936862535504150670) (lf 101164465455116) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1728691) (lf 1153040264479834172) (lf 1728691) (lf 1728691)) (lf 15301910628))) (node (node (node (lf 11476885643) (lf 8053800988) (lf 11476885643) (lf 11476885643)) (node (lf 11879702697) (lf 125351171489882) (lf 11879702697) (lf 11879702697)) (node (lf 66526963769429) (lf 9932881940) (lf 66526963769429) (lf 66526963769429)) (lf 3178761)) (node (node (lf 14295408787) (lf 1026916379398012974) (lf 14295408787) (lf 14295408787)) (node (lf 8523341871) (lf 1022431474689376278) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041039229124) (lf 1153012774809681952) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195205)) (node (node (lf 104463940632718) (lf 125359358771296) (lf 104463940632718) (lf 104463940632718)) (node (lf 7047094345) (lf 15235334214) (lf 7047094345) (lf 7047094345)) (node (lf 2072813) (lf 140748629196838) (lf 2072813) (lf 2072813)) (lf 3449251)) (node (node (lf 3959808043) (lf 963882477289128012) (lf 3959808043) (lf 3959808043)) (node (lf 101553310987325458780586000) (lf 118756651761676) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 1153049060707205182) (lf 8523817079) (lf 8523817079)) (lf 117655797940229))))))
set_option maxRecDepth 524288 in
private def p25465 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1240e541cf8092073a1b5c04b06d50da6025836886cf012c1b3436d80960db2330c62b0cc1197e315865e8cc718ac331465d8c561972332c62b0cc9073602481cc85cb18b4172463f8c5218fa049c0330125069627781a4867713b419d4103806a040a053c045014d044e02381128a0313ac280450589d614121a7c039069d0d3601c834c86a700e41a9435180720d421aac03906a90b7631682dc85bf18b416f42e18c5a0b82171c62d05c5140e27585028a0f13ac28346438c52190a320c6290c8118f6314863c93b718844ed467580923ad2009c67500253d1e03d8f4580fa15a26c0cd810b4a35ca7a1c7790c2d3d066d58da10c2a362279fc36b09da0cdc2f04db38ac2084c10885e1084b108c21280289b1f15842af80831d41347668e8db3063e363a79ec027003e0e626ebc3390732007c2134d679bae14246b34f3b8b1a143279cc205018a032c1378e6504713cde1e7833506d1276e312862713b53cd6025846c9a87373418f8d429e6730ac1238d6a9e13008c1cb8f089e632fbc63881571a413cbe09d81929e5b052c0ab8bc29e570e3c1f14f2998fe055c6004f2798e6336c0a88bf28c73188431c4f259c861d2a791c5eb0ae218ce31086329e430e2472246358c4218d278fcc5502a22f3a78ec2170ad13c6e20d84bb09491c563b687148dcb12ec32546398c721b9275dc6211d7618ca22ec45d0bc13c6636e86ea8db31e5c36c4f1783a62d1a52bca5700a51d460298a5701191a563b68750813300f43c1869501313c5601e80989e27163428546838eee1a0c02946c38e3e063437886c29e23100c776ceed00a53bce0298ef303513c3e3a7877f0f192dde18a8b769e1b118c0be4f0b8e4e1a9e3c186a69df304e477c47738f161dcc2e04f01831a3c0435546a18f0a1a8252bcefd0d0128ae06b8108943b287425684af0962288250eca1d145612e45314a1d897612f450e4a23944612fc52b4a2794ba12cc5134a1b896a12dc50d468d953e29ec25d8a6081cf039c3464f0986d60f9a3bac77f0eea1702394c7770e513c1e35d8f058f061a52781c7291e031ddc35f4eff85fa249277ec7850d193bee09d8ef9819a019277bc0cf00c93bd634687850d5106ae02981ab1de71b1c3404ef189161a1602986850e553bbe02984051ddb1a0c3bb871a9dd71a64364c7770d913ba606280649dcf04f403247378c0e12ec20d84a50e6e1d24376879f059e150c3294ee59c8a17b429d8630889b076c0d44445888a17242264e5b866e0cc4221472f89a6396c3974ee3840206a2392c77f0e493b8606880648ddf1bec377475b8eda1d6a76fc5530a9a0f7426a846c8c9b188c32685b905953b7672e878684db16a413b826c9db7106c25684a29d0b13a47424ed98c0a16343254ed786b6142a751c7471d453b5628985a89da70e3c1d84ed18d0a014a765c1f30a651b8e39f86e29cff1234765467d8cfa192a3cac5870c951d861778de68a971d842a547898c16197233bc6770f111cc61f685aa8cfb18943ca87990cfa19dc3c387311cfe14ec31b4ecf814a0f8a766c34b07613b2e20e846e9d93172c2ef84469d8f18b410783050b360b742e986649d8b1e5c3974ea38c4a129c25285411d45194631186508e8f18843ca87990cfa19dc3c387311d8919e633c87469d8b129c252853b0b6218c2761c6691c753b0620f8421005139e631683070cc911ce73c86d888db11cc2e8846c9d7f0e5c1ca80289d7b188c3188ebb9d123ae631186050b1a1932287c4e90a1d3ade0f681e70a013ad627781c88ebb19f43ae854a9d67152c3c387970eb93ac633c87369d5f15d4756c4bd0c463aac31887870cfa1cbc3ca86f89d5712f41c485930c4616b42d8864b1cb2128a754c78b0e613a9e1c9839100513a963258e599cb21cc212cc25905053a8e2db864a9d4313b427780289d3f181c25f864a8e271db43894e9d87d20f8a74dc5a91d331e243c587669d2f390c3b24e958b0233d2749c5871d23188c3264e8f8346073a746c0a5041e0c0c1384e8b89d615ec67a4e899cf21e523acc77f0eb13a1e0ff824c8ebf1d7c2a54e8586b6143a741c0c905053a062a587350eda1d8273fc625094616c431a464b8c46192a73ec3e90b4d39ee3978e798f2e1e1a36ec76d0db91a163b18684856b0cc41b442ab8556172c15a4e77819a064a0e3c04903d209640e34e758d42039e3c286bc81cb039c07285e09ce70a3416e4e7187a61042737c5d30bbe11aa736c035026a019267ec1f30a6133d631682090ad133be6778cfd03a633d2677c1d903be33ba735c04b00c939a66a285a51a69399e0498581046d1b1e3c286c69ccb079c02481a10395398e12c8e60803301240f581cb00320192730c04903d20732000c00d000a0004029835d0cfe1c1e3c187068c7319f43c386388dd31ba431c87870cfa1b943b882cb0a8e1702374c5390a7a170416587750efe1ba272fc59d07cd39763cb86e49cb71e5c3a14e598cee1e6272bc17904ba05da27fc4eb09fd395635587770d311be631185930712192c2db84a28cf719ec37c4e5383763946275834b0a0d393616685b31c99393e3cc86e78f161b9a726c2cf0a7a18ca725c6230e5e1cc433e86770f0e1e6431885370c95392634a87830e2d391e2a587990ebf1e2c3af4e458c4a10642514e438f2e1e52720c5f30c85) (q (ReplayFast.packedGroup 6 0x41260d685130385411e0668283208b018c0c95043818e3cba74dc56d1d350fee1fd8da9099636721fdc18b208a0a0c0e881f503d2410c1fd4c0786ea1a0a1fdc18b030e06247158dcd1afe0fdc1fd831b00821d446f38227180d411606480c3208638ac6038c3d07e20fdc811c06920463c52821c4cb1c4d410626284c91a1640fe0678412a07b034420946f78e7e1bda81dc5530ace08da81cc57f0bea190a1d2c3a5075a15a281bc04d009e185415e5035886a10ec2f050338756032c011809281df03bc03982db029140c63518698a05f03bc2f0502d81ae03e2815c1e7039113ee27d8534a05310f4081502788c6044a812c0e30205408e80b808aa04301cc049501f8386407636886c4a037065c0e1501980d23c5404490179dfa1a5a80ac57b0ad2087428050138d9a1aba808c05f093519367218e5d0c99393e7488e4f0595403e03a80cb01253a6e74d8630a01b04647ff80dd0d321aac084500b80720192788c37d099a02ec7885009814a0c2a803c73b0c313e0625d8f80a00b14dc74850039e1e13d2800c5b905953ffe0368f149ffb02ec0588c1298b300b4018802f18b13fee1be8b8a9ff304d41594ff180c23fc27fbc12f057d3fd6212846e9fe7174c2ef846e9fe3017c15f4fef83fe09427f6c19703513fae74486369fd33a2431a4fe78d421aa27f2c1df1da13f8e2f286349f8f15cc7e346918d221a927f0c05f05050e861c383a0890f3b4424348f78b2a23da7efc5ff0c9d3f7609f82e2890f1cac2434fdb8aea18da7ecc2ef1fa13f5e2db8541094526be4dd83eb135d3f562ae82e49fa717ec2f04fd18bda18d27e7c6010ee93f3610285689f9710642524fc98b360c143324fc7867e13e27e2c1bb05653f0e1468db31ce53f060f782829f7f0b6c2f04f5b8bf23d6a7dec6311d12193a7d5c6610cc6174c7d54fbb80e200a239bc1410e6d3ee60dd85009f6f0a3416f47478e8e193a170c21305c1394e2fb8e529f6b17043c34fb38d061a627d8c06309393ebe2b3823a9f5b07ac0e64fab8aba0b727d4c447088a17dc1a74fa7883a111a7d2c139057d3e8e1a284429f430bbc31b4f9f80be10527cec28d055d3e6e11785689f331a843404f9783763e562bd85069f27017c24e4f918af20d427c7c53b0c613e3610482dc9f170a342f04eed8c5e19ca200ceed08013e062ff8f809f1319dc3184f878ae217ac3184f85841239ca7c1c1b1046d1d0e20c877e89a31d0c2684f818bca3df672584a30a7615043188e890c951dfe2f6877f1c96128c3cc8f7c8e371bec38d47438e8a1d0c33b8e430c6214dc3254f7f9c86128c7bec5410c953dee74486329ef30cc41b34f77883a110a7bac2e705b93dce75484a29ee30d0438280529edf1dc430b87798e3a1de27b6c6770ef53dae0f882be9ed304f424d4f67827a1272297c1f90a5d3d962f385150c313d8e0fc8532841b09c4139820d03953d8610782dc9ebf350c6d44f5d8a2a3b5e2b98ed69eb706ec1564f599cf618ca3bfcea90cee1dfa7abc1091eab1a9c33f4ecd880e0e3c2bc8ecc9ea7101c1c783dc9ea30e1c3a44f4f8b361e223a9c59b0cc51c8e27a842f0e461d4a7a6c5750c613d2e2bc85f7069613fa7a4ce7b0c693ce60ff8f389e7715d47728e7b0c613ce617686331e6f3b741674f1b8e2a1cd2789c5990f113c2623e8e349df315f431e4ee588360e1c2514ee38712128a76dc5e908fe185a76bc33f09e9399e23e86169c9b07dc2994e458b3219721efc55b07bd28ae198836a8f2f11ec30b478b870e39123a8c02b0ea11ba631086e88f0b0a0479c478380363c2239bc6270e6d1dfe3108ee48efb00cc73347778c4239323b8c6091dad1be625e86f88edb13a479d476b807e28aa3b1c4e91e251d560fa8ef88e9f188c78d474d805e3b8a3a4c6251db51136017844c859f189c16744f589ce13d207bc02d01ed142e274850a835b00bc0d641a9805e06a21a1c03106850d060188340811700ac04540878056021a044c02b01110236015808c821300fc084410d807e0432085c03f0215041e01f810681f700b407d4097807a025a04dc03d0135070e02081c2838301040e040fd805a03f20d7c02f035d03e601680f886bf010c1af436180860d821aec04306b90d8e02183628c9f188c327450d89d214323a0c78b0e9917063cb85c08e3b1e5c3aa47038ec61c0a36ac7630da91b2e3b186ca8d231d8c348469b8ec61a6a386c7630e391c2e3b1870c8e031ddc38046d38eee1b4a355c7770d551a8e3bb86a28df71ddc38546b98df61ae2391c7490e451ade3a486b68a971db42a5473f8eda1daa39dc77f0ef91c863bf87208e5b1dfc3a746f18de21d02382c6f10e091c7e378872c8e231bc438f46ff8de21c4236bc73f0dad1b3639f86cc8dc31e1437f46898f061a22009c78300251b7e3c1873a8da31e0c36845c18ee21702145c6e105151a2636f828a80a71a2402946878d0e014a340c68100a519fe33f80528597189c16542d38c4e0b4a166c62705990b4631382d08c63188431846378c4218da329c6230ca5129e31284a68957189425544a38c4a128a252c625094912a631284a889ef139c27b44f989ce13e275bc04b1e6d1e2631587889d1f01247474e418c52390275ac4eb1d6d0ad602582b49d1b16747464e9f8b263a7a739c62d1ce5072602481c88397) (ReplayFast.packedGroup 6 0x12f43bf506d85e619027e9c41d1fa541ae20d9066a0d30c5430d4f7d8c0e3df23b8c4e90ee1419e3188e7b1dc541963398f129a3f18c47b686169a1b341468f83131a19418e1ab83e907b93dbe2c484e90a323dba830c71d0f0d417e3c7873f0b4d1b9630386e4a0bb148430b4e518bee394282dc7570eb219dc3cd8633061a3a4271ace350c2d416630b87790a15415e2cc83dca0ab1864829c73b0ed113960c7849109c9412630a842ea0833ac43c88636a04739ec2524d438b0e17fc2908d431d213b4e2038ed29ca7160472950078ba60ab27f0cd9d0f393f0e15484449f7315b47d04f69837615ec11b47418e821d9a7a0d0070f3513d629084f49c6b1d043bd4da19c863a426cec73f0b5136662848e3c9aef0d2c2254d7385d618da6aac57b1f7135463168fc29a873a5c2d34d3b8bda18c269ac0e511d103b608980eb81da03ac2f04d2d871e16743e54cf786ba2fb637f869c979f206433f4adb885a0ee606b80fa87670ee42a983b28d8702ec36183fe91d304cc08148df8af6140240cc6a7020d1c1603185328d2f00ac05b867e88f302cc015803f01ae1a0435083fd82ae03e21fdc0d9029603e21f2c6ff0d610f7e1ef83e483570bfc17d89268133026471d418b86821c14349418991a614ca04cc189013235020c4c1ab0132062426584c907fa0c7c0c382790c5613140c58413082a0fec2cc8e45071e173c3e543fd898a350c7b48e2087f722ac256881883171314030805f09360afc8208d12831306241dd81ab098a0db40c5841301a203146cc83c71849062e0c483f1077602640d584c51a6a367470a8187031613241e38c3501861a5c053828307fa019c0e881f703de07a45fe80871c5a35446b983fb0d1d062604c81ab098a06241cd83f71b0211e469a8d9d0992388446bc8d1093511e6262847911ab034420a4479898a342c6ce84c9082a40446d04189813206ac262818908f2132c2648d8107fb0ff424d806300be0a0c6d343fd9b4238845ca83fc88f3131468580c908f234d42638d3b1b020a0c469c063093511e659783fd819218ac81e82190b320e9420a4189813206ac26281890152062c1fe8d0b179e34d40558c1b0d2e0a0c81e806303ee07a40fa83d50936351467f8d131a5a235469d41898132369c0c48479179e408c60d48d180c63f823e4c107001e070223cc189030e301480c8c3a8313026431584c501861a5c14181f503122f8c5e78adb0636132c5f68bfd0452085c81e83d10b3215a20c4c0c30d2e0a0c0f481ef03ee074404c8189030e351467b8cff07f61a3c045806700d6029c661859902e6198a0c4c0c30d2e0a0c0f481ef03ee074404c808d0d1e06246a28cf719fe0fee36486d3032e41220c4c0c3035613140c484cb09920fec23c46978b36097433144799c9a104c1b68e211c5a385424d804306ea04f46e081e50ea10fee01580c30b32198c12e8e610506018c0e881f703de023424d8d550d1e35dc71b81970d9201040d685230d0509ee09c81928133360423c83fb0d2e06ac46880610152033406380c10a661f24474827904f616947108bfd186a00ac03480991f4a370204cc03d0702185409488ef0cfe12cc04c48d188f20fec34b81ab098a2344469819291ab114430a850914d9234e03181390a660a0c47487c90b4a09e47108e151b82114430a88ee91a30db41b58599066a3d0223cc1ab098a23621fdc1ab098a23641fd8697035636047158e3507ee131482387c904f2234c23e88d087f71a5c0d584c507f6090413c88d90f92131482343fb8d2e06ac26288df092a360482b83fb1c5638d41f888d708f2235246fc4c520ae3604823858107f636a4715905307e214b446b88df0bee0d2c283847d036e38d482a8f2ea0af16641c78f40a0ab131406088d90a661f2482983fb1e57166479550458b8617442234f4187c605b43314d818b360c2433148e99c5a131c71b48e78a9a156c1da47c99b5236842638d9c8d2f06ac34b85991c8a198c2e185d106121f223e5c5811f991f2647482790f92131446c8e35115612b445647c9819e13148228477019e22ac23e84790f961f2447380650266111a474c0cf098a236482381931b5236840b580630272328c2998f4108a625aa46cc13b093520562898a6c8d2f033c262841287f70fec25684b311b10fee47484af11ad06ae2628f13035640fc1fd82791e9e3c4c34b8e2b114e12bc456469787f609e47a78f1307e2229a0d5c3fb04fa09ec13c8f4f0d2e20546a08189030e350c0f581f903e236040d590539c56206e2d28e3e835701042658e2d1aa2065c40d802f0a36144c0d550518da2070240ac69707f620542998e68902b1a5c1fd82791e9e3c4c0c38d4320a22054715505189961324710904f827a0afa40ac3f11029350e18f8dc10996350a34bc3fb04fa09e478984c5081a0e6c34b8413018a032c60d8bcf0d1701a4045868b209b3c1404b469787f60c7c18e8187098a3c4c206827d04f209dc3c4855d0a9a1a5c20950418992371234bc0cb20821a5c0348be317da0a8411c5041818a30ea34bc0cb0736025c34b8efd011a30121fdcf13089e13141fd840d207a0e6c6d490411b42104c05480cf018a032c6858c2517ba06240c3806901121a3c34586ab1e0a3c541e38d9908c6042c65143fb9e9e369c1fd84c5208e3502825c1ef0479))) (q (q (ReplayFast.packedGroup 6 0x438a1fec11f07f94066055901895b7047456d4f658c023d928c1c1312305443e09d910ea05304dc81444fb83e613ea7f6c1d31fd913d62b584f494d3053453447718b1e1dc27fec0bd1ff91db6302876c8ed7045c3b547638c0a1d8a8cdc1332049439e06190e6a33300f461d50bf817e42fa8cbc5f91f2d46562be8e40a327167405282749c8f13a47238eb8a2bb0a448ae51918f960e9c11c518f8c8a19c28c6c6ef0f2618d28c5ce5d0595462617b8640a30f12f425351858a76129a329ce590ca5393e29b853d1c9d3b9e0fa8ee6a3071194089518186fa02f433f517f8afa190a21cc439088217828bec45522f703740845179804a044a8bbc03f023a1a0a876c1d909e643b27a2c0c3014e439c7a2409b878a026a8bac1f511a20afa8b9c4c7078a0ffa003c0310e021a0c0038340a2e315742b383e6a2df033c0c9516d8276135c24e516b8a9a157411b5169819e3cba8b3c137093945960fb8ee0a2c7020403f8568a2c3033c20a515f81020e6289cc0cb227145761478028a2b707dc29a515981a210420d0c1a12055455e2ba8387073d3bde0968ef69f1718b47c551558b360c2432f5153851e0a4475f515184f216a2897c5fb088509ce7ff80dd225d09ae139855d04d5453e2c58250a29b16642cd88dca29713a42c2875ca12715dc84945558aaa190a8a4c58107613e467c883b489f31e3c34a84f8a05f13b427583509edf182423d8f6e81f3035c07c502d822e40b2395ced10e56122259dc2bd1676041a078c0f1205d45160349144a28f14b4728c5791ca1425e0319096a28b02ac04441ad843a15a2008c0110359450e1e09120a283065c0e0513f80620ddc768513d80da44125e7c02b017604645e740e781ce022289dc0cb003e44e61d58092979f00fc5e751379da21b040c65133a26603da89ac13b093908fe22790b4846b08d42aa823ea267206434f513187ca0d82897ce55020d1ac61b086ff0d620422896c13b21f94206840818ca257031c049512986620d32893c0b7073a0222892c06b0111448e30590f6a2430dc41ae4f0182323c04084511f83f2019259dc6e30d5d03e608b80f9167544762a983e6a23701a40558f14a23303a4089511780e2445a361c377073a055c42386c30972211288bc0bf012544560f98e6aa227038408951118b32198a887c4d709351df6039877c980f010c6034017802e00740324015802a006c032510d81ca040a885c37107820ffa884c333069d0fee08f83fa80ef03c40a4407580ea01dc2b45107878a3c52882c3c31e29440e1238096a1a300b4868502981c640a2880c069073a022a87fc41d08e943f601980c700c943ee1e883d70ad143e626a84148e130dbc196835d06821b8438450f78b32199287ac5e50c6540e617b9038a137166484d866284c30f641ed856884af095c13085689e0706347818484a1e7065c36681a8a1e31b5c0e14fe5805e047401f83811fc943be0e990ed832e06b2875c1f903e2140207ccfe701f143a602f8498a1cf01ec12b80a6a1cb063473a80f8a1c7096c0e48021014d438601883791da1437e0368096a1bb08dc11e80c90125436e22a8b06a1b301e4750500d815a403286bc04500aa09d414150d5815a2b82523c519148d434e1ce80b701193c5e08b8b3b81ae041a508c51314212c2e5858f1716752bc6093811f15e1434676886a501f1433e01b8033047929be2b085dd0b8e08ec84c82ae94d302cc0358086902b13ac537881514d1433609580e10205432e289899c9ff30c243324ef38266031c0c94b339ff20afa585c1df03b22cca576c1971de52ba65768159029e2ba2576caed02962c2a864c57f0b8e0bdc3214acf816602ec5674a3f909a14544254a3b947628fa863c0c304ba0a0a862c01b00aa024a861c897162943060fa82bea17f01c40534b3d967a2d5c0ea8b46967b078c0ec8b3ca17b1ab40844d43848e2b9a536cb87149f16945a84a4b89d62994536852114d527ee2b58d42912f13ac44b49f99496144c52749f793f627e428a89f6a15704247858484a11b11448464897a156225c85dc5190a42223a85cc72b09152a4e0a680b300d6021c073c0e7031910061e084008a5f13ac2974a9195222a3c2908a929523145428c8a90a16f007c0494b1f89e62c7a85ac119021128f6021803f15f928ee2758a3d0a2a28ea859c5cf0bb611ba5cacb8f0c2a2d725b1cba3172a18545b1489789d6225c28a8890a16313ac29650af970e13345c747238a9212a22b9c573067e1c8a84cc035213142b65bc8b3909e62e6a855c4eb2153224c44d85131131429e275852d1735429606583ab0829428e569815715e5428617e891a96c32d8418f8b56a13f2c9c84ecb5d063e2d425c8c0cb081d11e608f81d908f1288e3228a1d14452c165c08b9108aa2c1284dc17307cd426607180731d41425e0308192a12b0e2425350938be2190a848c5870bfe3a426aac5f91aa9423e25d84b11391271e4e384b513a51a163428484a11b0df426383c106ba1c6c1ff508b8a9a155413850898af613fa813c131204d421e0988463093142160f68530a1070cc41a8446788ce11a42f050818d7a1a8407b507f83d6072a83ec0e120f704ac08950798be63be283bc29304220b7283ac50703e613fa839c581047913d62f384f4a0e3011c022817ea0df0334797477f8832) (ReplayFast.packedGroup 6 0x18848d7910304f214a430a86110b5610bc21885c10686036c370870305161c640cf83ff0162093a261c5ed0736186c2b686310f1a1cec3c7873f23a6130c3078e9b0b4e187c240c27d09021b7a307c521118d130e2f6856d0c621e3439d91d30c361c843c7873f0dba1e1c31091af220609e4294852b0b56130c4f2873d0b821c043078343085d279636f84c301621cf412786d3033e070a193c327027e47d237ec62109d2161428c86010a1a1c5c88185c1033e0ae406f81c10daa0a2a193c8bd0b020e6c13685ed0ada18c43c38ec50f1a1c843c7873f0832131425484a5070615042a2838b07120c9c30d86fd220609e430a85ab085e0fa419e83b08dfb45344598e8b19e9186e2b686310f1a1cec3c7873f0eb61464300850b1d36169c30b827d21190c9e1cd85ed0ada18c43c9867b0f1a1cec390878f0e7e1e1c31091d30e2e0c9c2fe8fc9116646bc88185290c1e10bc1a192250df90c9e38b91d304120e6c30d86190b8212042908285118e09e42d5832701761b7a193c32706520be47ba47178a32180430c46df87fe130c36f8716918f45343158a07118e1f2c27589e4940f45345038e951d17173c7e44a07a29a3a2c47f48bd84da22f409f85ed0ada18c43c78695140e47d44888429243218ac48e88a309d648248cb857b0b3608148ef48bd8bda15b431887871d8a47a448882f11d8e22f2906c519123d22f645e813f23ea228c503c13f23ea17b42b686310f1e1cfc8d791030a2214646aa89e4917b17b42b686310f0e3b143c7873f085247a450388bd235e440c90e89ac940f1e3c31582092382196490688a50e7e46bc88186db8a32281a1c6c14105d20bec0ff858b244e488437686db0dea1d9c758824d1fde0c8419284a9094a075c05681830a760e342d585a9220e1e061bf8fb28b4313a43c0439f867e17bc27383870ade1a54389854b1dae16841cf522b8282489a914c3151a0d489e17d81ff059d489636f84c2a447163c3ae47978bd21e5a910cea90dce487e2548549059d474e2f491d2a37f16248df5219867e13d290ac0730291480e0a091e89a370c6418f8d1a8f2f180c3cb51ff81763c028fbc0f10291476e0318534a37f0fb42d3519183d609aa843c0a523dd09b613690390cd53dbe86681789be7054421947818c121dd2136d1db0cce48644d186670c5610a48fb859b040a0c24332860b1be6267c2f4878113323dbc4c8858504da252c18980a523de480c49b4df39aaa39348c847818a5a2644290842912da3dbc23d894b1be6029426a84d902fa421c1ef426d8b0a14842b58f65237e1e040de873f04d947de33391f7106a05044bd51f78cce48544cf921b0bd247dc45c81ff059e1bac37686dd1d62453c04a91ff12f548762888d54a3ff10648ff84a9126e0e2490b894aa3470a3c8d1521b85f622e290ac66705d220d28ffc4190b1607fc313856f23d247fc2da85bd242948663338924a42f16648f752158c4e1ccc39c87750dde151c169521382461caa908c419071212a28ffc38723fd468e10391a2a41f154c2b3823ca3df0e3c8f75191840a48342c0820509d6465c0dd9190a41b13ac2bd919723be4822905c3e30706152a904c34d232d28362b7856b1419481e2039205871e0ed27e2c5f91f89480e19f8740a403165c79083c504a147fe74091e8a3fb31bc5f481571a31476e8ed91fb860e47028fcc15d1a310cce1998398a3ef267c13c88b8826b04d481251f584120a3417882e2a3e70e2425547318b121cc28f8c5190b5147be20383e2954f2adc5538515155d47b62908ab2a3d73184664815117b50ebe1d383af0ad1476e8ed866aa3d310648f351e5999e343c0a68bdea3b715fc17a85f522fe46c4104828d05c643740da842923ca40948ed51e7870e12a28f2c05f11a2408411d51e380ea024a86ed0dd00e608f23a0c56b0a4213d43a085a8a3c30e3c76751df866615a28eec54d0ab60ec28edc2bf055d47662be8ed28aab155417151d78b1616a28eac333069946c618191b08a0b140428283310af20d328e9c60308f6186a8e8cd0718c2052c6644c6798ce333c0a88bdea39f1c743b251cd8a322a928e5c08100e60ed28e4c4190951471e023804502f9471689484fe86730ce421344ffa0ea14cc27f51c385f247061788f84a37f18042c285190a1a1de430c51bd8af608847268500a3770afc15851b980c607ac08182b09edf267c4d1899912da17a47b751b7814a05ea767c59d1d9d46d6107830305c93dce372841b09763dcc3cc50078b86401a7c1c2071f0546ce48a82fd12bd46c61078e729fc309e47f051af8a42440a8d6c5ff12b546ae2b885eb09ed440e2c59102a35316041db51a7806e017401a805b057e0aaa8d2cb330559468e0d881a4a3433f842ff83190a423d067a09090a317179c2f58a549fc3161c2b590910a423f82520c9c310da050452051738f0e150c8c54ed584f23b5282ad0550b513dee7bd8e90948f14845234e478c46391a879c1dd21e5439608f90e49677046c59d50d780b2435a537c54f14dd405627590149e23049c7884db38c5a36ca79fc04b1e7d45461be9172a20715b48a84f0181ba3c025e7c0dd179d423e0369102938f423c4e3517d823a45f277bc0471ded44f6058913ca33f02d4045510581624412883c0b1220d44060589100a33b046454950e38186)) (q (ReplayFast.packedGroup 6 0x157411d4fdda00a18c27c7c3470675143e2c6850e9ecb3aa433b8f8f23913cde79b8634951f14845474f3985da18d2752c56b0a952e760f490e29407182c2f0429b853617823c5c6730cc118fe17f88ae8c470bfc90442898c7e188c322828905e648ba31fc28905e21e2c9188f650c4619143368b9d0bfe0a242f48209238247d431f82f9027e3d3450187991d2216548d888fa8f17188c322866d051229ec82482ef10f1188e31182f10511188e31185f5240518fe20c86250f1a1e1c3ba8ec5050a3f748f446238c46470c1444623a4620a242f489710c462a7c2ba86310f0e47d4762813f23d1188e1448f39060e37ea1c6cea50f150a2648d838d0c7e188a143c0a504d5004e144828700261b140d4463f85ee17d48c7863e8c470e3417e85e9246225c431182e7130e15d475d89808c4717a47b285ff0c8a19b417e8b9d0c46378c175923321222a62919c4190f361e643ba82c5140548c67b2892ca45f19c490ec57f0c810e3690e82f7071948761c685f5071a480e79c863e871b3d942f4921d05ce0e345028a7d13c62a7c31a87871d8a480c446438d871a246a90ecfcd243948b60fa8fa4a4530bbc17489e0a44b320c719842d1c1948763398de2a103031c13d4f659eca420490e857d20d948764158f65210219b48288986a0db19c48364f65a44a3d9448d90810cda2e7c5d085ff05fa48741858d2d12e2261c3bf8940a44b42044c4522389761d0a90ec66d1bf548262ca8e90a403161c2b68f7a9b4336843c351f785de18d27b2d0810ce215f48c4476d8a2a3d943bc876c91870bfc46151f182fa05e403c80a69fd3165417f82ef1fd23a428f0c0690156022a8efc46f08da108c1b451db9a82372c18f8da6a3af42fc0bb51d385f623f28a6c4e90712488a899c519211b09e474d5081a102191479c838d130e15f4836891aa10f35046418157180942063228f39071a246c415905185de41261788de2871b191479c8983105625c420c8d8107193fe63058fcf860e19827e6c98705d6246a501c4191d5219dc8f484a91f1e280a7e4c0d7022e44ca3edc30921ed0e363ed87dd115e09e41c64f89a2c647da7c2cff104f53dd61838f849e73036c790d0390ce53c1e8298df29d17476c24e4e758afe43247e64df384f2475a503c60b0f01141e2bb850693cb09e42c585aa918f00e401b8506917b182c23547a9895e3c823c0c59b1ff112060a584808e7b13a42c783890a951c6676b833f20911c0e2748fce8e031e1c76291e908321e34390878f0e2637cc1d046d586a20eda359ce5d0a8d18be1c0872a8b43101c26f45478a8e16f41654431860a36121a1c4f306850b1e0a88bca84db101c8f04253851a46d206dc26d0c5e036c3354143808200f412940db84da036c0a18431133a0bec17585ed0c4218d43c687871d8a25dc20c88b5132a166c27486010eea0b1c8f492111266421c4a3443192ee17b417586350f0e1bf441844178b2e152a0a1c26d01b60bac0a1843105f617b42b686330f0e1e3417c8ec50bda188445b89970b361994305896b082e16841638979242247a44a490871269184e7ff81250f0110c62f682eb0ada18cc3c388330dfa25e20a1c26d01b610c40a1461182824842218c5ed0ada0bac319878f0e7e1e3439d842b05f60be42f682eb0ada18cc3c6873b0e4222cc2cd86650b86174c3058967082e11ec8e9879708620adc29080f5056206ec4c5442b8b0a18420cfc617085613d20a1c26d01b617b4175856d0c661e3439d87870d66050c36a86fd115a166c332860b0c25050e2f682eb0ada18cc3c7873f0eb61e343d587a9028620bc4148419033d1ace18485ed05d615b431987870d661b5445686fd9cba3b1420c8141243d1b562f682eb0ada18cc3c9867b0f0e39743c687210f1e1cfc79c81ff04f2440c1658325064218542df814b08611ace0a188128c23146438b83130b51050e2f682eb0ada18cc3c38e5d0f1e1cfc36e861105d607fc13c858b244e3fbc881824d059601b42958519050e0a240a181c30daa1aca36fc56704710aee0e086d50d59067e39d856d0c4213a42c285190c021c5c28687750c2e3a6c2d382b90576067c82891808c3716148f8461392ea258428c87968c2317b4175856d0c661e343908419049e1e1c7628e5d0f2619ec3c7873f0dba18442c481ff04f248042d5461185d609e42c592271fde440c1928321007a02b47ff85290a560aec7d940db81b647ec49040db81b647ec4914305a452364206dc26d01b6184c48c82b7060914362c285190c021432182c3050f1e1842182c73f23820c1445691af051a0bc47ad89728c27036c13685ed0c221e3439d871712e918462b690f505de20a2307c57b0a0517067c4877a8a8b15b469d45419e2a130e783818c81cf01ac059814d01cd0c9e189831f1a41036e45e832701b5120606c811f21010a2e73a818c849f00b4018843281b709b42f6856d0c621e3439d84190f0e1e3c3ad873f098a036c37e891e81b70e6c2f6856d0c621e1c762878d0e421e3c39f8419095212942a483830a8215141c583890986036c30186110c263a6c2d3842f04fa0ddc36f40db88320e6c2f6856d0c621e1c76284a90a9215042a2838b0712036c252861b07061e3439d878f0e7e183c3cb8e9b0b4e120430b40db8bda15b4318878d0e421e3c39f86dd0f0e) (ReplayFast.packedGroup 6 0x193c2a1900093ab159c1ec827491f309dc138489b83fe105a219c419067e10ca0ccc19912f11e562968e3e8333267447c81990f2a12c44c24795913623e451985c10bf63e1c3c38e43235a1e5244dc8f914661d0c2e2c605132d066647c85f50bf627540cc8a55156e161c44d8a750c0e12ec372838d0f3a286439f8ab30b8215ac2fa85c70b8a3b54696890e913717042fa8199156e15ac47c85fb14aa191433589d51136284c50c8ab30c0a09b44878df31d2e188a509c4190b8217e42fd85e30b92170c19f857308ee11ac29690831c1d226e2898ab2833323e426285c10bc615c45248f8714a229e444d81991269226e509833f0e02226a53cc9d511f2171c2e28a7905fe34b445b4a798b8215c42f18ebd132d29463039222949317ec4ad42d38602494474886510b72128416949d591f217044ea8a338bea268a4eac5711d5a2522367c5870ca111ce3bf8e4484a307fc17582791e4611cc12841998f1a1c843c786950832188419f839f1f8e3b5c219842f03321494291812303521b3c24449b99dae3c3c319495584f2162c310856b09ce0bac17d81ff1e461e3c3c387930dba1cfc2a58e5d0cf63a1c7f789e51be6489c190832503b202c41df85231ffe04947d948f9934a17ec47c895501b6256a4d6c62109ce105c3c78f8692ab17042fa85c322aa3f3c32e8583133a268c45b89970ad63b543b386771e460bac49148f98b8217d42fd85e30b8619cc4aa8e4511f228cc5288ab7152e12bc20c857120cd23e62e191550b8217d42f18099153a23e42c582791d36144c54a49558ce62a1404c8a788b8317e42e0898e8cbf39ec8fb45c18bf617e432f89548a7317d4339438ba3d239ec93541bf8b22180427484190c4215b428c8a4d1a3e18c474d85c1008206fc241878f0f1a090c3ad873f082e152c390873b0a16169c1c5824f224248d2162c6010a723ae416287988eff036c339465f8cbe17e4524898b0b22178c899898c8cbf17e445889ad0efe17e44c9877f154a0a242e1859b01b6197a4d6c5f90efe0c244c9477fa4fa1dfc17c8a490bf2178c181882d135a247c79c82ed0f0e390c37e89b8935b4a1c75c477fa4fa292455282890bf2178c2e5877f135a29fc4ea8f6105ce18d43c38e43137129fe52485f9135a26e43cc86771e7221ea4dcceb914fd26b62ff8a490bf2178c29c89ad058a1e6475c898a935b17fc5248743097a17e42f185cb25163ae475e87990aea3d9409f91b5135a09b44dc528b8bf2262a3bfc5ff149217e4945877f12e54a2e94585f912854a2e93e8aa5051217e494591c105fa2752945ca490bf2178c2e5928b041e3d8417282e7027e18d43c38ec523d209b4497528b8bf20bf448e527d8bf222c2552d28b154a18042fc8993149249f42fc8972954b29242fc8aa50bfe49f453f528b8bf217d42e188b1098a0c243c54d1f8c0215b428c8d1e949b15b428690610c61143e1ab81bd0a1d1d3e2c984bd0c95194e25d86530e9d29262fa85f91321291e5248a510a2a29324fcca4713f14a2632280da955714642898aaa89a317b423f85ff09a14a1e74491f68e6309e439852858d2240b2941c3871ee53cee25c8f3aa50319dc7c3527f8712164c7b9527d89621d0a77cc27906492bb633b86368f93199c77c45c18bd215b42e087968da7074c57646ab8d561b4c3e4527b80d2025a93cc0c3050549de01c804501863b9a933c2f524cd490e09180d9248549d635280faa4e7036c1445271883612e47715095a3563c3c7c34fc3828212bc84a4e519ca20d2c7e1526f81ae4342788c3870a950c8e7888322a09313ac824514d8c4a453279cc5ed1e710d0e1bd8342a3f3055c8fc4fe185fe3f828a8c0b122a1026e058809aa11f02bc8474fc78bde3f1a287c6050a1d49b63058660a4d717b47a64ed78bde3b5a506c56d1419462e2f7918aa4d3136483746c389961b0a933c57f1c81499628a8aa89e5347c4061817c9db73ca469e48c79db63e1a2bbc577118d3b6e28a8edaa4c7029472f50538a4241748298f6d8b120fc42d34edb9eda3b6a930cec50f51497e0ff82ca8e6315bc39848a185d20bac450525d86620d3a92dc5f7211149661f885aaa1570474855525787e60f22080c5fb0202111a92ac34f0895494e2ad83b6a4a3189c2ca81ff0a951b3e38f86cea0bb179c82e47738c521dca927c39707c504060808064a49b0cf4225524b891a13728c4c57f231109be2ce826ea49311f4267524786ae1d8a922c48d09c1490e7cc80faa48314643b8426f814a09ba91fc14123cd48f623f8288a47708141375239a46e04f427052378932138210ac215044a15a291ac5a90b4e460430b43478af23a9c1a380289ceb43342374347868e0ec2162c6771eca0b1431a419f8e7617a4273819e9b43393c7bd4539883214e23b9c59d1ce9067e0cf87748a7f3a247c345398ee614e429f8da10c6148ce087849ca463104c4734e6d83ea39b27dac4e71f6a3e1a904c3650675448638391208e4704bc089438583fe0e12169c72305a5067e2f48521033d38d62908e3509e93d762f48f5c9fbb07b40e647738c421dcc3ba87990f1a3f72901c5190a15463e2ff8794a257165472cc74f1cb21b926a8c5f505e63542871d163029141262968ba28ebb01cc8954597814a1674767856704e10e162cb83850eb9105e1c48416a00b)))) (q (q (ReplayFast.packedGroup 6 0x15c47598f228b7718e416845b58b7616bc2da85bd0dd114c627585308a1f498c28791928e8715b431942939d621e7c39c86ef05fa284a108c29304220b92396c0df05660abc38cc1f11f4919262cc86488e070d2422546f78ce241e2324c6730cc519062c78e848bf3106c25d8f7c8beb0e248c345c18ce2190209ac2f123ea0a347e28f5b1ca604d229cc073005113462df85b70b620bac17e8e4f1b4245cc319448382f201e40be4473914220fc17789f2871b287451342c981be017401b803500b646ea0f3c1e72371093e37b8324833f3b7492f419985da1bf206fc5c1033213440cf80df071a0b2206fc5c30bea066412780df09a2120c1448473033e17042fc80db133e14843ca897b0972252a241c4c50332067c30184d108f6037c2e085f50bc6170c3398e4522aa120c2b5852120a6417478388e089072abc27b8a348593180c23d879720ba14544ca419f8b82066426882c909061c0c1448a330f1e1cfc0cf91af13291286183878a8907037c24182c909a2093c0cc85c10bea178c2e184a10c921c0c2b8877f05a63c4c2c185390a423a6a381c6490906037c25082c909a2093c0cc85c10bea267c2b585210b1616a43bf87671e2624944a58ea912f6184441a4649859217d43248279133d1926250848301be0b24268824f0b8217d42b8877f04f23c4c29cc921128e19244bb448392d217040cc874b0592162c24142c98a720b244b480df1e9e22d229cc4d1049e036c29c42c98592134406f824f0bea1dfc4b68f4f11710b2606f84d1059217d4127877f12c23d3c45642c989a2093c2fa877f0b8213447c387871d8a1e3420c8621033215ac06f85e30b8639143c08fcf114e22cc4519211229a0b2438146d3832e407c7f6468980821b4a324c1ff135917ee339809889a312842fd891514fe037c0cc85c10bf6170c3c0857105d643d4268895889ef180c1ad858f0a7d1346290878f0e7e440c45444a1a3f6037a241c5210bc6423206fc0df0bf6093c4af438b8c06399a1c2cde91b9e0c6c6a241bf8c4e0e120cfc601118d037e12789a1094217041c685c1094229542e084a11f0e178c2e0838b094215c439684f7033213d40188621049e1e3c3c38ec50e32067c30c819b09a219242e0819909421d0c2b886210716093c27385e30fe224e44be80df129a09b44cd81bf1175037e30b84830e7e16241c49211246a152c06f82c90d111c66300899a8c93128412781990bc648f468f899a84a3162c4aa803d04a112862fa824f134d0e36940877a871706642e08521049e2682191c0db1c890b4e06d865c858b39f4767424f849e2754250424f894217041c58649071a12f47c38787049e0bac17e86fd1045093e0cc86490b820b4c2f1838d09620a2425e826d05fa10647c3878d0e42093c3c9867b0f0e390c3c787130d2a15c484882c50fc224c4175833f1372455c38c842f0a4e0c8a169c5c109ce15c432484191f0e1e3c3c38ec51c86397416985e311660bac17e8eba85a71654169457385d60bf47bd44a1871a17d446684bb094225b229fc51520b112860cc8649071a23342588289097a10641c585ff0b8217d42f1894b0a7e24dc13688b90b2a07fc180899f13323a442b591a11c8e1e6425092208a7f17d432484190ae626621c5c53f071623362fa897a8a7f14fc1c585f513311d2e2fa896c8a7f14fc1c5874b071a12ec2fa88cd0f3623c2466c38d097a192420c85f5129615cc0cc8649071a12c414485f5126e09b445c45738b82066428a86490bc617242e185728e970664324838d09620a2425d84bd083217042fa85e30b92170c46689bf139e09b44d9891f0a2a15ce7ae85730e9611dc38e924708d50e2e0cc853f0c920e342e085e30b96205c4ea84b1097a0a245428a95236a04fc1c5893304da251a54bc93d04da24a254ac1990b82178c40b88b4950b06642e085e3102e24824eac5e30b8206644bb88178ae214847c387638b0e17fc3c7878d0f0e1cfc39d8e430b52186418990908e874864787926a8a7f06642ff85c10a7e2a12324c1990bfe17042fd8a7f0c921d0c177853f102d1d0e32485c114fe06642ff85fb1e461e1c7218623115114fe29f86228c9329fc0cc838d0b8217ec2f18743152a192417c85710bfe1d8c1f489590a42169c3b487670e7619dc30c830d1e451d8e2ce80a50ae217fc76783df06ae27540de89570a2a1d8c82d876c952b170453f85710bf6178c54a82eb1d76255a54ac5c114fe15c42f1879b1d7a247a3cdc30323811d0e1c685fb12a212f449d438d83321e6c2e0838d0a7e463a1c6c38d0bf62562268c52703ba46aa1c6c1990f3617042b885ff0bc62a54327838d051234ec3c6873b09a10e360cc85ff0f362a5432585950b261d0c1c6893f04da22b254ac5c10a7e1e6e2fa899914fe06642ff85c10bea178c2e485c30a2a3b643ce879b0eb61cec3b186170f2e0d5c23b846b12d92a160cc85f50b823f844cf4a7f8bea17ec4ae4a759d8a3dfa1c6ca750bea17ec4ae819914ea17fc2fa893712f60e342c6899894eb29d40cc85ff0bc617042b891c31f7929d62e0819914ea15c42ff85fb0bc629fc3a1891894eb17fc1758a7494ff17fc32291b31f7929e61b283dc94eb3c8c3c38e4305fa193a268c5ff08fe41a42684a558f1a3e1a524c2eb107928ce2b88d3a94333ae448f4a138ca2) (q (ReplayFast.packedGroup 6 0x2e1c5c78af11d0a13ac5cf8af3005a05645b5822d044e2ce45258a4f03be1a2415b8a5f14ce29ac395876d01b5014e833905f16f22dcc04d85570abe19d473390250a724264214804b1efa43141f0839b00a62b9c80b8fbd0ff1014e025853916023a14857848b0f42014c388871f080a2e145bd8aff08aa1212029c03b09d6149c28a851f0f46014a293c03b09d620343d2852700a51e8627585210a322032245c04b0a722c0474290af0f421c4438f848b170a2b8c5be83c307fd1e862af855700960f84024803b0a722c0474290af162a2cf402987a10f4e1e948298e4e962b14e458082231eb919d658a809b054619d4588814f16d519d682f90c3162a0a945bc8b7320be026c85788970ce92c1e0238f388ceb2de45b98e85013600e427784ed17262c1c093804701c219d4014807115cd2c565bc8b7320be3a1404d90af007213bc2768b671e022e2c44b804701c22c54014807115ce407c33a824104462d5c8158b469e03026c5bc8b7320be2c440a78b8717362dac1138a4a9717430c44b8b0781362de45838b8b1e02113c515506796f200e42ed806300ae017c080902e9ebb2e3c59c8f5d1605417e04d905d8302416e29881f903ee427a82cc0590a61415605c80b3158d39f673e8b7d07022e0a580c12702322c02829c5a515be0f0c5a54b3f8086010459f4b67824e04945ad4b5996ce0c6c5ac4b35805e00ac5614675807a026c5bc901f031a090435d86c11e0a3ffc1dd82b50cea3b440178b37227a2cd233ac1d10cea2c2a80fc4c321bd291605d90d49487291428a8a4297172c545c58b0723fe405e5c990db1705292e5ca8a4f1339026e5cf8b271496026a74bc4db0ce5292e2e7855702da199474b4815902a292c28c851514cd3fa62b0854f1fd208ea04dc09b15c9400606e90aa9fd313bc276804500e23fa27fdc3d505693fa601485db0bba05a40b280f295232a444c24fbd97160f0c5c14a23877612dc5114fb38aae157c1f14f81822e49ba582cb8f08aa2c0a04dcb2716f2026c5824de980ae064a582c55f09d6153c276834f076a033c58284d71e5d2c162ed902f0b8e111c2a7855f09d613b41a78fbd0769026e04a8b790aae157c5b9809b07c60ad204dc09b16f22dcc5828b971f022c7c5888de907362de4724c4eb09da0d3a6f4cfb316f62df46f48e4922a13ece5c3913d0d3a1c448a88b8e9f032de45cb8b73018e13ac2768f81069e0e6c5888b7f170e02c489e869d0e22442c2628f2e9f03171c2ed84eb09da111c1a9839b171e2c445bf8b8722a2392489e4de981623ffa582cb7307760ad45824b7389d613b46f4409b812a2de42ab855f1f662c9c7c0807322720f8c15a8b050b9e3e0429c85db16f2155c2af809500e644e41f182b508ea00e404d89b5972e2dfc22b8b028137155c2af809507c6173c3fc8af3172e2e1c581876b0d5a059c70d869b0cca2dcc4da809b1fc30c045564f8196f2157c2ed84eb0a9e13b42e3902f069e111c1da8b8189ae45a250dca1b14452c167c08b8907862e0257ecb051fc211442298afc9fc32df422b8b008a73011c07485389f672e5c5bc8b271f663ef678d8fbb89b62e7a7d9c55f012a155c1f182b51f022c7c2ed85cf056a11ac071803909d6153c2768b8f16fe11443fc8ea123960d3a7c0c3c5078e2dea7bfd017010d3df62e785db1ef7011c02584709ec301147dd4f5d9fca42e27a0c13709352a462758a909e7303847504a3f89d628fa78dc13322dd399e0228e669e1f13b41b5453989de13b401985389e0f07a412d86749dbb078c6034ed5a2ee1a6275ec04103b21a0275dc6ab0d313ace2ee85c704420aba756c1d703813a9628a90ca9d3316a474c8742955b2ab474bd0c90cd52ab6275852d15593a1e27781e90395399e01a84ef09da01e4071802895f32be4583850915f9393e7338b7a9747393c5904ab18cde2e7a556cba3155a13ac4ce926515613a16742838106fe2e12742cffb172539f61ba83731725399e5c585091681393e58c8509165913e62b885eb09f23e1a723c4ef20fd386e0a281471d412d265a48b4e9c2f07dc2984e0f8cee3c8a6f4c3ab069d3686276846306d52c7e21e902e962f2c7c58b4d9d82461a125a4caeb085a2d22527ca4f1735350e2768368955b2ab4290851315692ab627591cd155929b65368b9a9a7713647974d1f967213cc5bc43fd80120ff261bc0e921b12d1e6a18b46956f3e4c2094aaf8bca3fa2552c28913092a766a08e27099638ea54acda71bf60c5c6a04a8588363e0253fc5750bca146482f8f4c94ab35040ab814d190640946744a358a9a4472519ce23186e0f0c70b4a27880e0f7a509cc35078e38524f9c5e51a3d27567158e1b078630f24dcc599071e0f9a4d9ced9123d26b65fe8ce102a231ea4cdd0790939257e02b849a8ec717942b685870bfe1d8c4af830d061e41524afc7630bca15b42c385ff21223d043ce83191b391d8e2b685e50ec643d2127c279049e27924aac0372229233646684b5097629da466ca5f0962296a463c5811da515060ab80690a810f3e7388411079e15a2450c38f068a482241fc57f0c851fc61c492711e360f323f0c15717c91e5e3c38ec523cd1dee20d91f28e97195c07846418c121902374c39701460f9a273c4e71d491ace05b92128c73189c319878f0f0e1acc44d45bd89ce) (ReplayFast.packedGroup 6 0x1ac171847109ae2c9a238c0b700d62c8c26c8b8c85c7173c2ed846f15a63c3c171852f171e11c4581452f80a60cf4245c55f0a9e0eda238c4c5016a02ac035804d00a2014c2758fbb15ba2c6c5908e171e0e0cb422a8ba306c227fc5328707067e1c9c24242e39e1e2b4c05580b700d62c8c57f8b7b15c22e1422a85610bba05b40b282e5161a245c413814112c102863328a23155901ae0288053016602b40358471159e2ae470b8f0715b22b1423c8acd065a14240508abd05c62afc06e848b06c20f9485a448b88f22b3422b8ad685c7014c23c8acd065a399c55d8ad708ae44c43b540a1816611c40358acf1c2e2b640568ab91e0e2b1423c8acd0a120b8c0228c3701410b8e02984eb006e122c40540a188e202cc03580ad15723c1c5628acf1c2e2b6423c8acd0a1215842ee8abf01422b24171891f058614e2245c4f3158502862458035160e11c4059806b015a2ae47838ac5159e385c56c8479159a14240298221158613cc0ba85cf0aae15842ee84eb15960b9448f80a10cca3f8447f448b816611c403580ad15723c1c5628acf1c2e2b6423c8acd0a12014c275848b04422b0c279898a89172afc55d814b1e0e2b1470b8ad90ac2177456482e3091614bc29cc175159514be161891f0a12028c6a18acc89173c1c5628e1715b201140ba8acb05861ebc48f8ea10a1204447878acc88e301ac05d8471148a3c1c5a0848b04463fb459b448b817611c40358a45008a00cc0388ea101aa089c02686c50d961a94245881915fd122e0198539160e2ba407b8aee81370134028809a88e302b4572847108f30f546a1447180d6385c0358f0708e22d145cd850916fd11c6035822300a60cf485684eb1315026e04d810887f70cb41ae42bb8576041a04dc6ad0e160d72035c0b916a1014e5bc809b08e2014c82a8b7308f1014e03584c50136122c08f802d08e22de40298b1f030214bc85183fb0d5242c45cd909f027a391c24d8b45089e3af43b58375160636845bf452f96f22dcc035809b0cea2e1a1fdcb79205e10a4245809b0d420fec724839b07fa40b45698b110a722c0a035c09b0916047c016847116f2014c58f8e49073640bc214806b16e64154851852f0d221c7c35e86bf07fa2b1c76e8acc8e3f026c5bc8053163e01ac5b990a308e24154245811f03191a46297806b16f2392415a8407152114be275852d0a5e026c2388b608a5f14bc5cd43fd9dfa1a841fe808880d701ac238909d013501ae23890b108f22de40298e490136122c08f802d073640bc5c3869117360dfc548848d1456293c0358eee8d2311c427781d103962cf223cc471013602ec05c8b4c88e31c7c5bc8e49073640bc214809b09162b4c059847116fe11e43488b1088e32de438f8ad30a9e39242af83b508e20e6c15a8ffb07764064572447981362de438f8ad30166392470b8b9b0916047c016847107360dd423c8ae5228a1a3c77e8c071d7a07945a28e4716b911e65bc871f1c2e2e6c569848b205e10a404d8039008a3c1c61b8b4508f22c0a3a8c0b30d230fec34884048e3f089c38f472b81b2439238fc22316f2014c58f85c70bba0aca33ac4cb172d145e1b88ed089172de40298b1f15e511c65bc8053163e026c851822715e6026c0ac8b6a880b0534892406b9c8e2cfa029c06b0136061c03585db0b8e2de481784470852026c029802b016605340ad8b8f16222dac0938e6705462b945ae803d080a2e6c1c0861503ca3bc2202c09b00d6176c2e38b79205e111c0ad8b6b0546060470b909e80a7014c569406ba162101402984ef00d6018406881cb0a2d01ae04d8471024e13ac2768b79069e0e6c02984ef00d6415438f81cb03a22b4c24590b3145639f451e87508917026c02984eb09da2de41a784710b8e1c7c5698e65166a13bc0e581d1039e01ac82a81270736176c817844700722c1c03380a1011219d4245471f80d6014c28bcad3167a026c029905508e2049c27584ed16f20d3c1cd85db0b8e40bc223872b216628ac73e8b3f0ea101ae238805309d63a1c38f804700963df43df87bb0f6e2be480b84550a2e01ac566471f96f240bc02980390e3e2b4c035ce87013611c409384eb09da2de41a7839b0bb6171c8178447005602cc39590b3145639f459f86811dfa02248a2806b15ca399c588472b813602cc015812716f200e4583806701123bf45cd8b4507023af2245c48b14ad1c7e2ed81d1020119d6275803d0f721ef457385130f81122e1c08ae709d613b45bc834f073639f415a83bb203111c62388e1709162d3a293c1f92015122e04d831f0a5e2d6a238c5db0b8e2de4202902f088e13ac276834f0736014c568809b016619d477e847100562e4c2458e7d1686149c75e4675811245140358ae31cce2c3a293c5610a9e2d9c15182a50479122e202805315a211c45c98b7d013602cc01584eb09da2de41a7839b0bb6171c8178447007201242938ae3018a399c587806b01121a3c24581008a4f02cc01584ef228a1a3c0e5848b83a207ac5b38c0688e313ac2768b79069e0e6c15a8ffb07764064571440596f213ac276854f00a6157c1da834e87c328fc428405381362de45b9805301762e1a029d05f1736225c5bc85db0b8e014c22384eb2106417c5b9809b17360f84588814b15e50f862ed85cf0a7211c451e8afd215e176c2e384471476))) (q (q (ReplayFast.packedGroup 6 0xa540a282de95b331340ad8bb095af07cc0fc82b095a315d48208f50813f027c140923a951b12b45464acf83ea07c411a4acd855a0a3c0e446cf869a0d3c2fb84468d570eac1a64489823a122478586a48cfb17fc258864a8317449c1ce818a8ca318dc31a85370b5a19f215dc4b10d9e193c3288eb11fad002e016811f017219fa004c1d50d561a6404b800900160aea565ca3923212b1e1838faa958b05e480481768f3f07bc15646cf89621e7c3678fdf13390b362df82cc8c730bec31c47bd82821ef2561c1410b692afe2d987428c730bac31c4abd830e3302309c2fb05d609322dac2eb244e1bbc33a87930b6218d21dfce55223509362da81ff0c4215b42c582790c6e1e3c3c387930dba1cfc2a58e5d0cf6453c12689e51be6489c192832101620efc0ec8612957718947884ab99ace3782556c0cb082129ae0c7819100c9299e31b8e7b24e104d62bd820905e247d40dd813521b9299637787930c6d295e08e8123188900ce0198b06949f00cc7744a4d8066386a080c03302010d1e0198346949700cc6a84a4580663bda51fc03322a528ee019915c947300cc7734a3780664592511c0331fe910960198424940700cc6d949ff8066363a3aac0330ea926de0198ebe914300cc753489b80663b02434c0331d4120660198e6a805300cc014406580660192329c5950ca5205e5ed8d9b073a365a406c5db249a014a405c62b14051fee80890f88ff300cc77047f18236041a3f7c4ad20d5094617d82508943182c2504013805e004a28bc0430a2d0ff605983fc8023077c008409b826e026a344c4b90fe116f631085bc8bcf00bc344438d898a0e3227bc5e709ed0b4e32282d28fd70a244a946538c0e194a3e3c62511351ebe2f587c683cf037c0f346d382961eba2f7c1d30da510ce2f784328fcf179452647e38bda3d92006c11700190fee1b783fa8fbf074c8a04423884622823eac0ab24f51f4606f8f9c8f9b037c7c542ad81be0ab2159c0df05650abe06f82ae8d87047c36147c78c423ed23e0c58924ad105e2f38e34873f189420b43278c4a0e7a182c32706091efe02490d6898700cc0fb8efa8113441c26584c2801b035c07b4007873a001c3478089000a003416445178176145a34dc11701ae115c34d90bc8f7b0bb479b44f5a31e3c9427a47bb873a3492158c0df05611ee606284128f6f00cc88f468b850609043454051826e014404d47af815a1caa34dc69b0e163c54006835c8ad715ac2b689908f4f00ac05b86868387065c877851503851e9621e91668f47024c11580748f4301842994405816610123b6c37706fe3812393c023004e052238fcfed1dd6423a387c11d0236370a376c07902911ac606f829105651a9608e81088d230fdc1f689b68ceb1bb43778eb10f2612a42f8c53b0c6d15fe2319027004e0daa29fc5ed1eb24722164c031073a0ddc7b8405b8a9a157411e403380661f1c164805b0f990b2629f82eb05f61f9c2f282c9050a463492f457795da1d9a2a2c41b0951140e2bf863c80730fdc7134037878e406201ac03f1f0100ce3f18205006a14fc3f385e5006600dc01c85870ada151411c90cf04ee0b9c3a1878f0e7e16a428885210a061f7a2a2c0350a7e1f9c2f2857b102e1f7a29fc7eb05ee469a29cc03f1ead016e14682c8806b016c3f780350f0113ce2b6863688ff177c2254035806a00e41c5c5c30ba2112a1a1ccf11a6613cc69142c798a20b1c660405b80b61fba02ec0a522e2464a02dcd810fce1f8c3e892730fa201741c5878d0a8a016c1a1853480b71f441c5878d0a8a016c262849d08fe14fc2908e3087171f4439d838b0a4214e429fc7df06870d0c3f54539898a3bb21c5c5e90716281c3ea452f80d202ac7bf927a88f3179c29f447186d211d21a1c5f10aed0b8e02480450ace156c13a401189e600441a140a184b607a493c409b81be4432028c437087e1782027caa510d1003e02780511f76013c0548f2f0142003c2ee85c705c6026c11182ac8137013c1718051001e026c0198f1b1fd10b8e02890b31e1e014c19e85c70bb6110c027800f044e2d445c78b7f015e2c14572911707360b8c2168f1b15e50b8e0298a39146e1c242578b968143013c0288fbb015209ea04dcb51015e2b92028c00f00a60cf42af854f0762445c5c380b115c9013e0358b26809b00cc27784ed1ec1003e56980b505c611c48598f0f001e2d2c57d80b5169e1154029832d01562b7c0358b1b0b9e155c0268e67161203740b6809b01422d52026c0b501562b7c0358b1b00a60cf42ed85c708922bac5a4886502a20594584400f88f20b8c56980ab00d602a40078f0704f62b72007c4791c2e11c48598f0f00d60134028804f00a614bc9168b2516322e8c590832d08aa0d84358870f001e43c2297ce1708e242cc7878af915fa259a23cc4791c2e11c48598f0f00d63a1c2978b1d164a2cb45d18615132d14be8648e1721663c3c74b8b6315fa25aa23cc47115a602ac05b806b16462b845c28aff0b9e155c2ed85610bba05b45b78165171211bc33282e508a6245c17e8aac88e32b4c05b8471171a02dc0358b23016a49a45a6447181520b8c7978ad3016a02ac0358add163611e40358e171e0e2e8c5968b21008a2bdc0548053067a173c2ed84eb165611d422b8a650ff62c5c77381ef1d6604dc77442e395a6) (ReplayFast.packedGroup 6 0x10ec21a85cb0c560b6c32c865705aa3e2216dc5cb09b21354249862b0d3e082416d90350caa15a488c86ed05c705f479480c305c51bb65508bc71846343234fc42922321c9c0be8483238e1bb451d80d505620884550869f178f0c5c218469f8a4a2d1c68680fb18922f1c34f4c2fa2be0ccc61747038bee1c0a625c5f70e0600a2620c5f711bd06b611881ac8dbf154c36f4c2f883e112a19dc02911360cea5f0cbe11a1930761bd83751c012f865f08db5062236b2485cffd1216169469f90e51901242e7fe8c6121ca341a470c90f11c2241447884f71215305e09891188da71b4c6834aab9a62305c1e38d2695472aac8f68aa28087010c020803d18392fd66118d2e976700b4018802b17652f262fb84fe8ff713543fd4bab97562f223b6c5230eda384c1b78e0897c30c5418d8dd0977b04640928ca896ab010c5aa45258a4a310408d8c4a87eb0c5c18f8db8831730bc0038be0811b337c5498bfa800b02ec296818d0d7a1afc77e80050a460ddc1fa808d17e900163418041007e00145de818b1935313e1b59056806b00d46284c07823204946534bab81722eaa5e4cbab017a02d45e446819762063435e86a11cc632e4603902d0d01303603485230d052ebe016802f00562eba5f6ce25099638e2550cd911bf216946f6476d86e21db2291c5230a52146c550480d97da30322e5c5c7101911fe2e5847e989b04640928ca490d303cc4344b4f817e01c45a74c2f985e360a624cc8b0b4a3252611cd070b4a34fa60ac0bf00e2029c5dd8780981f00fc60745078b4a346c60a41f38a6614b40f98506872b16641f183df072a0daa603cc591822145c0c68e250d7a1afc60386c71c0235bc8768d4e8a2f02ec0c686bf0d821a0c28b876c982300fc608420d8b3608325a3cc23189d2a3e5a38a8e9763047c5d84b93972631843958cc896a30cf4029822d0466087c28091090ad10b56315865705aa17825a3cb471a4e32446278b511a65310e32a9034968f16945a34c3784f214ba617c5a51b792d1e5a383711a55308e62485a518a5306662f85a518d1305668085a51a211b4e5c986d29827346c18d8d8c85c709fc18482e300c9304602180411939303e020803d181d30366a581df1b912fb60ee81e51aad2f3e1bf8bce976f01240f480648d031a0463481df18ad1a060ee81e518b90ff61fe8680806b0fa45d28c931a7e00d46874a8f989233e468481d9176d14ae54789848a4b048408f8117191901a629585250a3a2a82006cc4f179200340348c9095d701145754bd9832e3ab25e8c0dd16752f365e68e2d06ea38525e6c37f06e238725e3c6a71e2d00d61bf81e500692f160f781f505552eae5d580b301762f625d5cbc5016e34125c2cb85182602ac5e24ba597562f1c05b80b117492f1e5e480ab182d2eae05980bb015a2eaa5ddc66b0cae05e2044c12501112ede6828d0919160dfc01a4bb59b0e0c546c9400d805a305460b8c0d1832048401f800d03ca0dfc7cc4bb1824a04646214ba7861205f25c9cda30996366a5c6c4570e112a3e28c8a8e971705dc5b1817a971307bc0fa82b0970b02cc0568ba68da734246318c230da6332a5bec56d0bca3a625bdcc251a1631943698ccc96f33c8c2f5900296e72b5c2994b6f84ee347418e83191a252d9e0d8889a96c718ac089865701d52d862d28c7696b704f488c4b57817202f46994b55807a3042145c0af016a2e9207ec11f051603f25a8c37500690cde7bc8367066e112a5a7c781014d2c7664a8c19179a02bc034c06916392d366438b43197d2d2e5dd8bb509aa2eda5a4c13102252d1e629803519292d0e24d849d089e10a43b58fe720592cfe25884b7127d2cf63158629098a19b45d04b358bae1734096813b08dd0f0e1e1913d17da0fea596c0df053e1782595cb2b1b0a076c6a54b2b83ba07846a44b25964a2cac0f181d51ac92cae5928d5b03b2361a592c1d703ca07846af42e184b607a40e4424785c200a2004c24700112c7e0a6814b17751a6e1e3869a93bb27746754b1da50a021a57fc3c715fd2c6e7138c05073a383258cc9d5078a0f04617400786ee001a139c11b04e50b2619682c8962f0a344104b15868a00a2587c2fb10252c3629682b509fd2c261988e6e960f228474a47b78272033c3db4b05840a13ac2bd85688537037c14d4b01808a293a57fc0ab0d35122606e837d200248f42444afb842e08a41304001878600048824af9824e3c0a3a8c351069e10a41cd87508dff0314022813d0f6d1a4e1b7832d078644041af86ff0d252bde06b90b4892f04ec24b465185de29d43c3865095e33484638814b19b1068e0d181ca95df052c64249dd99c2132c661463d8a9e18f2479c8eb097623ca302c6050c0e259a4e8c9d1095a2772575c0c300c92ba66008ce502a231fa56cc04903da019246ec58b0b12161446e49af881201924d4c5530a9a011402583e68fc31f845e38d1502ba31323f0c7e102b22b621f5c3f707d6217a444c88910920fb442d42dd8ba60b72348c691135e277a348c69113560fc44d44ae7999a3384571c5a519d92876052908a943700c4017802b17a1230e46191d313c5230e4618301115d17d60a085f4871b28741c64555802a005c0a4438d94360e3453e42f381be0a34179855495c314ec2d884a28fc31f846354adf8bc2110c19e8052852b)) (q (ReplayFast.packedGroup 6 0x124c2e5818b076610ec5c5418b89b200d40bb84d909aa00d4296800b0d260fd469f8ba503160db424985cb0c56011c032828122f20724021817b0226087479e8214843b0fd429685cb08520d247fb8113087603543b68c81023e2034868418b89b2002c01a84930cb2016c0f78aeb02f500d6249800b09b200d416d9119031601cc2e5821d012208c481d83a7071606d400b474b9a7e37840ac8c808463136426a862b1d2a1f2c8a4814908761d2c8f8421d8016124c26c803505b618ac81087d100e6172c10e82310ad2037c61747d19fe20aaa30fcd030b4a345a16dc6550cb22d3c16d418b806a172c005862b0192088c10c902103160ebc30f418b8192408426c84d5092618ac2ad86550b3619648a4843b01e2044c8f8403589aa002c01a84932232136411a8ecb03760b74117869307ea062a16ec5531f5d062e3b7849303161f443938209060e0b7473c47d1869e0e2c0b98664831710a45d586931a7e389411a80d30fa2008c00a834f03151f463b78bab046a1a4c21480d30fa2389440b817d060e442403e48178d2610a41c58017031707440f884ef1826062a00bc0171cf205223e8cb47163a34223b7c54d2009089644d8c4a806b39346aa8224801b1a4c01a800c811336c46148ddb01123792381c89f103a21fc2da883c8db7292444f46938d2647f40ad815917711a4e62891f91795089626a849300161a4c11281ef0db6472c15f82af0fa20a440a446db89261a4c0f78aeb044a172c31586db042a44241c5862b1e7a39e487146db89b2124c32c82da8d27136426a84930016483c88c861f00fa3b1c1838f288c3f11fc159461d860e05f22d6cde102b6300a2bbc5210db51496864867289ef34fc673814b190113be5d88524890718ac09880ec87d722241f583f110810fd685d90a88437086c7cd400ba072002a1dac343069304c45b143438cb218ac0bb83091e8e029a005c00b0ce50cde098849a86532d3c0bd407d845e0136393834e8017124c26c800b087e10dc03e80ff053a0bc41948337009a044c0bb43378c5617848c181c6865303fc90a41c7982a05da03ec00b086e10fc26c80ff053a0aa403e81c700fe0b8e2a78561047109461fa8bb4838f002c03e843f086e0a7421e91970a5a13541b6876d0552286c07f84d9092601fc27785570b9e199408981c716162c9c2968b9b147a003c44b81830cfe2c0c58889b50d4e45ea03fc62b0bc2460c5dd407d887e10dc14e836d05520bc407f84d90c5601f40a4807f00f241ec11c817d0a9e195c2f0407d887e10dc14e843d232e14b426a876d0552286c17880ff054613642498229042e01f427785570b9e399c3328ba5029205c40e38067147a2c2c12882e3166e2d0462685e685c714b45cd8897030619fc7828b97220e2b92128c05317462b745918b210d262b0203ec62b0bc2195432b918305c615a2005c00b04a20a5c5b9829705e2037c2e5862b0652310c03e432981be172c26c84930716112c5a78b8b05ab01cc03b4251801608b42e584d90926037c15885d301de2d3c5c5407d843e0ebc5a8400b80fa3d8c03e85cb09b2135424984c505ce10a431583491756037c6aa82f105420a5c19b86df001640d47f88019045e0d3c013872723060d0c608832905a908be2c083b48017037c19b8d5509b2135424984c5085211dc2258421045e002c1288ff10032044c608832997560ca407e8f2d19010ca65e3811f16c109461d991d1102e21444268845109613dc420400b81be112c6aa83370eda0e2c1d98baf17560adc214847700ee2d6c3c0806700f23eb415f8c1103a209440058e25065203f607e8c80801716945b0827918624134005422f81be112c21083371aaa124c214822f06873fc400c811319de2a3a117c0df08960ecc506838b066e0adc03b8b5b0f0201e42418d3f045e0be42d2824f06862aac46d434980fa124c8604251941a23741a48aa304a2107e2bb85aa8693283446e85a90ece1dbc33b867b06920c821ccc61d0b5a187a1a4c637187235ec12588e084a32a8c03483292176224c41e825110390ca676d81830cfe3c148838c0b02ae2eb2117c3b3141a34fc551832915da1bd203ec5cb0c561c0c32b807d1c9a08ba16ad1d1172508be2968ecb0a6617dc2bd8f9500b208e41a49035041628ea03ecaa10e06195c32c85cb09b21354249862b05aa086c1178569053606d420f843507660e6403e80d300290b56550870305aa3554158828f0926172c06f8b6306da135426c8bab098a10a418481cf164a30445478bb1178e38946d2831f183212046684bc7975e2eac60686bf031a47447968b60951f2eac6978a8f1a7e16948e84aa18e06196416a85cb09b2124c31582210452085c2b485cb01be35541588b6305220a3c23f9109114201140bb47038e0614b476585331c9a17dc2bd8f9500b208e41a4820b14760ac2381c7030442136426a86ec8e070b5426c849305620a4408981788d3f088437642d589b2135416a822f0af608a42c0869f05b20ac4393834f08fd1a7e29686ec85ab172c26c849305aa11fc1c58aa10e063b2c34f4aa18c56196416c82b10536458c03b470385aa0e2c26a84d90cca166c3768c171e510b562e584d9092618ac21a82d509f614b4381869f0cb22dcc8b18a3b00b214ca34fc7a11c9a08e403f8205014e0b6e88c817c85ab) (ReplayFast.packedGroup 6 0x135404341bb81b627e2043c5d31ede1a7c158405f81a6136426a8001010e160447392070cca0d2424c805f0685021e00080d309b21354043854d0aba166c32c818b04723b2c15086ec810f00043328349010e03de3828498810f034c333866505f20004315809b09b2135426282e71aaa0d540dd80f7038e2eac5fa807f010d071e0e3818a81ef088410d82a105362eac5fa84ef067201fc0c680d50d7a3bf435080f718e631dc8698bb88377034c000862b01360b9c0dd87810cca136426a800103162eac5fa807f1aaa0be433384d90002021e043808d827a1262043c4c509de0ac4406818d050a2c5c35e808d1dfa1b1c101874d010e2f4a0ddc62b043600046eb829a8317234424c40d380021252005c62b00161992059c3171b6d023650682cb0dd61bbc3c986371102214c44a832710e102261148f1c80ff3cb4623814d1771003667a8f88800b15342ae8557053608e2000c0011e421354069843d000a231c0dd400585b60004069843d1e42124c889843f0cce1354262807f085218ac1ca8f9705ba062c296905706d60cac11e8657001a02245758173018643045db8a1b03a202cc1fa8d3f177a001404640b38a5a02cc55182ef043a346211ec0d300023c8426a849305b60e540c5905706d6444c03f91c104790b6e790849301a6444c000866709aa01fc2cc862b05ba014432b82db01fe0bc411490e31775014614e805085bb13b42af8c4e85b70bc415486df20ae0dac11ec72702f1034e0008f2109aa1664069838f1ea628ac8a440d381a6000479084d50377445c1ca40d39e4200040698581240d034e79084d50926000411e80d30316415c0dd8a2b071506ee24981bb059208d467e84fb0af62f22164c1f715d506ee0c590570c5606ec92e82c8837728ac92d418b87b2062c16e40d380023c8426a80d30b860e2c5159057221246f40dd86de81a73c8400084d50c56034c82b8a2b059311fc06f8f3e81a708f40228f210926000416486df15d607d406942c9872e172c3158b67053508f60008f2109aa0e52118d24f012508ae0ad8bc2843b37645f48cd7179e32aa10acd191796055466041c784ba0e520c5d05707be483c0f78aea81a728fc158408b871e46a203fc4d911b100561548238801b08d40458088801703c416c90e28003003421f843d000215ec92d90750a650006005800d087e20fc33984d90002002c006843f107e10dc09b91130c56005403f8c15046a022c5dd80888117153c2b0823a81130a7c028407f80f2399c00b82091ce6195c3e6401589b21354000800d026e444c0058177002a3dd401ac073002f038c0a44015846a1dbc06981b500ca005400b8657238d0006005800d087e20fc339866709aa49a40068137222610f400080c9176e00d460a800d087a04dc93484d5000203245db8035222605da01ac2190192038c039902105b6468c0bd88a102920c1c3df400186da456c33384d524d209dc0068437026e444c21e843f00160ecc5068001012a030c5ce8aeb21ce304413f81ef11ba029c7948a1b047a007c033807905f2153c03f803507ea2c5c2d487650db23fbc409403581662a8c1778d19030a060c6ec8c0d0d1e00d45f4400186da456c26a9269001a04dc889843d001611dc0458177026e2edc608926909aa2e94333843d076628348ad847701c600041fa8d3f027e09dc5d38f29060e237486085a90ed2052439d870300ce0e6418d808880032e943b680b315460bbc68c8183174e3ca4183828303de052403380008117444c030828111ba05dc33380e302fa19640be813f174a0ecc5068277085218ac18390c1039a30440a480670102022c1fa87031a7e16a404487690e760c6c1cc408b8eda022c059c5ad1a7d022e5d28aa300d20bbc68c8183000208540298b5916d20b24564400180d2286c6068dd90d321a3c01a8be717522efc5f58457000100d6045839d1ba900360058035001a424c339400d801a00d480884130016062410e813b0262062c0e380b2831702cc0c5817681670b74349822f0165087601a849a81670fd4059418b83164082006d269006a4044209800b03120db424d813d026200340e3869307ea02cc0c5d1950ce502ce1f58e24801b09dc214818b01660cf43498ba507ea00345f68985110a221c2c28740831708ac720867281671a4c5d283b307d60fd47148d3317f631e47098c3317da047c1e38540806b062c05985f70af6002c27f834b006a445c0dd8234806b172c24980b30bee00d426c8b8a831702cc01a84d9092617dc2bd85cb1c9a14040f78aeb171505ee8a48092816702cc0e3817b006a199c26c84d509261314005818b02ed071e2e5862b222e2d3c85f865507160e9c3e5418b83160fd42968429022603543698b571a7e242c8728c78831714b48e884f70b4a2a8c177861f18da052c66a417b816600d433384d9038e02cc24980c90016011c5e2806481fb19640bd40b389aa002c05984d917561a4c1fa852d098a10a407e8d3e81671364005869307ea14b41b684d509261314214818b008a030c5ce8aeb21ce28e40e8827f03de41cc0538baf0046007c1a781131e5234fc2778c110d02145c0598bfa83171364005869307ea14b41b6803509aa124c2e58ba51a7e062c0e881e90086320408f81770a5a10a40bd8349022610ec06a876d21a1062e26c84d5006a))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c0ab8e4d1d9645aa0abc54d06923f04280405b800a016c7268ecb0469016e002800100b639142e980f381e604f4157405b800a0004214805b0c0607b4262841122b23fc40628b6f16f503ce1578f6b0565016e88780011b020db4002847701e605b40b58349019a0a0c0f78c4100b619741c5833d05b903ce887813b000a000433190710a9a157446c819100ca412c1a4400580020014722838b145603cc84d81571c9a3b2c36f415780020014722838b145603cc84d8d55221103ce000800501e639141c58a2b0b86444402685d30b322dcc0ab80470262044c19b8175135e009c1f3834f0aa606e428041579c8a174c5b98177008a027420a8493149e2e241a18d551b4e0fd413e8ced1a8a120464340f38b3239141c58a2b0dd21744888804d0ba6138c1ca83dd12be062419b8173221203cc0d9404da21e05b41ca404382ae0ca2002c0010456305c0268bb3000a0db423f838b0cc219740b9854d0aba105c8cb82390542399427781ed081a131402180f181e213bc14583470011105e5c4853484570004002804d0b960e2c06f848302ee180c271807d818a1042026c00500fa305c1158411018a1e8430e8d55009908ae00081ed89c6017a021c28b0a5a2c940218009226e063429186bb187e302470e8e3f1e0a1b0a03ec00500f9020e271901080fb000430184e3082203143d0822b1aaa009c1a74005800200141c5866102ce0004002838b0cba156c2ae866102d605b423f910f06da037c2258083084207b458d86d91632187c4204005a21e04ec000836d1b0211dc21a843b11b20644002816d014e198401185d324aa2dcc6aa400585e200140b386610cc6174c2ad8b731aaa01f2002c62b082e39345b985d3000a197220bc33d1aaa0d3c013811305bb1b6458c861f10c2217416e84168ddb0c1c7e786630ba63f5236ccbcd196a2ff463d8e151c562bfc61a46d39dd606ba361c3c72235120604c848085170a2c5c2469f89ae239a340c3870a7d19961bd83751c0d19561e38c308c3f33a464181511809183e78c8fee8c07103402f422594760aca0d9cc41036608920abc39702ae0d420f6c5330a5a03dc765805903da069411245ad9b9637ec18a8d408013342c60d8c97001233fa02fcd41180a389c02f8c82847b08f407b456198123514643875119d915062c0821f0ad10a2e05c828a8477160411d45358442413c1584517997e328c2d28cb48a0f16946ff44fd8a9a494a27dc0cf018e239a27bc0af00110f660578294876b406460243b196de3474685831b1b11087610e8d40874f35046f1814f19d10e66673814d18050e5e5ee8c090b4a2ff21a8c35118c90d5629a834886a3321c2d28c7a869706241a4ce271b4e169471e42c784f2453a03fc07f058d0d1e18f8dca8687320c6a0814b19d10cce63b8bf902a23372194ce691a150c9e6d7831f1b150b2e60181551bc10a5608d800884a331847e48ca0848f0ecc01183931f2108f6765914684572d240bb4215842a087610e8be9029a335a10ec14f045503f628b80fd1c4906ee0a4817881e3341c5ed815718c1034e2a7855f076102364508b150675021e83b8295048d002e1898d8a800300041658001092a0874005800d8b323d4c51588c68017000407b8001011a002c0698001043a018c04381bb0cb20ca432b823d01be16043158a6f01e20ccc81d800c8377000424a821d01a608f4005808d0376088c15541bb89b21354315864514de0c9c2e18655068606ec1284327811e18ac332855d0ab645ac8a4832709fa06cc0788346810f0004046808686530c2474140878002125406983290cae136426a821d0122160406f8087229240bc1da40878002125410e858101a6159c2af80868653000424a84d901a6002c1a4865506510d2633285d3055d0d0e84483a720290ce62ee85db10d10cce2c081ad1f062282193d14906a239cc393423182a6330210ec0010596000406987fb043a43a4118421d800203dc3228001092a13640058d5503761d2c000821d092909465f082510a0e3422118d1170b3208c216ec6030c02259a16dc2af055617740d640d38002034c165c1370931034e005800101a61364322869301b6209210ec6670c8a036c42b886510de21c442185e51e76219a03acd071a320c64687400b8002191400584eb01ee01d4292800a80eb06ec5cd405f82ae0faa005c00100be0a6c03a82330016305c07b821c8017196432b80df00150876000808d01a61364000805f053643a403a9021043e08b411384d50c56191410e83af0c1e06ec1288bf4853704dc8124075800203dc069800109aa01d41d9822f072235541a84075800203dc03a41c7807e2d5207ec517183a44da03ac00101a6017c26c84d50c5601d41108229042e062c2cd91630ad2305c3228781174e02942e1833311be06ec07e8d3e80eb000406984d509b201d40e3423d80ae126210ec59b0cb216648f841c78c8a2fd407e8d55037503f66018e251c72382c3618c8080eb00046aa835480bf034c33384d9000218ac02f809b219a2eea02fc0d300be01d4119821f045a000404385d3011a0ac2043c00101be43a426c862b010e19641a483af118e0d0a043c4d921ee0ca203ac05f0466034c00090e909b218ac88b809301fa01d202fc0df000203dc02f406380c6126202fc00101a6017c046865709b2) (q (ReplayFast.packedGroup 6 0xb7613c831f0a5e309a159c2f1029109ce15480510aa2159411c42519c56206c6d441a58ace06944db423d8b96429422585d70a8108c61da8c3a845737ec6e583131b4d08762fb8d768103038c21e848b029201440408551076d03de2bb80f6836f0cf4029826904c60eba0c5ca05140212ec4fe418982962c4a07ec1b7188103e683e817680f30a0413f806480c7011c0bb404d809a018c628814f188d018e0268159046101366378d190296335a021cc0119ca053469e403596da053c58940058f762f2a000c001006a001409b8043092a4444026923680b73504602814d19d1010e0218035000a10f40008e450b9e1664888907d0c56360418380631c9a235c8ba84e3118e496c02d911702e60f44044821d07ea0e12031c001006a001421e8e450b8603e4000803522220c1c0218005087a166483e813700c63d04262840700b605cc580911700f103de5088a0a80f3496c03c82a3159d01e603c8d45177a30245498cec80f30fd48f28da7063e350202dc783002e05da021c035000201348884035800200d402d8d81031500d600280f7000241f403c8043006a03f203cc001000a10f407b910f00b604dc11190c1044e01e48ee90070cb901e6000800520fa10f407b910f00b604dc8608079019210a41b6902101ce07b47138ce9197630ec6e583f904e503de11580050002016c09b911304a210f407b84fd0cba174c09b84e301a22edc6c082830b0201640f78189047a038c0bb42518002016c6c088d684570014000907d087a443c1b68429163607b67138cbb1c76386470683c1171903f66c091d680fb42dc474405b800a04dc24c805b000a00046c090bf20fa01f40bb861d006901f6002843f087a01f407ccf970a5901f6887806380020d2202dc05b0b02000402d806300fa10447f8854d0cc6059c8ed407d8002016c2a6866300c6059c07c406380b61604002800120fa018c0bb807d01f1020e296834880c7000402d910f069215ec296405b800a03f42ab8001087e10dc31581ed00b6196c0b380630bc20a641d8405b800a10f4000907d1b02016c0be91f10312020a0f6c0fd0aae001421b843f0c5607b432d822b053217820f6c005087a000421f81ed20fa36040bf8189069103f60008d81000a10f432e85d304563fc48278fad01fe0a9402c88d301fa08f61db8567034a228207ec00100b603f2115c06300020ec402dc001000a10f421f805b03db13fc2964063800a00041b680628313031403e80a707260eda031c43d01fe0aa48cb82390dbe14b41058207076e0cec02a84110691002632a8e10800b00140048063044e04c408982230d610026031813103121264002800907560e2c2e580df090506260048001047a0d22004c06302620014000800909322ab4722918322760e2a004c001001203e208fc38b092903e6271834a81cf2c6450989d480c700140008d8100c6062406480f880c704f40008005023e010c0738d81057e037c03188d309c6101c1d590bf08960b540bb41898002047c1d880050312071e07781b3845a0ac2021cd81060e010c30e4189823e039c0008d81000a18ac0bb8045217e01c419c8599071e15020abcc831c7a35046d38c3b197638ec70c866501721a6a08fc00101ce00146c0910f047a031c1a480f98506089c5e240e7800a445c00080050012039c810817681cf404406584e280130014000800900f336040b68043a22242fa004c005018e04ec00080091c9a3b2c56c90211b4e00de6be8ce918761c7c6ac40098002443c00290c50692089c11187550555001600481310932002409880010226007c2bf8d81000a08f41cd8f4b008601e427184070816029c01b4079866e0022021d10f02d205ac79586630d3e13ec918400982ae00046c08005047a0e6c00488d70316234486084c50b023d2c277920706da3ca4843803707ea05cc6a28c0901ce33b201bd08707ea30fc3ca8c09006e3872004c04301f200240ab8001000a08f42628d8109c6101c20580a700460e4c03c811f0b02355436a411f9e960fd46a28cbf1812467467640f98002001411e849508523d2c1fa8cbf01f2321a021c1570002421a004c1570086000427183e9000a08f4843921706da071c262828b1b0211dc0c48063246e48e40e68115164a00240d99137023e36ac18f8dce836700b40158b4a83133d2c1fa8dab187e30dc604404382ae18740bb828b00023604002823d0736125480888d30852413c0e6872709de2c94607836b001226e4209839706a2010c5e6802b07f9055e88780011b02001411e88e70cba174c46c819106922e24141411f8a52146c44c40fd8822138a07bd15909c503c613c8da6800b00040028063209e055c6c0818b21d203dc24c8411026203c412883471a8103c600280012222018c82781571b02062c0e6834302e603c207bc0011b02001403181cd01ee062c8278b2502ae125426290e9072e0d445d58329008600ac08f8189182e03f48888173072903f61b691f118220c1c07e872706990626262811f031a1af477e8a6915cd055e00280011b02062c07b805ba21e0d22002c0050002016c0ab81891c9a3d8c1d8418980022b1c0c48e450ba60e2c3938fc5069d06260008d81031210448ac8ff10761062600084e311ae0d220abc00100b600145638d81221e059c33086630b860e2c46c81910e4e) (ReplayFast.packedGroup 6 0x1c83780812192155c3398788810313ac3389049165e14ac0c383f4800f0bdc003405f86ca00a2003c0070102013c837805f080a19cc06180a5050623440fb849d01fa2a742958e3c80bf013c83780070102089c02f80a502e605d486388d1045207dc04480fd0ce6071c21e9205153a016c58d8848838f10840fd89ad082e2c7c2958cec8113013c02f8007014a022202fc04f044e41bc003808107be071c025846105b2017c78981ef091e01e418541ef800e02041ef8463009e41bc0e3844f05360efa02fc0df0cde1964315821c800f013c83781f3091e017c022800702e605bc03c8f28800f013c0f9848f00be2bac0f781d1008a030c51c82c920de19cc0408217044e001c936822900f211fc2cf8f44800f030c214825d02ea029c6208023069e30147138d411c1a301c02d8006842f030c0228227045e01e41c980a680bf02040f98673009e41bc10b822704aa017c5d08a9d087a014458d846101ce27d212ac22720de107406f8255069605f419d811102920e4c1174255844e239c24782d9045208bc2b190e3003a095210bc04f20de19cc0408a9d042d0956113807911ce1e24185421782ee118c073894083e702040278255044e085c503866f03e641bc7138c0507d616b409e8a5483e7085c503866f04aa013c113808104ba0a04797825f00be0a6c0f9425f80be2e8404d42558102013c12a80c31e5e097c12e8a07044e0ecc93b866f0b59097e06190bf048e029a12ac673009e02041cd8217044e09fc1408f2f180a30ec5d2868a842f013c044c8d109390206027903d11aa0e3c040857d042e448c04486711335085e314821701a3095412f856881131dcc4684081809e40f404080d111aa0e3c17a83d507ae0294468808909390bd65c0817c8103013c46a903d071e020423c866e81032e04027903d01a223541c782f501020f541eb8089a1fe17340444081809e39347a5838f073605dc11382d90652020484342f5809e40f45c080d111aa0e3c17a817707ae2e8404442f5809e235481e829b0442127409e88d10562176469642318ada107a068c2f701a1085e17a8479061503465c0804f207a10fc891866f008e23541dd839b01a208a410b822708fe43ec21b823088ff28e45988b7716c910fe027903d11aa0e3c231843f08f205c48fa830a88f318ac7898659011110fe12e8e5e886f11945d0805087eb13ac1fa9048886b3ccc1228249183d10866618c55192e3c7c5a1441789962bbc4ee440d86ee179a1b0c70706c1102e06e90b4880b3c341ef43fd915a12c445d43f98bca3a6a003c0b7000d0f46300847884b307a412c43b98c4a1cf21dac57116f10c8e322832286db15b47b6435583a6406a169c60b05a50d4608b83b880fb031c03e434787223e3a19bc4d511a90b760169242838707640e1428b8b0a29fa0c4caf503122ca2139c5071bdd08f60a68ad2843b0f7c1b683e3009628fa027c04f0546013c139821d018209ea10ec04f04e60a2c19b82dd0f7210740628415043a1bfc21183d707a204f406f844b047a421c1fa8b4d02de158216ec5cb083a0b72139c04f1f0a09cc027828b066f10742e582dd009e3d8c1a442738516107413990a501be112a139c04f051610742e582dd210e09ca194c3bb07ea0ca460442dd868e19c414b880a85173d9c0274273980a369c61b8c3a83e711940bb41ed843e43ea027c04f2086476c17b8672810702e405d8d9a809f013c041828b085210f40f98b1b17422e7c028846108ca07b20f9c6730c5210f421f835100a207cc536408b8b8e18f2041c04f0106022c8b08415081a0154062817708ca038423189ff00a215642b183e68117013c145843d04e6022c3dc42738516020c027843d1702122c0bb846504e50a2e8b3804f85163c8402782dd22c2123c1fe819285bb0a2c790804f083a087416e8f2f00c20d5216ecb8105173c848ed41fb87ea2d320e3c3df08c605da04ec52d03f5013e0418f21013a44d403f8a9d009d0276041809d17020a2a04ecf2101062adc22781c702da02740ba8415073632ec6748d411906301457b8ef50809071e0418b81038d0ace6cd83131b7d0a2e9198178838f48cc0bb40838106059479081731529020e0418073038e038c15941c7838e020e790808305ba0a2c0b3822a85170cdc14590290552286c0719199077605f416c814900ce2e845cf8cbb1a8230ec6e58da71c1a014408c8f1503c2118434c868306de3862040d029010213f423083e685bb3c8404183bb089e0ed416e41578bca1d0a041c1571e42020c305926d05b205c487f83398e4e0da219bc465173e09ca041c337055240a479091970672103404143379e420cdc1fc80cf07fb1e841a443f9866e058c790844f08260efa19bcf21210e0cdc7af43bf870a0ebe61d8e3b078a389a0abc29b1e420ebc116821f1f2640846e58da71ab207847978ba119062e7c2278d41077e0d2455b90a5074a48cc1e98156877f1274745813109e232ec0d780d7202642d21dbc7eb13090ed60b18384875f44d414d82dd9e42421c6a08c0505ba369a1c2cc05190630ec65d83bf0ed508c6843823086db0f7c7d9845c86a3182c338434b88ca05f21a3c63b0ce50cee3168fbe8007000c85a43398b021b7c1db4337866e0ce443184b110b10ce625784b711050cde446885b097a21e2194d019187d))) (q (q (ReplayFast.packedGroup 6 0xb1a0a1c2ed077600340a183090f0217f40de896b152e3f6c3c7875b12ce01744b441bd8f0217f418482ed049a06f47ed878f0f0e1d6c762843f12ee01744ba41bd8bca24c449981bd0e850936176899d09e61e1c7628935087e25e20a1c2ed049a09d41ac88ab0bca1d0c3c786dd05f6162c3e9814284eb0ee44ce424d85da09d47ed87871d8a10fc4bb87d70fb209344564275914a07fc17d827512550b3e1f789a107de249c1f78097090625bc2b682cf04da25f449c814108361e5c7d042cf91761fb416743ef8856248417683ef12ed10c617f88a2885710ac48b84a70b0e1b9448c442b85da10ac30382fd086110ae17683ef12c10fd62f685e513890fce30384bb083619420dec78f0eb601762c285190a1a142c0de835700b90b3e17681ff05f609d45448805049909d6176841b028219d4167418b86b613a420d8ee30d12062c39a809503fa1d6c1fa827487df05041e6c4d105fa19d43bb8e7b04fd0ef6177804e84031bac04040978402249404b899e84070ba4915409792da252c04b899924821d5c754845512f5025e4078a8b012e2aca100c203122e25a42b682ed12d643d43c7875b127a16244b3850d008208021dcc2ed10021ffc12688ee86b3296c56188ec84031f4c100414384f2050c126420384060d644eb899d137649c417784fa86b315b4177891314ce2462101c203133a251c4bb82ed096d080e17682030bca1d0c3c787870eb63b141dc924106b10ee617685e50e861e1c72e8ec50f1a1cec3c7873f0ada24fc0a0827f08560d62101c2ed0406123a1acc97524e22512101cec512f249c44a4420189d218842b685e50a3218043a18b7d0f1e1e343ad873f0e76143428585a70e2e185c0ea835907e60ef409486870a961b5c0ff82010381025e1ad858f0c1213a420d84b90712115439a87330e2a1d6c39283cd07921f043b8845908b6168c1f7851d22ee1f1c1dc86990406025a27dceb10f223f8a25bc4b90bca0912218c4311d25115625c8454894f1e6433b8fb8892725f44a68993096e49c2247c78709e5120e41580f1a07203c2122c65f04890b360a0827f859a487a122c141230a0ca2078c0f123f6261c0788245061248a44c1864904fe2612194c6330f0e3b140a084a7094a15242df85ba84ff15b42f286330f1e1d6c1944245a452246c4c189850bca15b4319878f0f0e1cfc7628e5d04fe25c42df8141115e487c4c082450fcd0ca64b1832912810916122861a865349044c0427f92e2050413f85bb11d615242a2427f83fe16ec0a08970849b0bec12640f1905603c44c4418b87123a0493840f192c6260c1db80f10dee161c496928312e103c60c580f1238247d417882f9060604fc0b8866f091e0ca474887990cee09fc52f8fb914c109fe13f82ef11f6194c53d427f9bbe32b42298de68317062c2418aa51381062e241818b13c609fc4e4860713be161c32587991d521bdc249448393120ba44b8896321421cda22ac1410ef510fe20d923e882f173c20b418b831626221fac1bd0c81062e0c5898487cb14645be40f181e200044c1415b82b6378a149c2850561062e4c384fb12e103c624a80f10be619c428140f1930a03c4446887311162a1443c40f181e20b9c80886690526234c8d8828308a903c646c866901e23d041a140f1930a04fc24188d912be4044149818b149a0fd41c6862d0cd240444698d2d050603c41f24293852610fa241c4fd0a0229842418a988a0317fc2f28fe31c961e1c7518e43231e29da27eca63153e29f47f1841b20450a4e4c289870bca0bb4149443f930a3b0c1fa868d04fe17943a187871c86262417e843e89f72a144b144ef850a0202266cd2f19ba05345fc44b79d621e4479144998ba603b2249c9c913563b944e9448f8b0e23da241c6070b0e3964325843114f5120625c8a28831719bc71d84152042062c8439029163511fe14781b1056111e618f8b5e88ab38ec6d3845507e905660ac8de288ab09e41f2443f86523a4a16ac2d5089510f65f88d95016a0a5221bcda30626371a14acd95196230ac6dd82951ad510c62b68fea84e709cc6ca442188a61144647441f8e0a2b6220bc5c70bba176c56f40fda4ba03f440c440f91a2167446887cb1f3d10162e0866e87f7226c7d1802887eb233454d43e591e623f21dfce331976115470c4311998234dc64983111a52349406e83fb07ca1a921c9c9c713a1056e6a0815b180905666a0815919050d2e2ce8b048677032c81042bb8576171c2a7864315610aee91782ba8653181c4b14311992634a422a8d3685ef0c4417b84c90996387a188cd371a7a131c6974305840e00a217bce23099a38ba15dc2bb0cde350417a866f05ee378c71d838d03160c4418e831b1bf6369c6e5830311a207d446a8aeb1d0604d41ef925d16350bde71d8de30c5a0e3418e831b1a5a369c8ba8dca85770aec33682f59a8238cc2648e3a85773f343368de2852727244f185f913a509fe4e389e284bf031420742559652053456a422998e233640a88bee81670c140598d0e843b19b454e40b3860a02cc218421786e20ddc70141fb80a60dec1b78b8283e705240bb41ef808a012c1ef41c79c3236646be417d8c6e2b8431a40c382fa0b640bb408989a20bf425882bb05261e6425186770be1020617d925e809f3aac31a87871d8a390c37c4007809e) (ReplayFast.packedGroup 6 0x466c5888053067a13ac1f0815516d60a8c1548b951a3e282a01dcb8f0baa105c001805315e610b42b38033873a3eec5c3400f8baa105c001807d0ac1000e5938033000617540348551082e257c2279059009607ec023800f009200ec029803116062d145bf8b9b02320764196850906c219fa034c03300ae000c2e5849d00d100ce045800300a600c419e8b2700d6035c21485cb026e416c5cd837b01ee0e6c069848b1e82032c84c844f00ca2c440e88033160600fc08c8f55081500ce22780531b4200cc5cb8b7f00e21c241e38ae481ef022c06b85cb026e416c5cd8b27000603dc0c681150279063619b8b9e827b035c2e582e3054a427a08ac06b00a60cf4065833b1722445c0328b1107762b940e881b51ffe347c3698b3881ef416c001855b15222e6a06bcb2700d6022c00184951f263ec4227806500a614c45cd837b0062045409b813d02622bcc5ae8b0301ae079429c408b8006175420b84eb214e0a245938b8f09922e5a034cf7d20b2012c024804717362d145bf8afd0a89000e001808b00d213542ea84170b9e176c2b2856080d3000c029833d01a613ac2e3852d0a9e190c5c38b97173601a41ce8ad3222e2b947d983c501ee08b468f40f789d628b45188519145d000e2ae800309aa2e7a034c4eb01ee28247528a0e8007014c19e80d30aba13142768b27170e01ac82e8b9b09c609d41b58da106d2113c2468b0307763ecc08c8003031a445c11e829b0a51000e08c805306ee01ac27586c100061c34034840284eb2e5c2af855716fe0f745c383c11736014c19e80d308ee1314275827506be03dc2bb89f9067e28c44f98a2c8aef1234000866a86bf014c19684eb133a0d7c28a8a2e8acf13ac4fb45658ac639d47874563972e13ac2968b9b171e173c2ed846b16fe114440a455d973e13ac2968b9b0baa105c2ae92890cd51586275852d0baa105c0298b8f17362bcc216855d89d627e42758a468ab72e5c5c384cb164d004636386e10021156602a8414851326141448a428aa3007402b8102806b00d459445458a121ff211ecb27047a2c4229fcfe706a1126606f84988a6b05345eb42c797fe0b1c671452f854602ca295c5ff155d14a68518b2686bf0dc41af871b0805147600380008a37280c17244fd89fa3882286c4c71b81142e016803118e9141e738846a89a30df42684503871214fa280c4c709fb169471b44fb990633a40a98de289a3046c29c4239a11608e225fc3d30b3d10d621a8d951ac2092c61244b789c2129e17a83b687b332ec6be8dcb1b4e0f6461d4493883a110c15a846c88971074225448f88b63e9a22ecdaf199e05545ef41ab87a206ac45d405f83de017c1ef42df88da012c511408785be2c24043445b8b861724237445981620f147ff435997d20d6466b44559142452211cc205084208e2224c5ff0b8910fe5ff814d1a6d10c6230845c800700fc35d86bf0d4e000c341400980120f041e28c2c87e703141f9442b8c2a18ba20fc7a1083d1086732826a839b073c0e6802100c2029a1f9c3d508250fbe848898e87cf43ac84143d185fa10c21dcc9850512238a1ccc5190a4223fa1cac37d0d090e1e73f867286b3054463743238dda0032167c0551bd10b1e0a88c7c8577125415d424f896225820ddc4b307e2492203bc483001a01dc1838667222106962c883d0828736a4089cd7f1b9a30f41ec8cbc81f3341c664814d17b501de00691fb002f120c006801700ee19ac8e0813523ea0be4181816709c60fa420389a70c0a03e4486890f13f6241207cc5950c461e7439f80f914e22a1c9418a1481f328344f2409789d2164455d40778cd64144006404f85fe22b200bc00d23f6005c4d3801712da013c00b927f1295005e027866b002e003403b82f112de12e43b0407780ee2882027c97b009e25f203bc2ef026a124a027c00d0cd624fc17782f1026a379c02784bf0f32383c52c404f9d3e258200bc2ef009e0fcc49e40158ef21c5a006d0390226249408980970906050c322800d1b02005406d895c802b360413680a5002a102426a84db00ed00560528394801b120c0a18097022600344b682e92436257419185fd134626644bd899f0bd211ec28c86fd1e85003608980970286120c2cc800d24360ba44cf8001002e064400a84db222239140b685c30ba241143c18443012628ac51a83e722e244246f182a9237a08e200ac00d0b3207bc1ca816d222e43dc2e185d30ba241142218a2b07ba374c2b385530552005407f8e610349005e08984830286267c00084e10286044c04b8483001a486c4cf800105d20b1c20480770146445c07c801702e6085207cd11707aa028c3158001082e0fa407c865702e605d4021807f053a10e48cb852d04ea28341cc824f1a72108447840f99e6241f407f81ba80ef16643c1809301f21c9c03b814901c63ea2163c14302260b1c24140179a2a2f943f0814d002e334a163c99f0002137a07cc0f900fd050e089814284eb2a8c5534143934e25ec77f82e90e6e25b2076d07d01da174422441138906025c167800d0286166413a83090f0217f448f82ef0226248402e906109e5044e48f80a50c4226744e689b113b215b4279841b070e1e1c8a58ec503fa479c1389193027e07a40e591b702fe00940c7811284eb050c4918921049b228c2c58279241a0fe20dec1ff05f6)) (q (ReplayFast.packedGroup 6 0x18e0b380478f5a012c023806304ee131426b84db08da0c8a13bc2cf00c701140314275860e0032138c05700aa011402380590c3a1552126c4d5067d08c6877901d0fbd0836246833e83fb162492c41e9871216cc2df84af084503f62578ee281d741147d3844508d617dc92e4009801228ca06bc6db05de0ba44f74097a072023a04ac2eb05de2082047c05d011e36045038673098a01dc418408f80ba267c8fd805d1242017404782fb03fe25dc4ce85e50f7a20c2047c8b500bb07f402e859901fa025c04a88af00ba035c2cc80fd012e025407582eb0ada023c0f482310c161e24246841d070e22f40b584df24ba0fa47bb85e30e861e3c39f820c8463166404a8398841b0c142d38585116507a6891839880bb025c2b680fd0c4e3604184805d0ce5035e2cc80fd012e02540f4830901ad07a62cc80fd012e08c404ac279012903ae0f4827901d609dc10682318c8a08c404c8f13073108c63bf88a8841b16646c083090fb6029450e867304e2170c90b91c522e103ae0f482770bee03ac18480a5143a083475a828681d707a413c80eb0ce6026445740eb83d209e426280eb073107a604b80fd05d615b43138599012a07a417c91110ce6017445b84bb1165017689184c500ee43dc2fe85991066017441740d78c8a44443bf90f70bfa025c2b680fd0c4e166406b895700ba22a20f4c59901fa025c04a82eb0c8a08c43c9867b064a060412684290efe02646c081e90771093607e809705d608c43c9867b064a0604190878f0e7e166404a856d049a186c4ab85f711661f6c50380a5174e1744000907d088d09362cc80950ada09342d485ab0a6214441bf895b017604947a587e50fd222dc49a8a0707ee01dc89b424d8b0a265a118c56d1ae50256175856d0c4e162c0ff82fb046218cc2d785b309ea020404a86eb0e7e152c4f283831d3908c60ff858b0c4e1e3c3c386dd0e7e39748a789e50a8e02541f4920a812f025c1268099046109363398097098a08c603b8834812f166404b906505a60934891823112ba107445e925d225d0936246895c8417037c51d82e2840f1604103832883df011402581ef13721562075c57b224616643c4860b0c56123420e83870bee3b347bd88bd02d603ac1b284df04160f3a04bc99901fa281c45c81ff0b321e244bd867305a6257441a8ecd040624dc375856f012d08c62cc91ef02da168207ec0fd03fb13142fd40fda3f607f42b686210b32247c07e83090fb6281c2fe807700ba20f207ed1fb0c8a03f448a877f1e2601dc41040fd81fa19cc789848281fb47ec48f858503fa18ac12687f7107a232c13a82ef04f2182c73f836b04620fa407e42c58b0a0fe20fed1fb1249017602e87590ed20294162861b03fa23e2204c57909fd0b1627485850a3201743ab87590ebe1da41c182c4879f10241e7445b88da116c29cc2b51eed14c60f081e50b51067e0cf86328a5b15d4340451386fa1a5a244ccf71ffd0cd622984c70911013e027897c82f7008c19a817a88670d7c88b426982f205dc85f826304d20cda0a4c0e300e647040a4432386460bca217c4db1e3507a6789800109c106860f481a0874314fc3b5433f808e3cd20efc78d0e421e3c3898695083215d42f6833f1f8e3b5c2199157074210bc0ef837f0d6513d617d860f01010e7e18384f501e1080617581ff0c7216bc2d9839f040113d63058a4a897716141f242f385e6005a251c5e50bfe4802247c6e70cee2afc040442385d63d24251426b84d606aa0d0c1a115990ea60a08ce885e70bcc006408f811e41e4203924b1026131413ac077002d08be09983a8811f09d420381ef084610741c7822f011e037c81c8a3b07c619aa1d4c12d091d09d61d482751d9a19ac8ec833d0a2614b493388c1117e12ec27a452da4ce233a289d267119113d646284f511950ea6262839980ee204a182c3051d4a241c290890884eb40e413a82e905d6207a13acecd117222d445888c7067a0ed42898274860b240c1cc89008417082c18243a387520e8c194452982ee05e418480a68a4b227443b886d14a221f228fc0df2349146e4db8a790051142617e8918837b184c01e81bc87f309e428c83f889db107445e4499826a21ea144c7990cee0a22001c003093110c6001843081db000c076440f8006103a275c003165901460018050835b000c0d640d1800603420f6c00303d9122e001854088cf000c8f1421b8006086a21cc003160d105e0018afa8807000c3d143e38006202a04dc00301350f3e00183ce87c3000c69643cd800610e21e0c0030f990e9600190fa84af000c12b439d80064432130c00304c10dee001846686d7000c7e940eb800603aa1b0c0031a690d7e00187ca866f000c1d240e580060392194c0030ad10b8e00185e085130bbc7f18fb9133909d613688b2847b037c146851a83f70bb419441d985fe204a0c6c5ff106504f61c08ed4822b180415c851f0c3103f62cc90f7147e05d41f14015802a180407b40538282014a07bc5852405035e3bf895a81a7036c438408b85fa2082044ceb9105d01ae2c3859310bd01a625a8f0880a70bac1e6404981fa44a201dc2eb011100ce1d191d4801f01645654003800614945cf400380a60cf42a784ed21622e6c001800f1da60da42b14003800613645cf400f80a6000c0078ad3007600cc2ea84170006) (ReplayFast.packedGroup 6 0x2c934807f0145002e005845c814704cc051819280170c240aa800b1ba5028e262846d001901fe020811f08ba00cc08281330182028c4aa82cb03ca18540b48bd100fd028e0208033020a037c15682fb200e177c47481691cb6090c051846f06cd01060198105026603041508d3b05520a8c0b48193085e131409c844f08da01046b18c9f1aea351c5eb8d71007e037408d810d03ba0692020c041032e352c5ef8ca71b8636fc0e980dd0e1e04340d2c6a70a25065e02084c503ae0b1c0d28c99178232dc659802f032e04a41be80b703820e5417f80da834b075c163804106ae037408d8b3b021a1abc35386d70d9a069430a82b306120b2460141a59aa62f641aa81a521dd0ace30a851305660b2471242c797de32bc6f88ded005602dc06e84d0820b00cc10a8255054204140dc829d01be40e409586730cd6131409c815107c504160828178854337ec019805b180a05546f182a9054635640b48cbb1b9604cc06e87f104561abc73b86cd098a04e4936815d05c23fb46be42838a6a33ea123cd25029a2fca114ccf3029a2f4a0dccbc1029a324a0aec1330182064c0b48025042223a40d5848d014a116a0a8c5d1083a0e7208fcbff02aa377203fcbc102aa32aa019c07f02d2030430f80331a760b1c0b68c7115d2047c2368139098a131c0c9827b0666319c18991eb11a2029481e411f80fe05a4060861f023e00cc5dc8d3b058e295c62280dd020e1a9c01f8151031e136c199837d0d2e074440c415180fe05a4060861f023e00cc69d82c7188a2ba40b68c7104f60cd4633833306260f5481e91ea8067187c03f8169023e03040a88d3b058e2f04019816d15d2114c1d08429085a3c9c89483312106057413d833506120ccc1ea903c82bb15e406f84db060a091c87581b904860ac2019c11f02a22fdc03f80c10c3e34ec1638ad5020a45f435486a102da2ba4236835115b610a47938139098a131c0c9827b06660c24019840f207904e68fa800c823f01fc0608bc3188e05a4644811f066e0b1a08fc12301ea021403f80c102ba0d640a8816d1e2e08a457486af08a61b8c1d0811f0272063c633923d06260af466481dd0442331208fc0f5010a3c5c35486a115b63c9c35786e30d5a00fc091815d06b201fc0a8802d0326131408f828318cd047e1898cc9023e339c0f2903708550a0e1508283198a339c7f280b5065d0cde69d861e865f4304664430997b62fbc1898bde8433100c10c833685f70a44156428b865a0dbc1a0423d88ca0daa11dd0cd08820a741bd907c837f135c24b419fa0661aaa075c41d01d5047e0fb811e8317182c3c54045808a281c4574045930620ac0c5804505de067c19f891a833f0b9c7ba89e0808b20ac0c5819f008a182c48d833f07820c1c4c3841d047a25c42b68953027e140a0cfcff91235062e415819f037e1bac39f81ff0c4e162c1db809712821cc44b8892d0712062c273897e837f080c4b8419f930e023c415856d05da299441582ed0c1618ac277836b12a617b44a0863912e1062e8ca851d1ca1024603c82050b0208ec11b8091036a015a08ac837022a144428c85211aaa223a08ac5890bca15b42d387670cee1d0c07bd1fb012902264119039011220d441b85890ade3abc43f85e50bfe1d8c2b98521093220e2044c089104640e441780f7102620d42b784e90e621d940df828b23f620f207bc823207220bc2b7859b0f02281c18485fd104e0d6c07b8115113d03de2b7851901ee473c8df41158b12188400a887f0972062a044c3ed104501be037882105fa0222037d1c30111004e79187871cba489c3c6873b0f1e1a542f582fb0ae2067c0ff85910a2a04542de83b5235601bc19780128383070436b87a687cb087c19b409f8b3a027a1e7c4c5119a2a242568a7287730fc47e184af0e5d0e7e175848e802b15b42f2924106b61d5c3ac80150cee1da43a183190c350e666fd83131b950e1e2c282eb07c90dfe031835e8417049c243401b8036082a19fc01b073d0ca600d851a847b006c11e432580361eda043c01b010d0c8600d8454860b006c53542d3803639b2167c01b07f501e600d8078844b006c112408d80360232143c01b08710a0e00d852684ff006c3fc4277803644b2138c01b0985040600d8100849b006c51f4243803628ea106c01b147107be00d90fc833b006c51b411f8036402a032c01b0849018e00d88a080b3006c44d4029803600a202bc01b00c901567a0811e809717942b686310f1a1cec3c7873f0eb613a42c285190fce27cc300861b0e2e012c29885a702520e0c8c0854b0da2090c0ce81c08097161428c80f720c6169a023c1410ada3e843c38ec51cba09fa022d039008a19cc2628a07001a0c248e04045a3f640e4047894b2072023c02288dd114e09e44a283e51291011617782e9137d007684b853280370074022804b00360f7c3e7401d8036012c02280088037006c02b805500b241c48e0855480371eb402b80550096011402c804700c6006c2098559071e498c0f791710aaa0b64141801d0cde05643d6805502b61df415283b0803b015402c801b0826011c02b8555135207bc836401b898a018c02387ad00ae015402c80df0aaa09c416c801b082245fc00b820d049a15440ac401b80361eb402a804b008a289c04989a901be131402b801d0c861a4c00b820d0205)))) (q (q (ReplayFast.packedGroup 6 0x1132005c03f014a00cc0bc8005006a40e4113822d00e202fc02d84c5031e04e4503804100160a8c12082bf15ae07ac3358d7d1c7a35642f78ea50461002e00280bf00e200cc0bc8035044e40e48e0803f014a016c26281390082281c0c0822d05ce021415880f502c21ae43c9806700f601d40058cc880eb01d421b407b9fc6269203ac509008605047f189bc80cf3bfc4d340418ba6177c121847508de135c020405ba086064c13d8133036611fc2e9878105be0e3421b403f806605e40028035238202fc85f805b007e064c13d81330366174c87b81aa807f131401f813880b700cc0bc8005006a087c88b858119b22dd46578df703da09846f6805b009b410c19a8df080830cc40bd4035800a00cc7db80350082019c026862b03562dd2033c005006a010485f816900663edc05f83db0b3206ac66c8dd302a631c4099819300b7131409c846d09b237ea026d117217e0e3c06f858100e202fc10381ad00b61314203818f1da63d4c09c833110320ca402682fb01fe0f9a02dc19304f604cc16d40418082001488b903900663edc02d862b16262dd45b68b9901220b0c239818f166a271a02dd1170b02016c038843306fe0e4402681330121013614882250e320aba020c005222e16042cd8035012204cc0c7840509f500d601a800500663edc6908041009900d600280331f6e06040268035008301040bc405b9f06096c8d14041a22e41f40958091217e00fe89181aa806b33640a78dd28067001403880bf02da05d481c91f500820c2c0029117006605b42c0825d04c600d411b804d054a01d40a78326806b0014019816d222e05d401a80a504d206dc12e8265045a00fc02d8c931942052c622831f0546329a02dc05b1a0e34946978cf306ee02f42f3811b022e343c1518c5080b7020c08c805b1a92366c2068d9680b7052c02d8fed18b60a8c18f8d4a80b71b14353840b089e061c0d2403f9a8e357464f8cfb1ada35e46b881db017200fc08c913f09961ab40d2844f081500d6002816d006a06245948227054611e45a94033800a01c405f816d02ea40e40198041811e14a2019c005162605b466081751912046401f8ce523ea445c1858ac51cae09940db82691992020c66391a319b60c8466e81d501aa132c89f81a50d5a08fa002c033000a0104660821505520a8c6628ccf024a016c0ba8c8900ce069418f8cc9089e077408586af0dae1b8c36682bd00f6331c0e190ef19ce13c48ad407b85c206540d44067800a010455e405b800a01046608033042a0a8c667831519b1010601980c10266064c0198005162605a40b680df098a04e40208cc900b6448c305805506c1016e02d816d19b247d40d5405b82d205b466c8133089e322412080a504b6331c02a88e901aa043486086af199e1b5c18687df19ae0aa46624055891a116a021c4bd0a110106019800502da3364005c30f0626335c1518cce800b00cc02082150546028402091e5000a10fc094805b0066002c12a81750372037410a804300aa114c08484cd0d5a1c2c05180f109920fcc0338373018a05d420a841307760f5c188835d07460cac03d80df053a006c07283cd084d028e0ba80a281430104002843f00b6002c0ba8055099a0284051c3f308d90286020800b000a016c07882f50cae01de81c866e80ab06e419a8042800b016c02091e5001600cc09b87a502ea06e406e811b048e001424e842907e6019c196836f00aa113c08486a90d5a1b84385828b06ba0e6c1dd825e80ab010401982150f4a095402a8050800b00cc0208255042a014409b805b000a019c230849a800b0104019800b02ea06e402d91e5000a115c0214005899a08543d2824706ee0ecc018811b007e01dc5e58005016e24a40038043032e100203bc11b007e085405d840b0d5a065c89f405b8082479402d80a080cf34a40a68bf680b71314033805b00ee0bca02dc55300ce01040198215053a037c2a6825500b6137c21883dc80b70104005817500ce0f5476f805a80cf01040198215055208a400581750372046c06e84c500cd0286262804123ca08540058033014205d415481b90452037408d8067820a03140d2844f02121abc36b815d014e019c083828304b2028c07c41a584ea0bca051c6a91dfa10441cd919f0145041e08d810703431abc3668fec820b010400581750372046c06e8033042a0aa411484c504aa0414179844f02121abc36b815d039a43cc141415d848209945ec8282820b137c271865700a1028e18f8bca814301048f28041042a002c0198175055206e4114811b03ba025c0208033042a0aa4114802f001605d40dc80dd007e0a7406f9207098a0954179844f02121ab435380a1099a137c09b8431091a040c013834d042e3b4434b815c81430e9416b9008808305b4005c00b02d20412005c00b00660a8c15080410016028c05080b2832f07740f08229044203e20aec0bb1795028e01980c1026634ec0c984c501be0aa414e82a30272028c08fc5cd0bae11ba051c133018234ec236844f03261314217815107c6028c05281cf1fba05746578db71be237b46fc803f0236105c1848b2b005602dc21540a388da124c03fc8e9004e0da2005c07f0082002c12d81a080ff00cc02081eb05320a9c1528b32808300cc0828133008201fc15290c1046901fe019810502d201047db80c10542) (q (ReplayFast.packedGroup 6 0x1042218a4503a238ec6fd80050c8e04fc018842902d230ec22784c1093e022c11d846906f6021c275828500c235643d781ae81171ca437d8e331bf604fc2278e6f1c320dcc2448363090a0cac094808b1b96018419282a300320bbc55c403d9c7605a461d844f098a00f405b84dd01620f1422c848d08c61a6434e8e190df61c441b8914307860ffc1958e0d07360d3201ecdfb027e00c406984d709b605a409f84c50646037c7d38e331876320c30f80d90246089c0cf803d244a02bc12480fb2062437a069c4db027e13ec0b5809d0cc2174c39640b780ce389a04fc09f002a3c4c305816b23bd027e24680150f12182c3158305060e027c05b8bc501a502de00a84d71e263d3c0b680b701f203cc45a40f9875e26ea079d039002a3c4c05b899d09ae05b417380f3144a2a0c543880301ce004c15a9197150103ce00a8f13016e05b44a3903903fe005424684d70f12160c2a68f1305ce0e24182899f01be06d407385bd161a141405340b7a07200542468f131e9e0b9c0c082f901e602dc4ae88b9124a25ec77c88350dfa1bca05bd0390ada43d407c87871146229c4098ec5016e184445640f385ce060417c80f301f2228c47a8045102503e677c86f50cee0e7c1fa874281e740e44d140e582762b6205cc27f09c502960b28002813f23a406f80e480cf40e405c4061a072019a012c8410112217a010c0df0b3a02940308281019e1e1404f8e8d146a068c0e5837b004200940f940e1a072087206dc26b087903561838f8c81a706d48b540a3831619b2045c21101460b92018c03104a6022a002c10f17420be493680c902c6034c1cc8dcb1b4e0c3406680df1bc6064c14e848d000a0dec7198e3d0c2a2edc0e38ab481a70a8c90e8de31f6e11ca064c2f91a822a5418a90c11b9503161e88a18817f19c46f140bd80c2104201ec191031e33240b48da3184200f46d384db09b2366c6cf80b108b21a6423b837d1b3e318401681230d06074402b40b98cd6005433940918f520242047c6350c6e16c42d9853d0cea0b4200ac66723f602f400a84c5019220c200ac66723f602f406280d3017202fc414808f106a208c2b682011026281c4138015105d034e05e80b923f6199c05f8832818b02f48fd8667098a031441d80c9801a123405f40c58172208405fc08f098a003406f853909d902f632280db12b647ec26280bd140e0034333808f0c8a036c4ac80d31276255c00a894e817b191406d91fb0cce24544ac80b792ae257405b88a881770a3c8d181b1055a07ac28f40b9891a000205bc279070d02d614d80f28167211c044887c8057078c01580b5027a1f52053c98d017220b44bf897301be029c05b87871d8a26440598993012e250c9388965140e22c44c782c51315029e05989930f92029a05cc0b31326025c4a1882d030e47ec48e83b912e502ce0598787105a40e405bc9910ad63e82053c0a712e502ce4b98e4307de0bf448e82ff11623b14059894307121d3c25e85b7095604fc12940b39c860fbc17e891d05fe22c410782f90e3a262c76c850f09620e3c4bf882d014f263c4c680a7132640e44c887630a32262a053c92f131a029c04b8a07128622c439887670dce080c8fd891c814f131400682752381028e1098028814307d43cf409da386022e04588368063076441b402f805a320c017802b013a2f54154829f014200c47ad9189100e13e4404409d8142027401782231ab1028601782a51ab102760178d59013a0aa477983b0813b00ac0178da717aa2f8c15483191bc502462b683890b1212bc1b683f103fa49c41e583c9099e134c0f180af06ea082a042c41d07c5020e8fa8167238101ee6e2850d1b9901d603a8a25095a287a03ac4b3095e296a038d0390716037c2258071098a005c7e7800c80e311142148b8120863cbc58d80c11876320c30f8c0523c2058c3478cbb0d460d42037c607083629d43c386370a6e14ec7b9405b80de3a246b9404d835637ea023c14b0e5501161768046808317240a8403f8192086201ac13b045d003e030800e80670114241401b85de0912005c3c31c310016138819d09b9000e0028035044e002c0b4803f00062ca418b8b52800700fc002800b006a00cc020801b0272016c0b481b3000604c4026405b898a05a4097849b009b131488b8581017e0bdc0f684128037001401a800b02d200cc01f804100e2445c0878111009a006c03d805b0bbe01d4032407ba072182c33584b680b7001401a800b006605a411380df05c60a5c059401b81be089c116911700e202fc22f902708ca006c1a382e307220a5c2458057013a099c747404d81be112c7d3841d068a119400d4041a382037c03880bf222e038409590cd053a41f40a8823d07c6040416781ab038a468a01fc005001600d40b48033044e14bc578400b800a00d4019911702f200fc052800b19b22dd46578df7008204e4262804d071a37b42cd83e4808308b46a68df7195e029403880bf0082410c026846d07e637b2020c44f044e36440ed8caf01ba37dc5ba8b710302470481c89db01be0b9c042818f00aa010402d82e30bfa01d403d80f5054605846db86b50d72046c3c981090d5e1b3422681af0336462c7918775093e25ea03dc1b318e241fc3b581a11ad101d601291a30206079c15f81b280b7113c5ba815100ca31c40ca876b2026) (ReplayFast.packedGroup 6 0x4a048c04300522a944ce80671fc61e1c048801f1b023fe417c801312ee06644904091934210a4021805b1061023e13f8a9c80fb027c00f400f9f0a01f40418091011e04ec0c88305003207c48b5800f061605b491d407d81223e947b1808f1f0a136426b82f1001e0be40108349133a010c4d0807d12ed003e7c284d91bf6023c0d5809d014a003a048c0cd0419023e7c2801f011e0c1c010408f9f0a007c04f84c504e902360148fe2811300a46f1407584420ac2038c0290962015c01d87991365016e02d8071005214ac8e184a30f3622d2038c05b00ea014c038892080fb179401486350f0e390c0298a1880eb016c28489511fb21e1c72180291d72128c541405b80fa25e40448fd90f0e390c2f68645077a014c03a89bd076e0234488857500b61c0419e9196811b09b4062408992a2014c4e2407d92f20ef403a83b7051200a48fa813f1292256c296893504da112431188b680eb191426284b100ee38ea038d20d0ec501b66aa899280bf09d401040598e721e4c0be4023803e005424680228073019c270402985de025417391b1102647d48e08135027e0be402f818d0c461e6433b8f8710f60164177809505ce46c4409805f031a188c3cc86771f0e47d40a380bb028a00a48e08171027e04d401c84bd22561f8c435887510ba12341b2846c80bf0bbc07b883680b3193c3a38799250221ea01cc09505de0bac02c882b162e0b9c8fa91c101aa01dc0b3803901c23fc420a4059812a0b9c7ba8059238247d48d88167028e05140b980bb050e01b404684bf0c1a017c2cf406d80ee0a3405a84a680b33dd48e091f50782059c0a380bb00b2019415d405b87ea3d344ec89f10fea1fcc4e289e914a2077a01ccd410636372a012ce7b011d008603680130042019c6c0883680432084175883305fa128c4184013802600844158025002a208406f881305d6378c8de8da704f220c2009c81310420bac41980a70f56004c4174025906e208440982eb00e21e1c7f18832804320c401080251042131403b82eb0ada016c27987c30f8a25f43c787870f22184c38a873f1d8a19e401c886307e201d201cc81317420f82010c0251042131403b856d05d62e8402d87c30f8a25f442a8613011200e45688813104e008420a4025804a01742b6882105d613cc3c787870f221b7439f8ec50cf201f44098279037a07f43da407d80ba18ac2cd8a0706be209c1c1874910b206ec43f40258c8a131441082eb09e61e3c3c387910e2a1cfc762867900ba009404480b307d61ec43d98075822a0242038c1ff0602165432640579d5219dc0be401f802a1d4c00a926d23f6007c262800d106101360fc8fa4803f00549368001003e1314315866109c2170c8fd818f001a209c4108833161e37f46fa845108a611ec6f58cb1104a3de4076402d802a008e04f84e0803f0054888400b80ea29dc2408a5e801313ec1a1861f044e031c88b8da7045a08cc0499199004600242148071174233a46418c3b1ab2119c06c80af03b6002c09d834f087607bc27890eb035e372c365812124e9002e64184291c660b741be83731c4e39c470c40098c3e0d0c06380930046445c8cc84fb045a089c6d38ce9190630ec6ac802d015e076c00f80091c66048c16e8687244a1b341a984f1035d00261a1813b0c3e031c004800b0325007e1a68e0d06f20ddc02b40098c3e0d0c0638093003e008c27d822d044e369c88b804d084e33a461d8d59015e076c03e8e3300120de43678e0c8013320c7198123005a445c61d91990cfe0b7478292251ffe067c894800880fb187c27d82271b4e0d0c11680c7012601346ac81db222e30ec0578c83005a33a471d801f004646640df834d1c4e38341bb84590d321a0c08b812119761c8c6e5404d8c3e0d0c03e8277009a234a03ec3430c3e13ec1168ec9009a4204158400b806a002c24680ea8017113c01a8343018e024c01184fb045a089c6d39117233213141a6850b1c1a320c61d8d59015e076c03e8cbb001638cc91283791b39002e674844f0686135c231800b1c4d01f63b581170d5a44fc87080579c4e45b47194035a22e01342278035219a01f465d8ba11c7633a461d8d4109c2026c8068461078e3862026c4c5064500d624684dd09c2033c80780350126008c06f91f51eee0d3c02b8d5503ee2b6405e8f1304de0c2c02640c984421082056c11d09ed011e65d800581e6113c71980051bf605ac0b8817509c2350467491991876261401780ad247a011c64180c9070238f47268da7063e0c746e582a31bc503266a0812715f21a141d382b90546372a002c0f305f2037c01883b7083a111c1db810f000a032431f82fd02c6094c48d4031a4da13840b1803119d103ce08784c51c660bd471d84c722de389a01fc03f1376272c4eb85eb0ae21fba043c2ef05d2021a051d0390145017681c805c81af40e406b4017a072005a069d039130d02de81c8472816340e425040aba0722492045d03912f5021e81c89ce80db40e441a4061a07222e2027d039134d010e81c899e807f40e44f5403da0722572018c169027e063c0c884c51bf630ec5d08e3b007a43340208005091a037c22184dd008600c405780ab1b4e301401f82d30446089c1d590070a0d00c60b48c3b00da00c478a4043897a010c129804e80631a7437886990d92433408880df1742))) (q (q (ReplayFast.packedGroup 6 0x11c200ac343074e2e8402840118536421c0ac80ef00290026002800709c2124492285d308ca004414d8009210e399400ac0cb00320ac2008c00302ed0026002800709c2037c14d908702b20cec1d6822d033e0e6c27f82b11ec6142c6a08d7d1c7a38346ac8183030a148c0088ebc800f001c00284c502c60c8c26b816b0061001e00284d70322063c26280071f4a0134860801903e2369c004801f002e11b400a83d5007d005600284c5003e005c23680df00aa0da415a8505004e040c91289f91c790026002818f2182369c7d281f1032200640b3816d006d001e00284d7098a001c0b3816d0026006c08f8ff308da47d41858eb7060a06d4158800900aa01fa004c005031e01e46d382050482135c203834b04de00d48428c3b008e38cc602802b1c79001e00284d70322063c262801f002e3fcc236830503a2001c1dd840707aa05fc3ae80091cca2b64158919b002a012489740099bf630ec0238c051b9635f488d811b04963aea003c00509ae131400f801708da0c147f9818f01be02f402a8369056a009c2048103056248940d389f9014e425401e4005800a47ec021802e800b0074002800902c6001c78d91611f0a2e0481f8ff308da047c1c7872d05620f4c10d401d8ce2001c002910f001200740b281631c7632ec719838d08a60eec78d8384803b443c0b38163029238ec65d8e330066320a004c0070ce20014016802f0072429471d8ce90076443c0128009003a38ca01dc44f1e362e049128c830742011a01cc0070ce2001478d861e803b050423e824f14b900264b584b51519001e025802d005e2cf433880051f0a001c8238e77026604b4022829100120a3c031858104ae03440bf4007800a012c0168671009e0c2c102801d11b2410c00380bf046a3da467e8052803b0014027816d009600b41858671040a01748cc816b1b4e3e14017807b00ae2cfc13e801d1b4e078401d84fd0a2e00e4280812908a603747168f570c2a204202ec67104de107c1a440578ce2050c20f8250809f19c46d380051f0a00b4017804f0356015c189807a80af410c79780c10471013e0028671003a09ca025c02d009600140b2816702c619c446c800f20de001c84b90431e5e08e405d80a90356072414a404b800a05940b18671009e012c073846d077e017a027c02f000a05940b381630ce202fc06b8f85016e01a40438ff30e5a0ab409981491cca39dc06d404b867200147c2802f000a05940b381630ce2012c8238e771d9e0324099824d0561012e03d8da70b2e012c20f843507fa044a019c45312d648f41d04005806601b4033800501be015c027800702b2038c0169214809f12540008671153a00b47a090a505a900ce030806c800b015c027803300ba01ac01780f105b2030c051800480d70184019c04f000e00cc7a0908680bb01ac02e867105ea01b6016802e80d7015c0b78061076e116c078406180ce0bd202bc05700ce0e9a02bc06105e2019c017805705e90186033834280bf0f7c49e405980a20d842704057800e3d02025c00b1b4e0c4c13940338a3a19c2017c0331236002c4c280d30ce200bc02b88c312e2262417681570f0e3b1431085f512821f742ce804b1301015e17681570f0e397476282cd094629f2029cae702aa0e5a010c02d0041013e033815a808b01d4396404380ce026201dcce10076369a016c06701060bc4146802d01420824739851f0446056c18188d1011e02e4415402d85e2002c1048e731b4e0c0c13c802c8083002c02085110a4201b2020c04f0ada02343c38ec50f1a1cec2f280b7124e01140a080410c3216dc2dc84a90a9216ea020c067011202343c886b70f0e397415b83150626057c5be8da701ea150c110829305a100fe65d8e331afa02b461d403b95c6002a01cc37d070238b2016c2f100c2019c0444025898a0e4a011c07d2489006e016801e802b175c020401384ea005a005c00b0026256400d8015098a20c400b8083091a00e200dc921002a25dc02189a100a620c200ac01500ce002c2628025003e47ec011800b00ce00948fd864512ee004c021801b138629042da402592ee004c021802510da0ef45294025877613144bb8043004a005c44e806b10ee3abc3728029109e1e6472986771e462242012c48d000a0152011c02300bd006e00988e51b02294a005c00b0036281c45a800b00360094173809712ee010c05889211306251c0f484af01021bbc02c402580ce0224021401b932a010c014899d12ee010c7f187871c8626842c6867d1305002e00591fb0075002e4bb803b012e002c021848300260084177818700ae1d14269801b007e270c03786908037006c0a085b1004a1292037ce5313cd00ee2418977079e010c037889d14e601dc0148ad11bc600ec2b885eb03f60bc44f6406f890625dc1e7804312d200a4037403b8026294c50b8e531551004e03880430bda02440098a8900520bf431a87871c863ae44ca401380260244038804300762682048c0970086004c0148fd10f0e3b140494071808600a40388043002617b404889d7012e18d44dd92610f0d02468fd8071812204fc8fa8070812725dc20c80fd128d01c6009804313ae01c44f6409192ee106402180130bda18d43c38ec51f9603f425889a1002b025c4a34013954a010c21480910026005c2924013803e00546c0830704ea) (ReplayFast.packedGroup 3 0x1e003802d0021005631580230c160e72008c0290155001e6f18003000a131406f829d000e18ac8fd800d010a182c02c40079bc60bc4003400f80020014262924b002d001e0028001098a0034003924b00b602aa004c08b00b625f2003c04113e1000e000800509c61374007800302c613ec30f816b044e08aa001c0050002138c26e8007000a06440078001060a06d415582b1044e03bc1a4800301ca0f62003c13b000a187c0b38165003e37ec04181ab00f208e2000c005098a001c27080090002005a004c005000e138492284910012005414d908702b208b4039833b033e004401691a3118e1c9c90a806501d2)) (q (ReplayFast.packedGroup 1 0x1400180070582037c262800d0002139400a800f204a0ea40044007800e000c002800101be00442728015001e40948fa89188023131400b8013003d) (ReplayFast.packedGroup 0 0x10800b00ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25465 : (runProg 6 (evenMask 217) (s25465,get4 s25465 0) p25465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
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
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h32 h46 h64 h78 h79 h86 h90 h91 h96 h100 h109 h110 h111 h115 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25465 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4611 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1041 53),(R Z5680 u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2053,(R (R (R Z6878 u46 46) u110 110) u111 111),Z2053,Z2053⟩,⟨(R u57 Z3001 57),Z7797,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4881 u78 78) u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1211 86),(R (R Z5824 u109 109) u120 120),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2256,(R (R Z7168 u46 46) u110 110),Z2256,Z2256⟩,Z3352⟩,⟨⟨(R u90 Z482 90),(R Z5299 u120 120),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1568,Z6214,Z1568,Z1568⟩,⟨Z2608,Z7423,Z2608,Z2608⟩,Z3635⟩,⟨⟨Z758,(R (R (R Z5489 u27 27) u91 91) u115 115),Z758,Z758⟩,⟨(R u4 Z1838 4),(R Z6642 u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7632 u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1113 86),Z5724,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u121 Z2119 121),(R (R Z6978 u46 46) u110 110),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7836 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4903 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u90 Z1325 90),(R (R Z5854 u115 115) u124 124),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2310,(R (R Z7234 u46 46) u110 110),Z2310,Z2310⟩,Z3413⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5427 u27 27) u91 91) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6322,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2677,(R (R Z7457 u46 46) u110 110),Z2677,Z2677⟩,Z3710⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5505 u27 27) u91 91) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1949 u46 46),(R (R (R Z6700 u46 46) u64 64) u110 110),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2865,(R Z7681 u64 64),Z2865,Z2865⟩,Z3930⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4838 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1129,(R (R Z5764 u109 109) u120 120),Z1129,Z1129⟩,⟨Z2182,Z7038,Z2182,Z2182⟩,(R Z3208 u110 110)⟩,⟨⟨(R u68 Z365 68),(R Z5227 u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1447,Z5970,Z1447,Z1447⟩,⟨(R Z2423 u15 15),(R (R Z7303 u46 46) u110 110),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3472⟩,⟨⟨Z609,(R (R Z5457 u27 27) u91 91),Z609,Z609⟩,⟨Z1734,Z6426,Z1734,Z1734⟩,⟨(R u53 Z2728 53),(R (R (R Z7485 u46 46) u64 64) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3757⟩,⟨⟨(R Z938 u27 27),Z5544,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1982,(R (R Z6760 u46 46) u110 110),Z1982,Z1982⟩,⟨(R u57 Z2929 57),(R Z7722 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4035 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4856 u78 78) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1165,Z5800,Z1165,Z1165⟩,⟨Z2223,(R (R Z7114 u46 46) u110 110),Z2223,Z2223⟩,(R Z3260 u111 111)⟩,⟨⟨(R u65 Z415 65),Z5266,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1497,Z6078,Z1497,Z1497⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z7387 u64 64),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3559⟩,⟨⟨(R Z678 u46 46),(R (R (R Z5473 u27 27) u91 91) u109 109),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1789,Z6526,Z1789,Z1789⟩,⟨(R u117 Z2748 117),(R Z7577 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3806⟩,⟨⟨(R u4 Z987 4),Z5570,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2026,Z6837,Z2026,Z2026⟩,⟨(R u121 Z2945 121),(R (R Z7764 u46 46) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R (R Z4351 u27 27) u91 91) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4665,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5694 u120 120),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2065,(R Z6883 u64 64),Z2065,Z2065⟩,⟨(R u57 Z3013 57),Z7806,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z250,(R (R Z4885 u78 78) u120 120),Z250,Z250⟩,⟨(R u57 Z1254 57),(R (R Z5834 u109 109) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2267,(R (R Z7184 u46 46) u110 110),Z2267,Z2267⟩,Z3359⟩,⟨⟨(R Z515 u15 15),(R (R Z5304 u115 115) u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u79 Z1599 79),Z6246,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2623,Z7432,Z2623,Z2623⟩,Z3644⟩,⟨⟨(R u32 Z777 32),(R (R Z5493 u27 27) u91 91),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u53 Z1885 53),(R Z6662 u111 111),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2809 53),(R Z7642 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1117 86),(R Z5734 u120 120),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2136,Z6999,Z2136,Z2136⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7840 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z334,(R (R Z5212 u27 27) u91 91),Z334,Z334⟩,⟨(R u90 Z1331 90),(R Z5859 u120 120),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2320 u46 46),Z7246,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3424⟩,⟨⟨(R u4 Z566 4),(R (R Z5445 u27 27) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z6336 u46 46) u110 110),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2683,(R (R Z7470 u46 46) u110 110),Z2683,Z2683⟩,Z3727⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5521,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1962,Z6721,Z1962,Z1962⟩,⟨(R Z2881 u64 64),(R (R Z7686 u64 64) u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R (R Z3989 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4842 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1137,(R Z5775 u120 120),Z1137,Z1137⟩,⟨Z2186,Z7070,Z2186,Z2186⟩,Z3231⟩,⟨⟨(R u68 Z372 68),(R Z5231 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1464,Z5990,Z1464,Z1464⟩,⟨Z2461,(R (R Z7339 u46 46) u110 110),Z2461,Z2461⟩,Z3491⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z5461 u27 27) u91 91) u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1746,Z6462,Z1746,Z1746⟩,⟨(R u53 Z2735 53),(R (R Z7508 u46 46) u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3763⟩,⟨⟨(R Z966 u115 115),Z5552,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1998,Z6787,Z1998,Z1998⟩,⟨(R u121 Z2933 121),(R (R Z7728 u46 46) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4861 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1175,(R Z5804 u124 124),Z1175,Z1175⟩,⟨Z2235,Z7126,Z2235,Z2235⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R u65 Z424 65),(R Z5277 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1503 32),Z6106,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z7394 u46 46) u64 64) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3593⟩,⟨⟨(R u79 Z736 79),(R (R (R Z5477 u27 27) u91 91) u120 120),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6546,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u117 Z2752 117),(R (R Z7601 u46 46) u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3828⟩,⟨⟨(R u68 Z1002 68),(R Z5574 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2030,(R (R Z6844 u46 46) u110 110),Z2030,Z2030⟩,⟨(R u57 Z2949 57),(R Z7768 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R (R (R Z4359 u27 27) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4725 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1067 117),(R (R Z5699 u115 115) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6910,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3061,(R (R Z7819 u46 46) u110 110),Z3061,Z3061⟩⟩,⟨⟨(R u86 Z270 86),(R (R Z4890 u78 78) u120 120),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5839 u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2275,Z7196,Z2275,Z2275⟩,Z3376⟩,⟨⟨(R u79 Z532 79),(R (R Z5419 u27 27) u91 91),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u32 Z1609 32),(R (R Z6278 u46 46) u110 110),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2666,Z7442,Z2666,Z2666⟩,Z3651⟩,⟨⟨(R u79 Z793 79),(R (R Z5497 u27 27) u91 91),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u117 Z1903 117),(R Z6678 u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2819 53),(R (R Z7656 u46 46) u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1121 86),(R Z5740 u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2159 u46 46),(R (R Z7023 u46 46) u110 110),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7844 u46 46) u110 110),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z5216 u27 27) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u90 Z1338 90),(R (R Z5865 u115 115) u120 120),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2404,(R Z7264 u64 64),Z2404,Z2404⟩,Z3430⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5449 u27 27) u91 91) u115 115),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),(R Z6348 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2716 u100 100) u115 115) u124 124),(R Z7476 u111 111),(R (R (R Z2716 u100 100) u115 115) u124 124),(R (R (R Z2716 u100 100) u115 115) u124 124)⟩,Z3735⟩,⟨⟨(R u90 (R u86 Z895 86) 90),(R Z5529 u124 124),(R u90 (R u86 Z895 86) 90),(R u90 (R u86 Z895 86) 90)⟩,⟨(R Z1971 u110 110),Z6739,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2917 57),Z7695,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4001 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4846 u78 78) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1153,(R (R Z5783 u120 120) u124 124),Z1153,Z1153⟩,⟨Z2194,(R (R Z7078 u46 46) u110 110),Z2194,Z2194⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z379 68),Z5249,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1472,Z6010,Z1472,Z1472⟩,⟨(R (R Z2477 u46 46) u64 64),Z7351,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3498⟩,⟨⟨Z657,(R (R (R Z5465 u27 27) u91 91) u109 109),Z657,Z657⟩,⟨(R Z1762 u100 100),(R (R Z6478 u46 46) u110 110),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u117 Z2739 117),(R Z7556 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3780⟩,⟨⟨Z970,Z5558,Z970,Z970⟩,⟨Z2007,Z6798,Z2007,Z2007⟩,⟨(R u121 Z2937 121),Z7735,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4330 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4866 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1179,(R Z5812 u120 120),Z1179,Z1179⟩,⟨Z2239,(R (R Z7141 u46 46) u110 110),Z2239,Z2239⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨(R u65 Z431 65),Z5283,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6150,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2560,Z7405,Z2560,Z2560⟩,Z3613⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5481 u27 27) u91 91) u109 109),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u4 Z1825 4),(R (R Z6585 u46 46) u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2758 53),(R (R Z7619 u46 46) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3833⟩,⟨⟨(R u68 Z1010 68),(R Z5585 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2038,(R Z6855 u64 64),Z2038,Z2038⟩,⟨(R u121 Z2977 121),(R (R Z7787 u46 46) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R Z4367 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4776 u78 78) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1105 86),(R Z5705 u124 124),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u57 Z2089 57),Z6944,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3074 u64 64),(R (R (R Z7829 u46 46) u64 64) u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4895 u78 78) u115 115) u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u90 Z1317 90),(R Z5848 u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z7211 u46 46) u110 110),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3385⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5423 u27 27) u91 91) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1617 32),Z6298,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2671,(R (R Z7449 u46 46) u110 110),Z2671,Z2671⟩,Z3690⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5501 u27 27) u91 91) u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1919 u109 109),(R (R (R Z6692 u46 46) u110 110) u111 111),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2846 117),(R Z7672 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4818 u78 78) u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1125 86),Z5754,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2171,(R (R Z7032 u46 46) u110 110),Z2171,Z2171⟩,⟨(R Z3183 u46 46),(R (R (R Z7849 u46 46) u110 110) u111 111),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z5220 u27 27) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1412 32),Z5954,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2412,(R (R Z7288 u46 46) u110 110),Z2412,Z2412⟩,Z3458⟩,⟨⟨(R u68 Z589 68),(R (R Z5453 u27 27) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1703 65),(R (R Z6386 u46 46) u110 110),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2722 53),Z7481,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3741⟩,⟨⟨(R u90 Z905 90),Z5536,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1976 u110 110),(R (R Z6744 u46 46) u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2922 57),Z7703,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4027 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4851 u78 78) u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1160,(R Z5790 u109 109),Z1160,Z1160⟩,⟨Z2210,Z7087,Z2210,Z2210⟩,Z3246⟩,⟨⟨(R u1 Z392 1),(R Z5260 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1476,Z6022,Z1476,Z1476⟩,⟨Z2499,(R (R Z7366 u46 46) u110 110),Z2499,Z2499⟩,Z3536⟩,⟨⟨Z664,(R (R (R Z5469 u27 27) u91 91) u120 120),Z664,Z664⟩,⟨Z1771,Z6506,Z1771,Z1771⟩,⟨(R u117 Z2743 117),(R (R (R Z7563 u46 46) u64 64) u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3787⟩,⟨⟨(R u4 Z980 4),(R (R Z5563 u109 109) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2016,Z6823,Z2016,Z2016⟩,⟨(R u121 Z2941 121),(R (R Z7755 u46 46) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R (R Z4339 u27 27) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4876 u78 78) u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1191 32),(R (R Z5820 u109 109) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2243,Z7161,Z2243,Z2243⟩,Z3337⟩,⟨⟨Z462,(R Z5295 u124 124),Z462,Z462⟩,⟨Z1553,Z6182,Z1553,Z1553⟩,⟨Z2585,Z7411,Z2585,Z2585⟩,Z3619⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R (R (R Z5485 u27 27) u91 91) u109 109) u124 124),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u4 Z1833 4),(R (R Z6614 u46 46) u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2785 117),(R (R (R Z7627 u46 46) u110 110) u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3858⟩,⟨⟨(R u68 Z1016 68),(R Z5667 u115 115),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2046,(R (R Z6870 u46 46) u110 110),Z2046,Z2046⟩,⟨(R u121 (R u90 Z2981 90) 121),(R (R Z7792 u46 46) u110 110),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩,Z4520⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4635 u109 109) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 Z1043 53),Z5691,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2055,(R (R Z6879 u46 46) u110 110),Z2055,Z2055⟩,⟨(R u57 Z3002 57),(R (R Z7799 u46 46) u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z225,(R (R Z4882 u78 78) u109 109),Z225,Z225⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5828 u109 109) u115 115) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2258,(R (R (R Z7169 u46 46) u64 64) u110 110),Z2258,Z2258⟩,Z3353⟩,⟨⟨(R Z488 u78 78),(R Z5300 u124 124),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u79 Z1593 79),(R (R Z6218 u46 46) u110 110),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2609,Z7424,Z2609,Z2609⟩,Z3637⟩,⟨⟨(R u32 Z770 32),(R (R (R Z5490 u27 27) u91 91) u120 120),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1871,Z6646,Z1871,Z1871⟩,⟨Z2806,Z7635,Z2806,Z2806⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1114 86),(R Z5725 u109 109),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u121 Z2123 121),Z6980,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7837 u46 46) u110 110) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z5208 u27 27) u91 91),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u90 Z1326 90),(R Z5855 u115 115),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2316 u46 46),(R Z7237 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3415⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5428 u27 27) u91 91) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u32 Z1629 32) u64 64),Z6326,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2678,Z7462,Z2678,Z2678⟩,Z3713⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5506 u27 27) u91 91) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1951,(R Z6710 u64 64),Z1951,Z1951⟩,⟨Z2871,(R (R (R Z7682 u46 46) u110 110) u111 111),Z2871,Z2871⟩,Z3950⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4839 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1130,Z5768,Z1130,Z1130⟩,⟨(R Z2183 u110 110),Z7042,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u68 Z366 68),Z5228,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1450,Z5974,Z1450,Z1450⟩,⟨(R Z2426 u15 15),(R Z7306 u64 64),(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3475⟩,⟨⟨(R Z621 u15 15),(R (R Z5458 u27 27) u91 91),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1735,Z6430,Z1735,Z1735⟩,⟨(R u53 Z2729 53),(R (R Z7487 u64 64) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3758⟩,⟨⟨(R Z941 u27 27),(R Z5547 u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1984,(R (R Z6775 u46 46) u110 110),Z1984,Z1984⟩,⟨(R u121 Z2930 121),(R (R Z7723 u46 46) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4045 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4858 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1169,Z5801,Z1169,Z1169⟩,⟨Z2224,Z7116,Z2224,Z2224⟩,(R Z3261 u111 111)⟩,⟨⟨(R u65 Z418 65),Z5270,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1498,Z6082,Z1498,Z1498⟩,⟨(R (R Z2504 u110 110) u111 111),(R (R Z7388 u46 46) u110 110),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3586⟩,⟨⟨(R u79 Z732 79),(R (R Z5474 u27 27) u91 91),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1790,(R Z6530 u64 64),Z1790,Z1790⟩,⟨(R u117 Z2749 117),(R (R Z7584 u46 46) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3823⟩,⟨⟨(R u4 Z989 4),Z5571,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2027 u111 111),(R Z6838 u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2946,(R (R (R Z7765 u46 46) u64 64) u110 110),Z2946,Z2946⟩,(R (R (R Z4354 u27 27) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4674 u115 115),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5695 u124 124),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2071,(R (R Z6897 u46 46) u110 110),Z2071,Z2071⟩,⟨(R u121 Z3037 121),(R (R Z7813 u46 46) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4887 u78 78),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R (R Z1256 u26 26) u27 27),(R (R Z5835 u109 109) u124 124),(R (R Z1256 u26 26) u27 27),(R (R Z1256 u26 26) u27 27)⟩,⟨Z2268,Z7190,Z2268,Z2268⟩,Z3372⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z5305 u115 115),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6254,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2634,(R Z7433 u64 64),Z2634,Z2634⟩,Z3645⟩,⟨⟨(R u32 Z778 32),(R (R (R Z5494 u27 27) u91 91) u115 115),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u53 Z1888 53),Z6666,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2810 53),(R (R Z7648 u46 46) u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4806 u27 27) u78 78) u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1118 86),Z5737,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2138,(R Z7008 u64 64),Z2138,Z2138⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7841 u64 64) u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z5213 u27 27) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u90 Z1335 90),(R Z5860 u124 124),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2321,(R (R Z7253 u46 46) u110 110),Z2321,Z2321⟩,Z3425⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5446 u27 27) u91 91) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1659,(R Z6338 u111 111),Z1659,Z1659⟩,⟨Z2684,Z7472,Z2684,Z2684⟩,Z3729⟩,⟨⟨(R Z887 u22 22),Z5525,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1963,Z6725,Z1963,Z1963⟩,⟨(R Z2883 u64 64),(R Z7687 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R (R Z3991 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4843 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1146,(R Z5776 u124 124),Z1146,Z1146⟩,⟨(R Z2187 u110 110),Z7071,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u68 Z373 68),(R Z5232 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1469,Z5994,Z1469,Z1469⟩,⟨Z2463,Z7341,Z2463,Z2463⟩,Z3493⟩,⟨⟨Z653,(R (R Z5462 u27 27) u91 91),Z653,Z653⟩,⟨Z1755,Z6466,Z1755,Z1755⟩,⟨(R u53 Z2736 53),(R (R Z7518 u46 46) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3775⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R Z5555 u120 120),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z2001,(R (R Z6789 u46 46) u110 110),Z2001,Z2001⟩,⟨(R u121 Z2934 121),(R (R (R Z7729 u46 46) u64 64) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4862 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1176,(R (R Z5807 u115 115) u120 120),Z1176,Z1176⟩,⟨(R Z2236 u111 111),Z7128,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R u65 Z427 65),Z5278,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1504 32),Z6122,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7396 u64 64) u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3594⟩,⟨⟨(R u79 Z737 79),(R (R (R Z5478 u27 27) u91 91) u124 124),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R Z1815 u100 100) u115 115),(R (R Z6554 u46 46) u110 110),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u53 Z2754 53),(R Z7604 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3829⟩,⟨⟨(R u68 Z1004 68),(R Z5582 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2032,(R Z6845 u111 111),Z2032,Z2032⟩,⟨(R u57 Z2951 57),(R Z7781 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z4362 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1069 117),(R (R Z5702 u120 120) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6934,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3062,Z7821,Z3062,Z3062⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4891 u78 78) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1279 121),(R (R Z5843 u115 115) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2281,(R (R Z7198 u46 46) u110 110),Z2281,Z2281⟩,Z3380⟩,⟨⟨(R Z543 u91 91),(R (R Z5420 u27 27) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1611 32),(R (R Z6280 u46 46) u110 110),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2667,(R Z7443 u64 64),Z2667,Z2667⟩,Z3675⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5498 u27 27) u91 91),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u117 Z1907 117),Z6682,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2820 53),Z7658,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1122 86),(R (R Z5747 u120 120) u124 124),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2161 u46 46),Z7025,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3180 u64 64),(R (R (R Z7845 u46 46) u64 64) u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5217 u27 27) u91 91) u115 115),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u90 Z1339 90),(R (R Z5866 u115 115) u124 124),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2406,(R (R Z7279 u46 46) u110 110),Z2406,Z2406⟩,Z3446⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5450 u27 27) u91 91) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1692 65),Z6350,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R Z2717 u100 100) u115 115) u120 120) u124 124),Z7477,(R (R (R (R Z2717 u100 100) u115 115) u120 120) u124 124),(R (R (R (R Z2717 u100 100) u115 115) u120 120) u124 124)⟩,Z3737⟩,⟨⟨(R u86 Z897 86),Z5530,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1972 u110 110),Z6740,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2918 57),(R Z7696 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4003 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4847 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1154,(R Z5785 u120 120),Z1154,Z1154⟩,⟨Z2196,Z7080,Z2196,Z2196⟩,Z3237⟩,⟨⟨Z384,(R Z5255 u124 124),Z384,Z384⟩,⟨Z1473,(R (R Z6014 u46 46) u110 110),Z1473,Z1473⟩,⟨(R (R Z2478 u46 46) u64 64),Z7353,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3501⟩,⟨⟨Z658,(R (R Z5466 u27 27) u91 91),Z658,Z658⟩,⟨Z1763,(R (R Z6480 u46 46) u110 110),Z1763,Z1763⟩,⟨(R u117 Z2740 117),(R (R Z7557 u46 46) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3782⟩,⟨⟨(R u4 Z973 4),(R Z5559 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2009,(R (R Z6802 u46 46) u110 110),Z2009,Z2009⟩,⟨(R u121 Z2938 121),(R (R Z7737 u46 46) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4333 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4869 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1180,(R Z5813 u120 120),Z1180,Z1180⟩,⟨(R Z2240 u111 111),(R (R Z7148 u46 46) u110 110),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨Z436,(R Z5285 u109 109),Z436,Z436⟩,⟨(R u90 Z1533 90),(R (R Z6154 u46 46) u110 110),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2576,(R (R Z7407 u46 46) u110 110),Z2576,Z2576⟩,Z3614⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5482 u27 27) u91 91) u109 109),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u4 Z1827 4),(R (R Z6586 u46 46) u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2759 53),(R Z7622 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3835⟩,⟨⟨(R u68 Z1012 68),Z5586,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2040,(R (R Z6859 u46 46) u110 110),Z2040,Z2040⟩,⟨(R u121 Z2978 121),Z7789,(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R Z4409 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4779 u78 78) u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1107 86),(R Z5717 u109 109),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u57 Z2095 57),(R Z6945 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3075 u64 64),(R (R Z7831 u64 64) u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z306 u15 15),(R (R (R Z4898 u78 78) u120 120) u124 124),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u90 Z1319 90),(R Z5849 u120 120),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7219,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3386⟩,⟨⟨(R u4 Z554 4),(R (R Z5424 u27 27) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1618 32),Z6302,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2672,Z7451,Z2672,Z2672⟩,Z3691⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5502 u27 27) u91 91) u115 115),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1924,(R (R Z6694 u46 46) u110 110),Z1924,Z1924⟩,⟨(R u117 Z2847 117),(R (R Z7674 u46 46) u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3883⟩⟩,⟨⟨⟨Z88,(R (R Z4822 u78 78) u120 120),Z88,Z88⟩,⟨(R u86 Z1126 86),Z5755,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2176,(R (R (R Z7033 u46 46) u64 64) u110 110),Z2176,Z2176⟩,⟨Z3197,(R (R (R (R Z7850 u46 46) u64 64) u110 110) u111 111),Z3197,Z3197⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z5221 u27 27) u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1413 32),Z5958,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2413,(R (R (R Z7289 u46 46) u64 64) u110 110),Z2413,Z2413⟩,Z3469⟩,⟨⟨(R u68 Z590 68),(R (R Z5454 u27 27) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1706,Z6394,Z1706,Z1706⟩,⟨(R u53 Z2724 53),(R Z7482 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3750⟩,⟨⟨(R u90 (R u86 Z908 86) 90),(R Z5538 u120 120),(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨Z1977,(R Z6747 u64 64),Z1977,Z1977⟩,⟨(R u57 Z2926 57),(R Z7704 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4852 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1161,(R (R Z5792 u109 109) u120 120),Z1161,Z1161⟩,⟨Z2215,(R (R Z7091 u46 46) u110 110),Z2215,Z2215⟩,Z3255⟩,⟨⟨(R u1 Z395 1),Z5262,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1479,(R Z6026 u64 64),Z1479,Z1479⟩,⟨Z2500,(R (R Z7373 u46 46) u110 110),Z2500,Z2500⟩,Z3538⟩,⟨⟨Z666,(R (R (R Z5470 u27 27) u91 91) u124 124),Z666,Z666⟩,⟨Z1782,Z6514,Z1782,Z1782⟩,⟨(R u117 Z2744 117),Z7567,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3789⟩,⟨⟨(R u4 Z982 4),(R Z5564 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2022,(R (R Z6825 u46 46) u110 110),Z2022,Z2022⟩,⟨(R u121 Z2942 121),Z7757,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4341 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4877 u78 78) u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1200 32),(R Z5821 u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2245,(R Z7162 u64 64),Z2245,Z2245⟩,Z3339⟩,⟨⟨(R Z464 u26 26),Z5296,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u32 Z1555 32),Z6186,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2602,(R (R Z7419 u46 46) u110 110),Z2602,Z2602⟩,Z3620⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R (R Z5486 u27 27) u91 91) u109 109),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u4 Z1834 4),Z6630,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7628 u46 46) u110 110),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3859⟩,⟨⟨Z1018,(R Z5669 u124 124),Z1018,Z1018⟩,⟨Z2047,Z6872,Z2047,Z2047⟩,⟨(R u121 (R u90 Z2982 90) 121),(R (R (R Z7793 u46 46) u64 64) u110 110),(R u121 (R u90 Z2982 90) 121),(R u121 (R u90 Z2982 90) 121)⟩,(R Z4602 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4647 u109 109),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5692,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2056,(R (R (R Z6880 u46 46) u64 64) u110 110),Z2056,Z2056⟩,⟨(R u57 Z3010 57),Z7801,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z228,(R Z4883 u78 78),Z228,Z228⟩,⟨Z1235,(R (R (R Z5832 u109 109) u120 120) u124 124),Z1235,Z1235⟩,⟨Z2264,(R (R Z7171 u64 64) u111 111),Z2264,Z2264⟩,Z3355⟩,⟨⟨Z493,Z5301,Z493,Z493⟩,⟨Z1594,(R Z6222 u111 111),Z1594,Z1594⟩,⟨Z2610,Z7428,Z2610,Z2610⟩,Z3641⟩,⟨⟨(R u32 Z772 32),(R (R (R Z5491 u27 27) u91 91) u124 124),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u53 Z1874 53),Z6654,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2807 53),(R (R Z7639 u46 46) u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4803 u27 27) u78 78) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1115 86),(R (R Z5728 u109 109) u120 120),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u121 Z2125 121),(R Z6981 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7838 u46 46) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z5210 u27 27) u91 91),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u90 Z1328 90),(R Z5856 u115 115),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2318 u46 46),Z7242,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3417⟩,⟨⟨(R u4 Z563 4),(R (R Z5429 u27 27) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6330,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2679,(R (R Z7464 u46 46) u110 110),Z2679,Z2679⟩,Z3719⟩,⟨⟨Z859,(R (R (R Z5507 u27 27) u91 91) u124 124),Z859,Z859⟩,⟨Z1954,Z6716,Z1954,Z1954⟩,⟨Z2878,(R (R Z7683 u46 46) u110 110),Z2878,Z2878⟩,(R Z3954 u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4840 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1134,(R Z5769 u115 115),Z1134,Z1134⟩,⟨(R Z2184 u110 110),(R (R Z7049 u46 46) u110 110),(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3211⟩,⟨⟨(R u68 Z367 68),Z5229,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1453,Z5978,Z1453,Z1453⟩,⟨Z2454,(R (R Z7316 u46 46) u110 110),Z2454,Z2454⟩,Z3488⟩,⟨⟨(R u79 Z637 79),(R (R (R Z5459 u27 27) u91 91) u115 115),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1743,(R (R Z6434 u46 46) u110 110),Z1743,Z1743⟩,⟨(R u53 Z2731 53),(R Z7488 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3759⟩,⟨⟨Z944,(R Z5548 u124 124),Z944,Z944⟩,⟨Z1986,Z6781,Z1986,Z1986⟩,⟨(R u121 Z2931 121),(R Z7726 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4047 u78 78)⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),(R Z4859 u78 78),(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z1172,(R Z5802 u115 115),Z1172,Z1172⟩,⟨Z2225,(R Z7117 u64 64),Z2225,Z2225⟩,(R Z3263 u111 111)⟩,⟨⟨(R u65 Z421 65),(R Z5273 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1499,(R (R Z6086 u46 46) u110 110),Z1499,Z1499⟩,⟨(R Z2505 u111 111),(R (R (R Z7392 u46 46) u110 110) u111 111),(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3589⟩,⟨⟨(R u79 Z733 79),(R (R Z5475 u27 27) u91 91),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1802,(R Z6532 u64 64),Z1802,Z1802⟩,⟨(R u117 Z2750 117),Z7586,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3826⟩,⟨⟨(R u4 Z990 4),(R Z5572 u115 115),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2028 u111 111),Z6839,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2947 57),(R Z7766 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4357 u27 27) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4676 u115 115),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1062 117),Z5696,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6902,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R (R (R Z3050 u91 91) u115 115) u124 124),(R (R (R Z7814 u46 46) u64 64) u110 110),(R (R (R Z3050 u91 91) u115 115) u124 124),(R (R (R Z3050 u91 91) u115 115) u124 124)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4888 u78 78),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5836 u109 109) u124 124),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2269,Z7191,Z2269,Z2269⟩,Z3373⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z5308 u120 120),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u32 Z1607 32),Z6270,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2635,Z7438,Z2635,Z2635⟩,Z3647⟩,⟨⟨(R Z780 u15 15),(R (R (R Z5495 u27 27) u91 91) u120 120),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u53 Z1891 53),(R Z6670 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2817 53),Z7650,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1119 86),(R Z5738 u115 115),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2151,(R (R Z7018 u46 46) u110 110),Z2151,Z2151⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7842 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5214 u27 27) u91 91) u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u90 Z1336 90),(R Z5861 u124 124),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2402,(R Z7256 u64 64),Z2402,Z2402⟩,Z3427⟩,⟨⟨(R u68 Z577 68),(R (R Z5447 u27 27) u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u1 Z1663 1),Z6342,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R (R Z2713 u100 100) u115 115) u120 120) u124 124),(R Z7473 u64 64),(R (R (R (R Z2713 u100 100) u115 115) u120 120) u124 124),(R (R (R (R Z2713 u100 100) u115 115) u120 120) u124 124)⟩,Z3732⟩,⟨⟨(R Z888 u26 26),Z5526,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1966,(R (R Z6727 u46 46) u110 110),Z1966,Z1966⟩,⟨(R u57 Z2914 57),Z7691,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R (R Z3992 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4844 u78 78) u115 115),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1151,(R (R Z5779 u115 115) u120 120),Z1151,Z1151⟩,⟨(R Z2188 u110 110),Z7073,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z377 68),Z5233,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1470,Z6002,Z1470,Z1470⟩,⟨Z2472,(R Z7342 u64 64),Z2472,Z2472⟩,Z3495⟩,⟨⟨Z654,(R (R Z5463 u27 27) u91 91),Z654,Z654⟩,⟨(R Z1760 u100 100),Z6470,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u117 Z2737 117),(R (R Z7535 u46 46) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3776⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R Z5556 u124 124),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z2003,Z6791,Z2003,Z2003⟩,⟨(R u121 Z2935 121),(R (R Z7731 u64 64) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4314 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4864 u78 78) u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1177,(R (R Z5808 u115 115) u124 124),Z1177,Z1177⟩,⟨(R Z2237 u111 111),Z7131,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u65 Z428 65),(R Z5281 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1510,Z6130,Z1510,Z1510⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7397 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3595⟩,⟨⟨(R u79 Z739 79),(R (R Z5479 u27 27) u91 91),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R Z1816 u100 100) u115 115),(R (R Z6556 u46 46) u110 110),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u53 Z2755 53),(R (R Z7608 u46 46) u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3830⟩,⟨⟨(R u68 Z1006 68),(R Z5583 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2033,(R Z6847 u64 64),Z2033,Z2033⟩,⟨(R u57 Z2952 57),(R (R Z7783 u46 46) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4365 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4773 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1103 86),(R Z5703 u120 120),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6935,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3072,(R Z7822 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z281,(R Z4892 u78 78),Z281,Z281⟩,⟨(R u121 Z1280 121),(R (R Z5844 u115 115) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7200,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3382⟩,⟨⟨Z546,(R (R Z5421 u27 27) u91 91),Z546,Z546⟩,⟨(R u32 Z1612 32),Z6286,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2668,Z7444,Z2668,Z2668⟩,Z3684⟩,⟨⟨Z811,(R (R (R (R Z5499 u27 27) u91 91) u115 115) u120 120),Z811,Z811⟩,⟨(R u117 Z1909 117),(R Z6686 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2821 53),(R Z7659 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1123 86),(R Z5748 u120 120),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2164,(R Z7026 u64 64),Z2164,Z2164⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7847 u64 64) u111 111),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5218 u27 27) u91 91) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u90 Z1340 90),(R (R Z5867 u115 115) u124 124),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2407,(R Z7282 u64 64),Z2407,Z2407⟩,Z3454⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5451 u27 27) u91 91) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1698 65),Z6374,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),(R Z7478 u64 64),(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,Z3738⟩,⟨⟨(R u90 (R u86 Z901 86) 90),Z5533,(R u90 (R u86 Z901 86) 90),(R u90 (R u86 Z901 86) 90)⟩,⟨(R Z1974 u110 110),Z6742,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2920 57),Z7699,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4005 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4848 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1157,(R Z5786 u124 124),Z1157,Z1157⟩,⟨Z2198,(R Z7081 u64 64),Z2198,Z2198⟩,Z3242⟩,⟨⟨Z387,Z5258,Z387,Z387⟩,⟨Z1474,(R (R Z6016 u46 46) u110 110),Z1474,Z1474⟩,⟨Z2497,Z7356,Z2497,Z2497⟩,Z3503⟩,⟨⟨Z660,(R (R Z5467 u27 27) u91 91),Z660,Z660⟩,⟨(R Z1764 u100 100),(R Z6482 u111 111),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u117 Z2741 117),(R Z7560 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3784⟩,⟨⟨(R u4 Z976 4),(R Z5560 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2010,(R Z6805 u64 64),Z2010,Z2010⟩,⟨(R u121 Z2939 121),(R (R Z7744 u46 46) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4334 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4870 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1181,(R Z5814 u124 124),Z1181,Z1181⟩,⟨(R Z2241 u111 111),(R Z7151 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3317⟩,⟨⟨Z440,(R (R Z5289 u109 109) u124 124),Z440,Z440⟩,⟨(R u86 Z1535 86),(R (R Z6156 u46 46) u110 110),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2581,Z7409,Z2581,Z2581⟩,Z3615⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z5483 u27 27) u91 91) u109 109) u115 115),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u4 Z1828 4),(R (R Z6588 u46 46) u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2761 53),(R (R Z7623 u46 46) u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3837⟩,⟨⟨(R u68 Z1013 68),Z5656,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2042,Z6861,Z2042,Z2042⟩,⟨(R u121 (R u90 Z2979 90) 121),(R Z7790 u64 64),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩,(R Z4411 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4781 u78 78) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1108 86),Z5718,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u121 Z2112 121),Z6964,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3077 u64 64),(R Z7832 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4900 u78 78) u120 120),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u90 Z1320 90),(R Z5850 u124 124),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7220,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3390⟩,⟨⟨(R u4 Z555 4),(R (R Z5425 u27 27) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1620 32),Z6306,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2673,(R Z7452 u64 64),Z2673,Z2673⟩,Z3692⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5503 u27 27) u91 91) u120 120) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1937,(R (R (R Z6697 u46 46) u64 64) u110 110),Z1937,Z1937⟩,⟨(R u117 Z2848 117),(R Z7677 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4823 u78 78) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1127 86),(R Z5756 u115 115),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2177,(R (R Z7035 u64 64) u111 111),Z2177,Z2177⟩,⟨(R Z3205 u110 110),(R (R (R Z7851 u46 46) u64 64) u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u4 Z353 4),Z5223,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1418 u26 26) u27 27),Z5962,(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨Z2415,(R (R Z7291 u64 64) u111 111),Z2415,Z2415⟩,Z3470⟩,⟨⟨(R u68 Z592 68),(R (R Z5455 u27 27) u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1712,Z6402,Z1712,Z1712⟩,⟨(R u53 Z2725 53),(R (R (R Z7483 u46 46) u110 110) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3753⟩,⟨⟨Z917,(R Z5539 u124 124),Z917,Z917⟩,⟨Z1978,Z6751,Z1978,Z1978⟩,⟨(R u57 Z2927 57),Z7710,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4031 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4853 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1163,(R Z5795 u109 109),Z1163,Z1163⟩,⟨Z2217,Z7093,Z2217,Z2217⟩,(R Z3258 u111 111)⟩,⟨⟨(R u1 Z398 1),(R Z5263 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1495,Z6042,Z1495,Z1495⟩,⟨(R (R Z2501 u110 110) u111 111),(R (R Z7384 u46 46) u110 110),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3540⟩,⟨⟨Z669,(R (R Z5471 u27 27) u91 91),Z669,Z669⟩,⟨Z1787,(R (R Z6518 u46 46) u110 110),Z1787,Z1787⟩,⟨(R u117 Z2745 117),(R (R Z7574 u46 46) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3801⟩,⟨⟨(R u4 Z984 4),(R Z5565 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2024 u111 111),(R Z6828 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2943 121),(R (R Z7759 u46 46) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4343 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1202 32),(R Z5822 u109 109),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2248,(R (R Z7163 u46 46) u110 110),Z2248,Z2248⟩,Z3341⟩,⟨⟨(R Z466 u26 26),Z5297,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u32 Z1557 32),Z6206,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2606,Z7421,Z2606,Z2606⟩,Z3632⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R (R (R Z5487 u27 27) u91 91) u109 109),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u4 Z1836 4),Z6634,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2787 117),(R (R (R Z7629 u46 46) u64 64) u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3860⟩,⟨⟨Z1023,Z5673,Z1023,Z1023⟩,⟨Z2050,(R Z6873 u64 64),Z2050,Z2050⟩,⟨Z2999,(R (R Z7795 u64 64) u111 111),Z2999,Z2999⟩,(R Z4604 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4649,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5693 u115 115),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2058,(R (R Z6882 u64 64) u111 111),Z2058,Z2058⟩,⟨(R u57 Z3011 57),(R Z7802 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z249 u22 22),(R (R Z4884 u78 78) u115 115),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u57 Z1253 57),(R (R Z5833 u109 109) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2266,(R Z7172 u64 64),Z2266,Z2266⟩,Z3357⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z5303 u115 115) u120 120),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u79 Z1595 79),Z6226,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2611,(R (R Z7430 u46 46) u110 110),Z2611,Z2611⟩,Z3642⟩,⟨⟨(R u32 Z774 32),(R (R Z5492 u27 27) u91 91),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u53 Z1879 53),(R (R Z6658 u46 46) u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2808 53),Z7641,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1116 86),(R Z5731 u109 109),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z2131 u109 109),(R (R Z6988 u46 46) u110 110),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z330,(R (R Z5211 u27 27) u91 91),Z330,Z330⟩,⟨(R u90 Z1330 90),(R Z5858 u120 120),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2319 u46 46),(R (R Z7244 u46 46) u110 110),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3422⟩,⟨⟨(R u4 Z564 4),(R (R Z5430 u27 27) u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z6334 u46 46) u110 110),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2681,Z7468,Z2681,Z2681⟩,Z3725⟩,⟨⟨Z864,(R (R Z5508 u27 27) u91 91),Z864,Z864⟩,⟨Z1957,Z6719,Z1957,Z1957⟩,⟨(R Z2880 u64 64),(R (R (R Z7684 u46 46) u64 64) u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z3958 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4841 u78 78) u109 109),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1135,(R Z5774 u115 115),Z1135,Z1135⟩,⟨(R Z2185 u110 110),(R (R Z7064 u46 46) u110 110),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3230⟩,⟨⟨(R u68 Z371 68),(R Z5230 u115 115),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1459,Z5982,Z1459,Z1459⟩,⟨Z2459,(R (R Z7328 u46 46) u110 110),Z2459,Z2459⟩,Z3489⟩,⟨⟨(R u79 Z639 79),(R (R (R Z5460 u27 27) u91 91) u120 120),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1744,Z6442,Z1744,Z1744⟩,⟨(R u53 Z2732 53),(R (R Z7497 u46 46) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3762⟩,⟨⟨(R Z964 u91 91),(R Z5551 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1995,Z6784,Z1995,Z1995⟩,⟨(R u121 Z2932 121),(R (R (R Z7727 u46 46) u110 110) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4194 u27 27) u91 91)⟩⟩,⟨⟨⟨Z175,(R (R Z4860 u78 78) u109 109),Z175,Z175⟩,⟨Z1174,(R Z5803 u120 120),Z1174,Z1174⟩,⟨Z2230,(R (R Z7124 u46 46) u110 110),Z2230,Z2230⟩,Z3293⟩,⟨⟨(R u65 Z422 65),(R Z5274 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1500,Z6094,Z1500,Z1500⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7393 u46 46) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3591⟩,⟨⟨(R u79 Z734 79),(R (R (R Z5476 u27 27) u91 91) u115 115),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R Z1813 u100 100),Z6542,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u117 Z2751 117),(R (R Z7593 u46 46) u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3827⟩,⟨⟨(R u68 Z999 68),(R Z5573 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2029 u111 111),Z6841,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2948 57),(R (R Z7767 u64 64) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R (R Z4358 u27 27) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4721 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1064 117),(R (R Z5698 u115 115) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2078 u100 100),Z6904,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3060,(R Z7817 u64 64),Z3060,Z3060⟩⟩,⟨⟨(R u86 Z264 86),(R (R Z4889 u78 78) u115 115),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5838 u115 115),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2272,Z7195,Z2272,Z2272⟩,Z3375⟩,⟨⟨(R u79 Z526 79),(R Z5310 u124 124),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u32 Z1608 32),Z6274,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2639,(R (R Z7440 u46 46) u110 110),Z2639,Z2639⟩,Z3649⟩,⟨⟨(R u79 Z791 79),(R (R (R Z5496 u27 27) u91 91) u124 124),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u117 Z1900 117),(R (R Z6674 u46 46) u110 110),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2818 53),(R Z7651 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R (R Z4808 u27 27) u78 78) u91 91) u115 115),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1120 86),(R Z5739 u120 120),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R Z2157 u46 46),(R Z7021 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3158,(R (R (R Z7843 u46 46) u110 110) u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z5215 u27 27) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u90 Z1337 90),(R (R Z5864 u115 115) u120 120),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2403,(R (R Z7261 u46 46) u110 110),Z2403,Z2403⟩,Z3428⟩,⟨⟨(R u68 Z580 68),(R (R Z5448 u27 27) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1666 1),(R Z6346 u64 64),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2715 u100 100) u115 115) u120 120),(R (R Z7475 u46 46) u110 110),(R (R (R Z2715 u100 100) u115 115) u120 120),(R (R (R Z2715 u100 100) u115 115) u120 120)⟩,Z3733⟩,⟨⟨(R (R Z890 u22 22) u26 26),(R Z5528 u120 120),(R (R Z890 u22 22) u26 26),(R (R Z890 u22 22) u26 26)⟩,⟨Z1969,Z6734,Z1969,Z1969⟩,⟨(R u57 Z2916 57),(R (R Z7693 u46 46) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4845 u78 78) u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1152,(R (R Z5780 u115 115) u124 124),Z1152,Z1152⟩,⟨Z2189,Z7076,Z2189,Z2189⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z378 68),Z5234,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1471,Z6006,Z1471,Z1471⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7349 u46 46) u110 110),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3496⟩,⟨⟨Z655,(R (R Z5464 u27 27) u91 91),Z655,Z655⟩,⟨(R Z1761 u100 100),Z6474,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u117 Z2738 117),Z7546,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3778⟩,⟨⟨(R (R Z969 u91 91) u115 115),Z5557,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z2004,(R Z6792 u64 64),Z2004,Z2004⟩,⟨(R u121 Z2936 121),(R Z7732 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4328 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z193 1),(R (R Z4865 u78 78) u124 124),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1178,(R (R Z5811 u120 120) u124 124),Z1178,Z1178⟩,⟨(R Z2238 u111 111),(R (R Z7133 u46 46) u110 110),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R u65 Z430 65),(R Z5282 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1516 32),Z6146,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7398,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3596⟩,⟨⟨(R u79 Z742 79),(R (R Z5480 u27 27) u91 91),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1822 4),Z6578,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2756 53),Z7612,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3832⟩,⟨⟨(R u68 Z1008 68),(R Z5584 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2036,(R (R Z6852 u46 46) u110 110),Z2036,Z2036⟩,⟨(R u57 Z2954 57),(R Z7786 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4366 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4774 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1104 86),(R Z5704 u120 120),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u57 Z2086 57),Z6940,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3073 u64 64),(R (R (R Z7827 u46 46) u110 110) u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z302 u15 15),(R (R (R Z4894 u78 78) u115 115) u120 120),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u90 Z1315 90),(R (R Z5847 u120 120) u124 124),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2290 u100 100),(R Z7201 u64 64),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3384⟩,⟨⟨(R u4 Z548 4),(R (R Z5422 u27 27) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1614 32),Z6294,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2670,Z7447,Z2670,Z2670⟩,Z3689⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5500 u27 27) u91 91) u115 115) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1913 117),(R (R (R Z6690 u46 46) u110 110) u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2822 53),(R (R Z7663 u46 46) u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1124 86),(R Z5753 u109 109),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2166,(R (R (R Z7031 u46 46) u110 110) u111 111),Z2166,Z2166⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7848 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5219 u27 27) u91 91) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1394,(R (R Z5869 u120 120) u124 124),Z1394,Z1394⟩,⟨Z2409,(R (R Z7283 u46 46) u110 110),Z2409,Z2409⟩,Z3456⟩,⟨⟨(R u68 Z587 68),(R (R Z5452 u27 27) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1700 65),Z6378,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2721 53),(R (R Z7479 u46 46) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3739⟩,⟨⟨(R u86 Z903 86),Z5535,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1975 u110 110),Z6743,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2921 57),(R (R Z7701 u46 46) u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4849 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1158,(R Z5789 u109 109),Z1158,Z1158⟩,⟨Z2207,Z7084,Z2207,Z2207⟩,Z3244⟩,⟨⟨(R u1 Z389 1),Z5259,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1475,(R Z6018 u111 111),Z1475,Z1475⟩,⟨Z2498,(R (R Z7358 u46 46) u110 110),Z2498,Z2498⟩,Z3505⟩,⟨⟨Z663,(R (R (R Z5468 u27 27) u91 91) u115 115),Z663,Z663⟩,⟨Z1765,Z6486,Z1765,Z1765⟩,⟨(R u117 Z2742 117),(R (R Z7562 u46 46) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3786⟩,⟨⟨(R u4 Z978 4),(R (R Z5562 u109 109) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2013,(R (R Z6814 u46 46) u110 110),Z2013,Z2013⟩,⟨(R u121 Z2940 121),(R (R Z7750 u46 46) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R (R Z4337 u27 27) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4872 u78 78) u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1182,(R (R Z5819 u109 109) u120 120),Z1182,Z1182⟩,⟨Z2242,(R (R Z7159 u46 46) u110 110),Z2242,Z2242⟩,Z3331⟩,⟨⟨(R Z461 u26 26),(R Z5294 u120 120),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6174,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2582,(R Z7410 u64 64),Z2582,Z2582⟩,Z3617⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u120 120),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u4 Z1831 4),(R Z6600 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2784 117),(R Z7626 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3854⟩,⟨⟨(R u68 Z1015 68),Z5666,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2044,(R (R Z6865 u46 46) u110 110),Z2044,Z2044⟩,⟨(R u121 Z2980 121),(R (R (R Z7791 u46 46) u110 110) u111 111),(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z4412 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4782 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1110 86),(R Z5721 u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u121 Z2117 121),(R Z6970 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3078 u64 64),(R (R Z7833 u46 46) u110 110),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z317,(R (R Z4901 u78 78) u124 124),Z317,Z317⟩,⟨(R u90 Z1322 90),Z5852,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2308,(R (R Z7223 u46 46) u110 110),Z2308,Z2308⟩,Z3412⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5426 u27 27) u91 91) u115 115),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1623 32),Z6318,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2675,Z7455,Z2675,Z2675⟩,Z3696⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5504 u27 27) u91 91) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1945 u46 46),(R (R (R Z6698 u46 46) u64 64) u110 110),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2857 u115 115) u120 120),(R (R Z7678 u46 46) u110 110),(R (R Z2857 u115 115) u120 120),(R (R Z2857 u115 115) u120 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4825 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1128 86),(R Z5758 u124 124),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2178,(R Z7036 u64 64),Z2178,Z2178⟩,⟨(R Z3207 u110 110),(R (R Z7852 u64 64) u111 111),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u68 Z361 68),Z5226,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5966,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2418,(R Z7292 u64 64),Z2418,Z2418⟩,Z3471⟩,⟨⟨Z599,(R (R (R Z5456 u27 27) u91 91) u109 109),Z599,Z599⟩,⟨Z1729,Z6422,Z1729,Z1729⟩,⟨(R u53 Z2726 53),(R (R Z7484 u46 46) u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3756⟩,⟨⟨Z924,Z5540,Z924,Z924⟩,⟨Z1981,Z6754,Z1981,Z1981⟩,⟨(R u57 Z2928 57),(R (R Z7719 u46 46) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4032 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4855 u78 78) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1164,(R Z5798 u120 120),Z1164,Z1164⟩,⟨Z2219,Z7107,Z2219,Z2219⟩,Z3259⟩,⟨⟨(R u1 Z404 1),(R Z5265 u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1496,Z6054,Z1496,Z1496⟩,⟨(R (R Z2502 u110 110) u111 111),Z7386,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3553⟩,⟨⟨(R Z675 u46 46),(R (R Z5472 u27 27) u91 91),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1788,(R (R Z6520 u46 46) u110 110),Z1788,Z1788⟩,⟨(R u117 Z2747 117),Z7576,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3803⟩,⟨⟨(R u4 Z986 4),(R Z5568 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2025 u111 111),(R (R Z6835 u46 46) u110 110),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2944 121),(R Z7762 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4346 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1209 86),(R (R Z5823 u109 109) u115 115),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2254,(R (R (R Z7167 u46 46) u110 110) u111 111),Z2254,Z2254⟩,Z3351⟩,⟨⟨(R u90 Z476 90),(R Z5298 u115 115),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u32 Z1562 32),Z6210,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2607,(R Z7422 u64 64),Z2607,Z2607⟩,Z3633⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5488 u27 27) u91 91),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u4 Z1837 4),(R (R Z6638 u46 46) u110 110),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7631 u64 64) u111 111),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3861⟩,⟨⟨(R u53 Z1038 53),(R Z5675 u115 115),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2052,(R (R Z6874 u46 46) u110 110),Z2052,Z2052⟩,⟨(R u57 Z3000 57),(R Z7796 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4609 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25465 ok25465)
